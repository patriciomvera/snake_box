import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s33562 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1827007) (lf 6051198665889813790732) (lf 90117)) (node (lf 86322065875085) (lf 13086588968) (lf 86322065875085) (lf 86322065875085)) (node (lf 35737953542185) (lf 783712101364776988) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810637) (lf 1004392886252634124) (lf 1810637) (lf 1810637))) (node (node (lf 84122371432583) (lf 3424553) (lf 9002812830075578630164) (lf 84122371432583)) (node (lf 1351843) (lf 1008913530592428078) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 963870381587218472) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 1004411579695415334) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222795) (lf 3539279) (lf 115459727441956) (lf 11745222795)) (node (lf 1053937981793255562) (lf 1080977173353726030) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058124478159274122) (lf 927853678659469356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974511) (lf 1004413780731969604) (lf 1974511) (lf 1974511))) (node (node (lf 1237015) (lf 107212047745040) (lf 9002893914660080746552) (lf 1237015)) (node (lf 64325255864341) (lf 918817891967893528) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672278) (lf 8043699252721969889338) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130805) (lf 6125057697579801018376) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1597579) (lf 3219847) (lf 8560036924712169029644) (lf 1597579)) (node (lf 8117414157133615890572) (lf 113262784528424) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 101717040857240) (lf 9150422815860589019164) (lf 101717040857240) (lf 101717040857240)) (node (lf 12987084341976450695200) (lf 14966423564) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 13624254603) (lf 3162419) (lf 8117459186528457113620) (lf 13624254603)) (node (lf 125356406513826) (lf 1116991674574110772) (lf 125356406513826) (lf 125356406513826)) (node (lf 680003) (lf 963882476215304232) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 1004413778987139114) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10805715085) (lf 3293533) (lf 101166210285606) (lf 10805715085)) (node (lf 11745452199) (lf 684626311150501904) (lf 11745452199) (lf 11745452199)) (node (lf 990904631520952460) (lf 819750793988456494) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315731) (lf 1044943978019749958) (lf 16846315731) (lf 16846315731))) (node (node (lf 7896026202252887867526) (lf 1116999919636250640) (lf 108864268189756) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 8264952076524132401176) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868569) (lf 1080987063388209216) (lf 16711868569) (lf 16711868569)) (node (lf 8255332411) (lf 7748380183268449107976) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 7305793435686459179020) (lf 10000343173)) (node (lf 1269911) (lf 98960543219756) (lf 1269911) (lf 1269911)) (node (lf 103916399648923) (lf 9150666010240467468316) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 1004406080929234964) (lf 1990887) (lf 1990887))) (node (node (lf 80999653353768227677749252) (lf 3506491) (lf 8117315080136474017828) (lf 80999653353768227677749252)) (node (lf 100617059360903) (lf 918836589504331834) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839052807) (lf 819750793317302316) (lf 5839052807) (lf 5839052807)) (node (lf 16846250187) (lf 1004418177570586674) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013756563) (lf 3441009) (lf 8560118005998136262698) (lf 12013756563)) (node (lf 63225878454323) (lf 79169132527632) (lf 63225878454323) (lf 63225878454323)) (node (lf 12470512453668972421186) (lf 9150422829054728552500) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114405) (lf 15571083368) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393365) (lf 963859940656201752) (lf 127556503011396) (lf 12416393365)) (node (lf 1499191) (lf 8043699234030272217112) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 9150566962934502342742) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105589) (lf 6936804508817045258248) (lf 2105589) (lf 2105589)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 6125057704176870785044) (lf 11208302727)) (node (lf 4362346521) (lf 123156241842220) (lf 4362346521) (lf 4362346521)) (node (lf 35738222026781) (lf 95661806960680) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 1004403882979688484) (lf 6778560549) (lf 6778560549))) (node (node (lf 918820095555379338) (lf 3424585) (lf 8560118002699601379364) (lf 918820095555379338)) (node (lf 57727112224777) (lf 123158389325888) (lf 57727112224777) (lf 57727112224777)) (node (lf 180326886850628) (lf 1008906378532012076) (lf 180326886850628) (lf 180326886850628)) (node (lf 16175194343) (lf 1044940129259290680) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516071190675) (lf 3187075) (lf 8560118010396182773810) (lf 99516071190675)) (node (lf 1482805) (lf 8043708236831480463376) (lf 1482805) (lf 1482805)) (node (lf 14161584277) (lf 8264979114614571089974) (lf 14161584277) (lf 14161584277)) (node (lf 16712130743) (lf 8117197971152999383048) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 837759151358033948) (lf 127556905664586) (lf 14698111123)) (node (lf 7010591510958326464662) (lf 981870486713860124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567303803656044572) (lf 882810539452432392) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 909407) (lf 108860778528776) (lf 909407) (lf 909407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034785) (lf 6567779557548658819084) (lf 77978150488493595035746308)) (node (lf 88521223348365) (lf 98966985670696) (lf 88521223348365) (lf 88521223348365)) (node (lf 66524279119913) (lf 810733699129049116) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826911) (lf 1004400582834143244) (lf 1826911) (lf 1826911))) (node (node (lf 79174032212100) (lf 3162411) (lf 8560117993903508357140) (lf 79174032212100)) (node (lf 1351717) (lf 878304193998700596) (lf 1351717) (lf 1351717)) (node (lf 1564859) (lf 102258876825640) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 14966636582) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892968591) (lf 3277139) (lf 8117513238520078680100) (lf 13892968591)) (node (lf 24741897609229) (lf 981902379597906006) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458688525) (lf 1080976068271767596) (lf 51132458688525) (lf 51132458688525)) (node (lf 2105585) (lf 14966882372) (lf 2105585) (lf 2105585))) (node (node (lf 5838659603) (lf 89619861864464) (lf 111063023042616) (lf 5838659603)) (node (lf 64324987297813) (lf 1080947480969150488) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650899) (lf 927853678659469376) (lf 16577650899) (lf 16577650899)) (node (lf 16712130745) (lf 6936714436824497684488) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1089541) (lf 3326211) (lf 6789203536828359393292) (lf 1089541)) (node (lf 516129) (lf 119859854393384) (lf 516129) (lf 516129)) (node (lf 136351858475160) (lf 1008892084880932892) (lf 136351858475160) (lf 136351858475160)) (node (lf 876645) (lf 1044940126306500620) (lf 876645) (lf 876645))) (node (node (lf 13624369291) (lf 3424565) (lf 127553281785876) (lf 13624369291)) (node (lf 1368103) (lf 100066497396790) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 1117004865827602472) (lf 1728707) (lf 1728707)) (node (lf 131957033582820) (lf 1098983323848310826) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1543675923) (lf 3440993) (lf 8560136018197622521894) (lf 1543675923)) (node (lf 16040452263) (lf 702640709391581200) (lf 16040452263) (lf 16040452263)) (node (lf 12322920488879339945998) (lf 1116988373153087534) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2007157) (lf 1004418179181199434) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598996) (lf 89620398571544) (lf 120958896275516) (lf 10330428900450345598996)) (node (lf 134702591025317) (lf 7527091320773662916632) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711950489) (lf 8265069198701746569292) (lf 16711950489) (lf 16711950489)) (node (lf 2056427) (lf 6936741458422261956616) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074117765) (lf 3195157) (lf 7748524300655548481548) (lf 11074117765)) (node (lf 1237135) (lf 102259078152236) (lf 1237135) (lf 1237135)) (node (lf 102816351084699) (lf 102258474057768) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 1004413777510744084) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136196747268) (lf 3408193) (lf 93469494558756) (lf 81000834017453136196747268)) (node (lf 1035927981531652258) (lf 981891933633462330) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118211393151111) (lf 1008901980485435436) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175161549) (lf 860290895269298232) (lf 16175161549) (lf 16175161549))) (node (node (lf 15944596496403) (lf 3539313) (lf 107763548586026) (lf 15944596496403)) (node (lf 92487031319405306755432466) (lf 783705504295010320) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698602707) (lf 1116991671687970868) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 1098993770618060882) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416393353) (lf 1008913529116033048) (lf 9003056050843736145988) (lf 12416393353)) (node (lf 93696104730989123407855654) (lf 8265123213309972791320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191345281055680184474) (lf 107764958093380) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248788669) (lf 8117396129536604045320) (lf 17248788669) (lf 17248788669)))) (node (node (node (lf 11208417415) (lf 3473695) (lf 90169885884436) (lf 11208417415)) (node (lf 6510092321) (lf 136350381572140) (lf 6510092321) (lf 6510092321)) (node (lf 35738221977645) (lf 837768490630152232) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638241445) (lf 1004411579561197604) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140973579) (lf 3244363) (lf 8560136017098110894116) (lf 1140973579)) (node (lf 1400875) (lf 927853686511222860) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 918836583665713196) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1004411581171810364) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925139) (lf 3383707) (lf 107764085456946) (lf 12147925139)) (node (lf 64325255864371) (lf 9150593946049359642640) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810581) (lf 1080963973643763766) (lf 1810581) (lf 1810581)) (node (lf 16577781943) (lf 6124985639985762959368) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618171440365453450) (lf 918823944650850332) (lf 134154512400466) (lf 8043618171440365453450)) (node (lf 9076653868811560468630) (lf 810733698323677212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977949) (lf 1004413776705437704) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 9002902895471056437256) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1335429) (lf 8657838145) (lf 90169349013516) (lf 1335429)) (node (lf 103914386137229) (lf 107214597963816) (lf 103914386137229) (lf 103914386137229)) (node (lf 66524816023577) (lf 819740898383806492) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 846753702135431180) (lf 778319) (lf 778319))) (node (node (lf 1138699) (lf 3375405) (lf 9002857866071852417044) (lf 1138699)) (node (lf 29139809902597) (lf 927840490224205876) (lf 29139809902597) (lf 29139809902597)) (node (lf 11806492703664705601592) (lf 112155286831144) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 860288695306485802) (lf 1908841) (lf 1908841))) (node (node (lf 1224996691971784716) (lf 3424599) (lf 9003056033251550101540) (lf 1224996691971784716)) (node (lf 1351112876580225036) (lf 1008926176385433690) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1495237412451287052) (lf 1008926169741606956) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7852679219) (lf 1044942878508122180) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 918841536031588368) (lf 120958627840056) (lf 10268893319)) (node (lf 101716973740181) (lf 83567179038744) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650839) (lf 1080976068271767616) (lf 16577650839) (lf 16577650839)) (node (lf 136905641238713) (lf 90169080578056) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630585349) (lf 3260681) (lf 7305739392490930634764) (lf 4630585349)) (node (lf 188431) (lf 131952334995496) (lf 188431) (lf 188431)) (node (lf 33539064422427) (lf 7896125283639350624284) (lf 33539064422427) (lf 33539064422427)) (node (lf 942187) (lf 1004392886789505044) (lf 942187) (lf 942187))) (node (node (lf 24740152582155) (lf 3506487) (lf 9003056024455457079316) (lf 24740152582155)) (node (lf 30239321546759) (lf 981891933365026870) (lf 30239321546759) (lf 30239321546759)) (node (lf 11953940561512599404548) (lf 1008923970718318632) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925227) (lf 860290894866645042) (lf 1925227) (lf 1925227))) (node (node (lf 3422740499) (lf 3539297) (lf 8560172046994641551398) (lf 3422740499)) (node (lf 1425552) (lf 79169132494864) (lf 1425552) (lf 1425552)) (node (lf 1071978770998051014) (lf 6863008549512073887796) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724918087124272316468) (lf 14094426194) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10268893333) (lf 819744752580083736) (lf 9003002003250161090620) (lf 10268893333)) (node (lf 134702859460757) (lf 918817891968090136) (lf 134702859460757) (lf 134702859460757)) (node (lf 67626206978131) (lf 8855419052257054507084) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315707) (lf 93467615510536) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221798021) (lf 3375385) (lf 115458116829196) (lf 13221798021)) (node (lf 1826959) (lf 112161125400620) (lf 1826959) (lf 1826959)) (node (lf 7010609527555859234970) (lf 117653515894824) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1597603) (lf 1004418175557320724) (lf 1597603) (lf 1597603))) (node (node (lf 112710479093899) (lf 3522881) (lf 97867541135396) (lf 112710479093899)) (node (lf 31338833174565) (lf 1116994973108994106) (lf 31338833174565) (lf 31338833174565)) (node (lf 963883583311200390) (lf 918833285130780716) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974477) (lf 1004411580903374904) (lf 1974477) (lf 1974477))) (node (node (lf 29138736029701) (lf 3342709) (lf 8560199070791429079082) (lf 29138736029701)) (node (lf 102816485367955) (lf 8264961079325340647440) (lf 102816485367955) (lf 102816485367955)) (node (lf 133605361377491) (lf 8265060178308352278580) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443547829) (lf 5460866824533992112136) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107144219) (lf 107212853018652) (lf 115462009143366) (lf 6107144219)) (node (lf 101717107957911) (lf 9150666008041444212760) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 860268901815189512) (lf 1810525) (lf 1810525)) (node (lf 1153058959936684220) (lf 103363220307976) (lf 1153058959936684220) (lf 1153058959936684220)))) (node (node (node (lf 1122313) (lf 3195173) (lf 9002749779680795328532) (lf 1122313)) (node (lf 10805780625) (lf 837765199141748782) (lf 10805780625) (lf 10805780625)) (node (lf 11658617006051033448476) (lf 963869282075574312) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 16443547813) (lf 14966620196) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154239499) (lf 3391821) (lf 8117450188125295378468) (lf 3154239499)) (node (lf 58827831894059) (lf 1008918473160097859) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233316286277107722) (lf 1116994970222805036) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974385) (lf 945860937725395004) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190661) (lf 95668450910254) (lf 134152364916786) (lf 99516071190661)) (node (lf 29140480991253) (lf 7526974227183351070744) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443482261) (lf 8855401025763917086774) (lf 16443482261) (lf 16443482261)) (node (lf 66528440393785) (lf 6936642379230459625480) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 51129505521685) (lf 981874339434151964) (lf 9003002015344788996178) (lf 51129505521685)) (node (lf 31339772813337) (lf 918820090991181852) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733389981) (lf 945860934235734024) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056431) (lf 120955406614536) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1335431) (lf 17249018097) (lf 6272640659568023879692) (lf 1335431)) (node (lf 8117288054694580748428) (lf 13086752808) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 101717107974297) (lf 7527109337371195686940) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827023) (lf 909832137485139980) (lf 1827023) (lf 1827023))) (node (node (lf 5033517067) (lf 3408175) (lf 8560172037099036901396) (lf 5033517067)) (node (lf 88255274378863047984037892) (lf 1008905283517022260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 123151745286184) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 1004406082405629994) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731956877) (lf 3490139) (lf 6936777503711955402790) (lf 9731956877)) (node (lf 61026049810471) (lf 1080987068958376032) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980237) (lf 6862999539014284247086) (lf 13758980237) (lf 13758980237)) (node (lf 16443662547) (lf 13288333382) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 981891930814890000) (lf 9003056044246666379320) (lf 14429642899)) (node (lf 134702859460787) (lf 1116976278525018136) (lf 134702859460787) (lf 134702859460787)) (node (lf 2040023) (lf 1117005965339246656) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 6272640657369000624136) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 2483200005) (lf 3293453) (lf 103363488743436) (lf 2483200005)) (node (lf 1319063) (lf 95668450738220) (lf 1319063) (lf 1319063)) (node (lf 94905178124558541550665754) (lf 9150503880653881835548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 860285395295158292) (lf 1990885) (lf 1990885))) (node (node (lf 24740957921293) (lf 3277113) (lf 6936723459416915230756) (lf 24740957921293)) (node (lf 56628540203047) (lf 1116992774085738550) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 1080987063388209192) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925323) (lf 1004411580500721714) (lf 1925323) (lf 1925323))) (node (node (lf 12013707411) (lf 3342691) (lf 8560280133385698639910) (lf 12013707411)) (node (lf 1966224) (lf 1008885487810969616) (lf 1966224) (lf 1966224)) (node (lf 8781650092016033906830) (lf 7527109350565335220276) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114419) (lf 14764728412) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520954912905) (lf 107212584779800) (lf 9002902928456405270596) (lf 88520954912905)) (node (lf 9002857885867424759956) (lf 1008889885857677336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608357357895706) (lf 8855419053356566134862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846332093) (lf 97865662087176) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 4764852231) (lf 3490073) (lf 8117513225325939146764) (lf 4764852231)) (node (lf 2214830097) (lf 117658683621420) (lf 2214830097) (lf 2214830097)) (node (lf 9224227823600260169882) (lf 136347495268392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 1004393987374891044) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093893) (lf 3260741) (lf 6936804524210208047140) (lf 112710479093893)) (node (lf 57728185999399) (lf 113262784528448) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047012421) (lf 1080962874132037676) (lf 7047012421) (lf 7047012421)) (node (lf 7584211023) (lf 14966784056) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182836929063844724740) (lf 3449251) (lf 134151828045866) (lf 10182836929063844724740)) (node (lf 8929061901273753084066) (lf 963849490866372624) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2007251) (lf 9150548929844295155764) (lf 2007251) (lf 2007251)) (node (lf 7986667575) (lf 6936606350433440595976) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 878297595318222876) (lf 9002956972751445442630) (lf 10537361547)) (node (lf 135802102669463) (lf 85766202261532) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555702301) (lf 1004396184519131144) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056863) (lf 7305793433487435923464) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1677860873) (lf 3326245) (lf 6789203541226405904404) (lf 1677860873)) (node (lf 303139) (lf 918841538044854318) (lf 303139) (lf 303139)) (node (lf 12685107357) (lf 1116991671687872552) (lf 12685107357) (lf 12685107357)) (node (lf 7047274535) (lf 1004400584578973734) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956875) (lf 3408207) (lf 8560181053094384680996) (lf 9731956875)) (node (lf 102816082649227) (lf 981897979403911246) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058124478226456770) (lf 119852807749676) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 202318730371182) (lf 1099000917242314812) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 10537312389) (lf 878287698908119056) (lf 9002857885863061717048) (lf 10537312389)) (node (lf 33538930286613) (lf 83565836828696) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426781003847) (lf 981886979388473402) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515448) (lf 81372987424776) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384569869) (lf 1080953531236483100) (lf 51131384569869) (lf 51131384569869)) (node (lf 66524816023607) (lf 1008892084880769052) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304989) (lf 1099000913752653832) (lf 15101304989) (lf 15101304989)) (node (lf 2023647) (lf 8560235080896750436360) (lf 2023647) (lf 2023647)))))) (node (node (node (node (node (lf 155653) (lf 9445859000902036996286) (lf 81373255860236) (lf 155653)) (node (lf 103914386186389) (lf 95668450738216) (lf 103914386186389) (lf 103914386186389)) (node (lf 35737953542169) (lf 7527055294175667142684) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832738461) (lf 1004393985764278284) (lf 14832738461) (lf 14832738461))) (node (node (lf 84122371432581) (lf 3457321) (lf 6936804515414115024916) (lf 84122371432581)) (node (lf 1368227) (lf 1116999921649516590) (lf 1368227) (lf 1368227)) (node (lf 516155) (lf 1008906378532012072) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 1004413778718703654) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706443) (lf 3162451) (lf 120957285662756) (lf 13892706443)) (node (lf 1053944578863022218) (lf 1117005968225271886) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 963882476215304236) (lf 1679437) (lf 1679437)) (node (lf 16175194345) (lf 13153894463) (lf 16175194345) (lf 16175194345))) (node (node (lf 3691192343) (lf 783715955024183312) (lf 108863999754296) (lf 3691192343)) (node (lf 33538661720085) (lf 927825091356852248) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248573974) (lf 8265060181606887161914) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554745) (lf 6272631650169745866760) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1335443) (lf 3260675) (lf 6936741460621285212172) (lf 1335443)) (node (lf 270363) (lf 117658683621416) (lf 270363) (lf 270363)) (node (lf 136351858475188) (lf 918820090991345692) (lf 136351858475188) (lf 136351858475188)) (node (lf 12987084341976450695200) (lf 945860934504169484) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 11476787339) (lf 3195187) (lf 8560181044298291658772) (lf 11476787339)) (node (lf 125355399856260) (lf 1116999922052169780) (lf 125355399856260) (lf 125355399856260)) (node (lf 1614019) (lf 981896874993221672) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 12819185706) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805715081) (lf 3318163) (lf 8560118003799113007142) (lf 10805715081)) (node (lf 11745452175) (lf 684626312492679184) (lf 11745452175) (lf 11745452175)) (node (lf 43435743043599) (lf 8043600166933097791534) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315699) (lf 1099000917913403462) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 878287699444989976) (lf 8560181066288524214332) (lf 1253401)) (node (lf 103916265447573) (lf 8855247886883911794712) (lf 103916265447573) (lf 103916265447573)) (node (lf 2040033) (lf 1117015860944044096) (lf 2040033) (lf 2040033)) (node (lf 8255266875) (lf 8117315064743311228936) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11074084997) (lf 3490065) (lf 107761535320076) (lf 11074084997)) (node (lf 1269903) (lf 100066497314860) (lf 1269903) (lf 1269903)) (node (lf 138001394393267) (lf 95660598984744) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 882810540257738772) (lf 1892547) (lf 1892547))) (node (node (lf 81000833945388945089052676) (lf 3277117) (lf 8560036937906308562980) (lf 81000833945388945089052676)) (node (lf 127005875364007) (lf 927843788759089210) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687883271) (lf 837765192095219756) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250155) (lf 990896933328093234) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161240211) (lf 3457393) (lf 103365502009386) (lf 14161240211)) (node (lf 32439284424723) (lf 918813493921415184) (lf 32439284424723) (lf 32439284424723)) (node (lf 12470404365078690807826) (lf 918833285130879028) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2040053) (lf 16376127604) (lf 2040053) (lf 2040053))) (node (node (lf 101715631349897) (lf 963877532842246168) (lf 134153572876356) (lf 101715631349897)) (node (lf 31339772796967) (lf 8265060162915189489688) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 8855446079352376918102) (lf 138003407855771) (lf 138003407855771)) (node (lf 17248985277) (lf 7231952413996934955016) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 6567779561946705330196) (lf 13355786375)) (node (lf 6509830169) (lf 123158389325868) (lf 6509830169) (lf 6509830169)) (node (lf 33539064504365) (lf 918829986595848232) (lf 33539064504365) (lf 33539064504365)) (node (lf 1908965) (lf 1004406082002976804) (lf 1908965) (lf 1908965))) (node (node (lf 918820095354028164) (lf 3457353) (lf 9002839860469435924516) (lf 918820095354028164)) (node (lf 57728185999369) (lf 131952334995520) (lf 57728185999369) (lf 57728185999369)) (node (lf 180324605132808) (lf 1080963973643681836) (lf 180324605132808) (lf 180324605132808)) (node (lf 16175194319) (lf 1098983324787834936) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268876947) (lf 3219847) (lf 9002839868166017318962) (lf 10268876947)) (node (lf 33538930286643) (lf 8265069165716397735952) (lf 33538930286643) (lf 33538930286643)) (node (lf 16443400341) (lf 918834384642506806) (lf 16443400341) (lf 16443400341)) (node (lf 16577880279) (lf 8559919828922833928200) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 878304192388087836) (lf 9003056054142271029322) (lf 12550627467)) (node (lf 9076653869361651925158) (lf 1008892084880736284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567305453124812828) (lf 1004410478170505224) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 115457138689183988937637950) (lf 7748524298456525225992) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1106053) (lf 8658034753) (lf 6789140486433576091660) (lf 1106053)) (node (lf 103914654638229) (lf 98960543219752) (lf 103914654638229) (lf 103914654638229)) (node (lf 66524279119897) (lf 7527082315773431414812) (lf 66524279119897) (lf 66524279119897)) (node (lf 794719) (lf 860288693293219852) (lf 794719) (lf 794719))) (node (node (lf 83572078723204) (lf 3244331) (lf 9002839851673342902292) (lf 83572078723204)) (node (lf 29140078370853) (lf 98966985769012) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564855) (lf 918836583665713192) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 1004418176765280294) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3293523) (lf 9002956954059747770404) (lf 1187857)) (node (lf 33538124898317) (lf 1008923977362178134) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458639373) (lf 1008919572671741996) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952553) (lf 945863686705791044) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838659591) (lf 79169334018064) (lf 8117477220718175928376) (lf 5838659591)) (node (lf 93091568025198314593222676) (lf 1116976278524985368) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134423) (lf 963882476215304256) (lf 14430134423) (lf 14430134423)) (node (lf 17249018101) (lf 7231862342004387381256) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 872488965) (lf 3482023) (lf 6936777489418304241676) (lf 872488965)) (node (lf 778273) (lf 123156241842216) (lf 778273) (lf 778273)) (node (lf 136351858458776) (lf 1080949679992602652) (lf 136351858458776) (lf 136351858458776)) (node (lf 942181) (lf 1044957718492545036) (lf 942181) (lf 942181))) (node (node (lf 13624500363) (lf 3359031) (lf 134150351650836) (lf 13624500363)) (node (lf 30239724216359) (lf 107214598045750) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 1008919572671741992) (lf 1613893) (lf 1613893)) (node (lf 136355080093924) (lf 1099000916034355242) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1812111379) (lf 3473761) (lf 7305793449980110340134) (lf 1812111379)) (node (lf 131403384938639) (lf 7526974222785304559632) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879339913230) (lf 8043699246124900122670) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1675405039932162148) (lf 990902981514461258) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10330428900450345598984) (lf 107212584615960) (lf 127555966140476) (lf 10330428900450345598984)) (node (lf 134702591025301) (lf 8264961083723387158552) (lf 134702591025301) (lf 134702591025301)) (node (lf 136354475983000) (lf 8043744298613848326220) (lf 136354475983000) (lf 136354475983000)) (node (lf 2056411) (lf 7231889363602151653384) (lf 2056411) (lf 2056411)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 8117459182130410602508) (lf 13221601413)) (node (lf 1564823) (lf 107214866432044) (lf 1564823) (lf 1564823)) (node (lf 138001260109995) (lf 4295327784) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 12819005460) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017453136398098436) (lf 3440961) (lf 8560054952304818077732) (lf 81000834017453136398098436)) (node (lf 1035923583015338118) (lf 1008908582051905594) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007486173319) (lf 819754091852234796) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925325) (lf 1004406083345154104) (lf 1925325) (lf 1925325))) (node (node (lf 29138736029715) (lf 3178869) (lf 8560172049193664806954) (lf 29138736029715)) (node (lf 102816619602099) (lf 7527082309176361648144) (lf 102816619602099) (lf 102816619602099)) (node (lf 16309215443) (lf 7600977391653600460852) (lf 16309215443) (lf 16309215443)) (node (lf 2007269) (lf 1099000918718709842) (lf 2007269) (lf 2007269))) (node (node (lf 6789122479188201341064) (lf 1080971123154092056) (lf 111063962566726) (lf 6789122479188201341064)) (node (lf 93696104730989123407855638) (lf 9150566928849641881624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 122609103093823) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007261) (lf 8560117987306438590472) (lf 2007261) (lf 2007261)))) (node (node (node (lf 13355901063) (lf 3490079) (lf 7748371182666264117268) (lf 13355901063)) (node (lf 10805813401) (lf 136352529055788) (lf 10805813401) (lf 10805813401)) (node (lf 35738221977629) (lf 98960341893160) (lf 35738221977629) (lf 35738221977629)) (node (lf 2007269) (lf 1004413778584485924) (lf 2007269) (lf 2007269))) (node (node (lf 1140973575) (lf 3260747) (lf 9002857874867945439268) (lf 1140973575)) (node (lf 32438747504683) (lf 963882483530252364) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 927843783054671916) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 1004413780195098684) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321931657349) (lf 3441023) (lf 8117450195821876772914) (lf 86321931657349)) (node (lf 33538661834789) (lf 702645107438092312) (lf 33538661834789) (lf 33538661834789)) (node (lf 2007237) (lf 1116992771199598646) (lf 2007237) (lf 2007237)) (node (lf 16577650871) (lf 6272559592575707807752) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 918841536836894748) (lf 127558113624156) (lf 1286173)) (node (lf 1515577) (lf 819740897712635932) (lf 1515577) (lf 1515577)) (node (lf 1810651) (lf 12818907144) (lf 1810651) (lf 1810651)) (node (lf 2105567) (lf 111059801817096) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1597573) (lf 2105593) (lf 8117306059743079727116) (lf 1597573)) (node (lf 121506572181645) (lf 102265520603176) (lf 121506572181645) (lf 121506572181645)) (node (lf 66524279021593) (lf 7527091322972686172188) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843423) (lf 882810539720867852) (lf 1843423) (lf 1843423))) (node (node (lf 2885787659) (lf 3391789) (lf 7305793440084505690132) (lf 2885787659)) (node (lf 55528894308389) (lf 927848737702264884) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288241696) (lf 113254932676648) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032807) (lf 1004403883382341674) (lf 8121032807) (lf 8121032807))) (node (node (lf 1224996691971784712) (lf 3473751) (lf 6789167522324991524902) (lf 1224996691971784712)) (node (lf 1351112876580175884) (lf 1080983768276009050) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1495245658989871116) (lf 1080987063388209196) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 7718199347) (lf 1098986074036666436) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282175639) (lf 927831143100301328) (lf 127555697705016) (lf 12282175639)) (node (lf 134702591025331) (lf 918817891967926296) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 1117004865827602496) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114361) (lf 7748371176069194350600) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 101164465455116) (lf 1409392645)) (node (lf 778255) (lf 131954482479144) (lf 778255) (lf 778255)) (node (lf 67624059232299) (lf 8043699236229295472668) (lf 67624059232299) (lf 67624059232299)) (node (lf 106994141370981130044981282) (lf 1004393986301149204) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42332338626571) (lf 3522871) (lf 6272640672762163413028) (lf 42332338626571)) (node (lf 56628540153895) (lf 1008906383028650038) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369609413) (lf 1080981565829988392) (lf 15369609413) (lf 15369609413)) (node (lf 7181262891) (lf 1004406082942500914) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570453523) (lf 3162467) (lf 8560181054193896308774) (lf 5570453523)) (node (lf 1966254) (lf 918813493921382416) (lf 1966254) (lf 1966254)) (node (lf 999912930287337614) (lf 819754092523339828) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1675403390463279156) (lf 14093639762) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 101715094462601) (lf 878301993096364056) (lf 9003056046445689634876) (lf 101715094462601)) (node (lf 134702322458773) (lf 927825091357048856) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133398278171) (lf 9150566957436944203852) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250203) (lf 7748398197666958622728) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1105927) (lf 3408153) (lf 120955675049996) (lf 1105927)) (node (lf 8191210140627507527822) (lf 112163272884268) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9224227824150620029098) (lf 119852807585832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 1004423673115541524) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720901) (lf 3547567) (lf 7748434241857140441124) (lf 86321394720901)) (node (lf 22542605918217) (lf 112161125400640) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035941177349128326) (lf 927840484519739436) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876173) (lf 1004413779926663224) (lf 1876173) (lf 1876173))) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 115460130095146) (lf 83417800140907063963435012)) (node (lf 133603213615283) (lf 837748699823554576) (lf 133603213615283) (lf 133603213615283)) (node (lf 8929206034056095482002) (lf 8855355988668131672116) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 6051162634893771505672) (lf 2023543) (lf 2023543))) (node (node (lf 6107127819) (lf 89620667007004) (lf 120959567364166) (lf 6107127819)) (node (lf 135802102669491) (lf 85764860084252) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555817037) (lf 1004384089891045384) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056891) (lf 8117414143935113560072) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1140924423) (lf 3227941) (lf 91269397528596) (lf 1140924423)) (node (lf 15100813465) (lf 95668450885678) (lf 15100813465) (lf 15100813465)) (node (lf 11658630518499183001628) (lf 981883680853491752) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 15369543845) (lf 1004418176631062564) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301723147) (lf 3457357) (lf 8560172045895129923620) (lf 5301723147)) (node (lf 90068884532267570048622626) (lf 1008918479804039244) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99740291233317385788735498) (lf 112155286831148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723048) (lf 1004418178241675324) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10268876933) (lf 107214463729699) (lf 9003056040948131495986) (lf 10268876933)) (node (lf 64324987412517) (lf 8043483061248158040088) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443285653) (lf 9150593966940080570422) (lf 16443285653) (lf 16443285653)) (node (lf 70926621122617) (lf 7231790284410349322248) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 33537050976269) (lf 981891931620196380) (lf 9003056058540317540434) (lf 33537050976269)) (node (lf 66524279136309) (lf 927827290380140572) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853149) (lf 1004418174752014344) (lf 14832853149) (lf 14832853149)) (node (lf 2056415) (lf 127552476479496) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1597575) (lf 17248952545) (lf 6789149493632830849036) (lf 1597575)) (node (lf 8117414157133615939732) (lf 112161125400616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614297269) (lf 7600896313666168111132) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843297) (lf 1004413776973873164) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3440943) (lf 7453376399873705295892) (lf 9597722763)) (node (lf 88255274414891845003001860) (lf 1008913530995081268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 131948912050216) (lf 565315) (lf 565315)) (node (lf 7584161833) (lf 882810541734133802) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731956873) (lf 3178845) (lf 6936804525309719674918) (lf 9731956873)) (node (lf 11142112669538808283150) (lf 1117015865977405536) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14832738501) (lf 810743594733699118) (lf 14832738501) (lf 14832738501)) (node (lf 16443662515) (lf 14966898758) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 1008913528579162128) (lf 7305793462074738245692) (lf 12282159239)) (node (lf 99517816152213) (lf 6715425574329711493144) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761433) (lf 1080981565829988416) (lf 1761433) (lf 1761433)) (node (lf 16712016057) (lf 6789149491433807593480) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 4630683653) (lf 3326221) (lf 8117414146134136815628) (lf 4630683653)) (node (lf 1319055) (lf 95662008287276) (lf 1319055) (lf 1319055)) (node (lf 94905178124558541550600218) (lf 8043744272225569259548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 1004400583371014164) (lf 1876163) (lf 1876163))) (node (node (lf 42333143965709) (lf 3359035) (lf 7453232293481722200100) (lf 42333143965709)) (node (lf 88858040197222780681601030) (lf 1116999922186387510) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1117015860944044072) (lf 1630279) (lf 1630279)) (node (lf 1925291) (lf 1004413779524010034) (lf 1925291) (lf 1925291))) (node (node (lf 14161191059) (lf 3211625) (lf 6936804527508742930474) (lf 14161191059)) (node (lf 1466419) (lf 1116971880478474256) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 7600896326860307644468) (lf 1728595) (lf 1728595)) (node (lf 2007283) (lf 14967079004) (lf 2007283) (lf 2007283))) (node (node (lf 101715631349909) (lf 918823944382414872) (lf 111063828348996) (lf 101715631349909)) (node (lf 9002839869819446395028) (lf 1080947480969347096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825607806998102042) (lf 9150566958536455831630) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056413) (lf 7748434226463977652232) (lf 2056413) (lf 2056413)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 8560280119092047478796) (lf 4765048839)) (node (lf 4362346525) (lf 117660831105068) (lf 4362346525) (lf 4362346525)) (node (lf 1548349) (lf 810743593928343592) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 1004396186398179364) (lf 7047258149) (lf 7047258149))) (node (node (lf 702640716170477700) (lf 3293509) (lf 7231952429390097743908) (lf 702640716170477700)) (node (lf 57727112241161) (lf 119857706909760) (lf 57727112241161) (lf 57727112241161)) (node (lf 4765294601) (lf 1116991671687872556) (lf 4765294601) (lf 4765294601)) (node (lf 7584210991) (lf 945860937456959544) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836931262867980292) (lf 3473785) (lf 6936804531906789441586) (lf 10182836931262867980292)) (node (lf 8929043885775664726162) (lf 1008885487811166224) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728661) (lf 9150566944242804670516) (lf 1728661) (lf 1728661)) (node (lf 16712130803) (lf 7231754255613330292744) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 810737553593761820) (lf 9003056051943247773766) (lf 12550643867)) (node (lf 100617327796375) (lf 918820090991149084) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567305453124927564) (lf 1004400582565707784) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 1007735) (lf 107761266884616) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2751602697) (lf 3162407) (lf 6936777493816350752788) (lf 2751602697)) (node (lf 319523) (lf 981880387217866798) (lf 319523) (lf 319523)) (node (lf 12685058205) (lf 837769590141796392) (lf 12685058205) (lf 12685058205)) (node (lf 6912794663) (lf 1004403883113906214) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 3440975) (lf 111061680865316) (lf 9731956871)) (node (lf 129205167055019) (lf 981897981551394894) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043708269824413548682) (lf 123151745286188) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657395039200723048) (lf 891820491177246788) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12147990677) (lf 89619861667856) (lf 7453367412465659838520) (lf 12147990677)) (node (lf 64325524332597) (lf 810731499300388888) (lf 64325524332597) (lf 64325524332597)) (node (lf 47834326425623) (lf 1008908577555349562) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543863466164280) (lf 7748299118475156291592) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85835946946058649289785356) (lf 1116999920441557020) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 31339772715033) (lf 1080949679992438812) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305037) (lf 860268902083624972) (lf 15101305037) (lf 15101305037)) (node (lf 2023615) (lf 9002956938666584981512) (lf 2023615) (lf 2023615)))))) (node (node (node (node (node (lf 155655) (lf 2105473) (lf 8559955859918876213260) (lf 155655)) (node (lf 103914386186381) (lf 107214061027368) (lf 103914386186381) (lf 103914386186381)) (node (lf 66524816023605) (lf 6715425576528734748700) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810589) (lf 860280996711710732) (lf 1810589) (lf 1810589))) (node (node (lf 684626317392527492) (lf 3506473) (lf 101165002326036) (lf 684626317392527492)) (node (lf 1400995) (lf 819754099167117364) (lf 1400995) (lf 1400995)) (node (lf 516151) (lf 1080963973643681832) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 12819152934) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 3195219) (lf 127554355527716) (lf 11745222791)) (node (lf 8633913991695749628042) (lf 1117005970372755534) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458688581) (lf 981896874993221676) (lf 51132458688581) (lf 51132458688581)) (node (lf 17248952553) (lf 13154902084) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838675991) (lf 878300893047848976) (lf 7748524324844804292664) (lf 5838675991)) (node (lf 64325524299813) (lf 981868287690604568) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038389123694614) (lf 8855446063959214129210) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130793) (lf 6567779555349635563528) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1597587) (lf 3285391) (lf 93467883945996) (lf 1597587)) (node (lf 270359) (lf 117660831105064) (lf 270359) (lf 270359)) (node (lf 1116994424628740248) (lf 927827290380304412) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1585337444088922144) (lf 1004418175020449804) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 13624270987) (lf 3227955) (lf 115458653700116) (lf 13624270987)) (node (lf 1026919682161262724) (lf 837769597188259894) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 1008918473160097832) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 11409285162) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 720655664502898824) (lf 3375457) (lf 103365233573926) (lf 720655664502898824)) (node (lf 16040452267) (lf 7526956208386795044880) (lf 16040452267) (lf 16040452267)) (node (lf 61028197556239) (lf 8264961095818015064110) (lf 61028197556239) (lf 61028197556239)) (node (lf 16309182643) (lf 13556768842) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 89620398538776) (lf 111063291478076) (lf 13745439023113)) (node (lf 134702859493557) (lf 9150395792063801491480) (lf 134702859493557) (lf 134702859493557)) (node (lf 1843353) (lf 1117024657037197376) (lf 1843353) (lf 1843353)) (node (lf 8255135803) (lf 8560036922513145774088) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13221568645) (lf 3522833) (lf 8560172032700990390284) (lf 13221568645)) (node (lf 1564827) (lf 100060054863916) (lf 1564827) (lf 1564827)) (node (lf 103916399583387) (lf 98959536521256) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 1004410478975811604) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 9002758795676143108132) (lf 81000834017446539126980612)) (node (lf 127005338427527) (lf 963872585778118714) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821735768159698950) (lf 95661806960684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 1098983324385181746) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161436819) (lf 3482023) (lf 8560136020396645777450) (lf 14161436819)) (node (lf 63225878470707) (lf 1008885487811002384) (lf 63225878470707) (lf 63225878470707)) (node (lf 12470512451469747699730) (lf 1008905279020466228) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114357) (lf 16375513183) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805780617) (lf 981891931351760920) (lf 8117513256112264724548) (lf 10805780617)) (node (lf 31339772796951) (lf 8855355973274968883224) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407790235) (lf 9150593984532266614870) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105565) (lf 7305739390291907379208) (lf 2105565) (lf 2105565)))) (node (node (node (lf 11208351879) (lf 3408159) (lf 6789140490831622602772) (lf 11208351879)) (node (lf 4362346513) (lf 131952334995500) (lf 4362346513) (lf 4362346513)) (node (lf 33539064504349) (lf 1008901980485435432) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443580645) (lf 882810541331480612) (lf 16443580645) (lf 16443580645))) (node (node (lf 918820095555379332) (lf 3490121) (lf 103365099356196) (lf 918820095555379332)) (node (lf 10920940896786378440712) (lf 131954482479168) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 180326886850568) (lf 1116992771199516716) (lf 180326886850568) (lf 180326886850568)) (node (lf 16175194287) (lf 1099000916973879352) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339626131) (lf 3416479) (lf 103366038880306) (lf 99516339626131)) (node (lf 31339638579237) (lf 8265105194513416765456) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810629) (lf 927841584031465526) (lf 1810629) (lf 1810629)) (node (lf 16577880247) (lf 9002641686692668473352) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 89620667170844) (lf 120960372670546) (lf 14698111115)) (node (lf 9076653869361651925142) (lf 1080949679992406044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 891817738707189768) (lf 15101305051) (lf 15101305051)) (node (lf 2105595) (lf 8117459179931387346952) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1138821) (lf 8657969249) (lf 6936714439023520940044) (lf 1138821)) (node (lf 103914654638221) (lf 107214463729704) (lf 103914654638221) (lf 103914654638221)) (node (lf 35737953443865) (lf 9150395794262824747036) (lf 35737953443865) (lf 35737953443865)) (node (lf 778331) (lf 1004403881369075724) (lf 778331) (lf 778331))) (node (node (lf 83572548509830) (lf 3309867) (lf 103364025614356) (lf 83572548509830)) (node (lf 24741763391493) (lf 107214463828020) (lf 24741763391493) (lf 24741763391493)) (node (lf 1564847) (lf 1008908577555300392) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 1004423674323501094) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035172900632860393480) (lf 3342675) (lf 8560280132286187012132) (lf 10035172900632860393480)) (node (lf 33538124849165) (lf 1080981571400237142) (lf 33538124849165) (lf 33538124849165)) (node (lf 1495245658989871172) (lf 1008923970718318636) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 1990771) (lf 1004418178778546244) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 107212047908880) (lf 8560199078488010473528) (lf 5838921751)) (node (lf 103916265447603) (lf 810731499300421656) (lf 103916265447603) (lf 103916265447603)) (node (lf 16577650887) (lf 981896874993221696) (lf 16577650887) (lf 16577650887)) (node (lf 141303956283577) (lf 7305649318299359805448) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 97865930522636) (lf 1409359877)) (node (lf 221207) (lf 123151745310760) (lf 221207) (lf 221207)) (node (lf 1531963) (lf 1116978477548437532) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 1098983321835044876) (lf 876647) (lf 876647))) (node (node (lf 7453250302387237781643) (lf 3408183) (lf 8560280123490093989908) (lf 7453250302387237781643)) (node (lf 25841275035655) (lf 918841538581725238) (lf 25841275035655) (lf 25841275035655)) (node (lf 6778626117) (lf 1117005965339246632) (lf 6778626117) (lf 6778626117)) (node (lf 136355549880550) (lf 860288695843356722) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 3422724115) (lf 3490145) (lf 107763280150566) (lf 3422724115)) (node (lf 8781505959233624260750) (lf 79167790317584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717255) (lf 8265060175009817395246) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724918087124272316468) (lf 1098989372571549770) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 84122774184073) (lf 878297595049787416) (lf 134153036005436) (lf 84122774184073)) (node (lf 103915996881045) (lf 9150404799263056248856) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 8265105227498765598796) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 7305676339897124077576) (lf 2056379) (lf 2056379)))) (node (node (node (lf 11074183301) (lf 3293461) (lf 8560181039900245147660) (lf 11074183301)) (node (lf 1826967) (lf 10939269164) (lf 1826967) (lf 1826967)) (node (lf 138001260109979) (lf 112155286667304) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 9932890132) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720907) (lf 3473729) (lf 6789203550022498926628) (lf 86321394720907)) (node (lf 1035927981061849222) (lf 1008913531397734458) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023044231) (lf 837768490630152236) (lf 127008023044231) (lf 127008023044231)) (node (lf 1974501) (lf 882810542673657912) (lf 1974501) (lf 1974501))) (node (node (lf 15944596496389) (lf 3277173) (lf 108863060230186) (lf 15944596496389)) (node (lf 100617462112403) (lf 9150395787665754980368) (lf 100617462112403) (lf 100617462112403)) (node (lf 16309248211) (lf 7896125296833490157620) (lf 16309248211) (lf 16309248211)) (node (lf 16443547829) (lf 1098999268176199772) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 1116999920173121560) (lf 7748542346939895201862) (lf 1269787)) (node (lf 93696104730989123407757334) (lf 8855446045267516456984) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 134153237332063) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2007229) (lf 7231970428395444469768) (lf 2007229) (lf 2007229)))) (node (node (node (lf 13356032135) (lf 3522847) (lf 8117306064141126238228) (lf 13356032135)) (node (lf 10805813393) (lf 810743601377476654) (lf 10805813393) (lf 10805813393)) (node (lf 35738221912093) (lf 918833285130780712) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876165) (lf 12819136548) (lf 1876165) (lf 1876165))) (node (node (lf 3154255887) (lf 3342667) (lf 7305793448880598712356) (lf 3154255887)) (node (lf 25841543503883) (lf 1008918473160097827) (lf 25841543503883) (lf 25841543503883)) (node (lf 58829979623499) (lf 1008908577555300396) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 12617244732) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339658901) (lf 3539327) (lf 8560172053591711318066) (lf 99516339658901)) (node (lf 33538661834773) (lf 702645107706527768) (lf 33538661834773) (lf 33538661834773)) (node (lf 1613973) (lf 8265060179407863906358) (lf 1613973) (lf 1613973)) (node (lf 9150697582724241866934) (lf 6567707497755597504520) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537051025429) (lf 927831143905607708) (lf 134155183489116) (lf 33537051025429)) (node (lf 35737953558581) (lf 837755296490553372) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 9127583752) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 7748542312855034740744) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1138823) (lf 2105585) (lf 8560027917512914272268) (lf 1138823)) (node (lf 121508719730829) (lf 107214866432040) (lf 121508719730829) (lf 121508719730829)) (node (lf 94298575369917379513745432) (lf 8264961085922410414108) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1827035) (lf 1004410478438940684) (lf 1827035) (lf 1827035))) (node (node (lf 5033271307) (lf 3457325) (lf 107762072190996) (lf 5033271307)) (node (lf 88253503491431971867082756) (lf 981883685752750132) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806492703664705601568) (lf 117653516058664) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8121032805) (lf 860290894329774122) (lf 8121032805) (lf 8121032805))) (node (node (lf 1224996691971768328) (lf 3490135) (lf 6936741474914936373286) (lf 1224996691971768328)) (node (lf 1433647) (lf 1117012567442522202) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 1117015860944044076) (lf 13758980293) (lf 13758980293)) (node (lf 16577896691) (lf 1099000917779185732) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429659287) (lf 963877532305375248) (lf 134152767569976) (lf 14429659287)) (node (lf 103915996995749) (lf 1008889885857513496) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798001593970114710) (lf 1008919572671742016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018089) (lf 8117306057544056471560) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 8560117989505461846028) (lf 2483134469)) (node (lf 86441664369572614215221262) (lf 136350381572136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 32439015923739) (lf 8265060165114212745244) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 860280997248581652) (lf 1892581) (lf 1892581))) (node (node (lf 24740957888523) (lf 3178809) (lf 6567788577942053109796) (lf 24740957888523)) (node (lf 56627600613383) (lf 1008913531129298998) (lf 56627600613383) (lf 56627600613383)) (node (lf 13758931077) (lf 1008926169741606952) (lf 13758931077) (lf 13758931077)) (node (lf 1958123) (lf 882810542271004722) (lf 1958123) (lf 1958123))) (node (node (lf 10134659219) (lf 3260771) (lf 127554489745446) (lf 10134659219)) (node (lf 16107552912) (lf 963849490866176016) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998050958) (lf 9150404814656219037748) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1675405039932047412) (lf 14966997074) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 10268893321) (lf 837759151089598488) (lf 7453376426261984362564) (lf 10268893321)) (node (lf 6936804533563976614036) (lf 963853888912883736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 67626072694859) (lf 8855446073854818779212) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 8117333079141820743688) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 127552744914956) (lf 2617319431)) (node (lf 1318945) (lf 113260637044780) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029082) (lf 123151745122344) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 1098983322371915796) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 3178821) (lf 8560090981101837107236) (lf 112709673787525)) (node (lf 57727112241189) (lf 112163272884288) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 981883680853491756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957100675276) (lf 12819300408) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 10182728842672787832836) (lf 3375481) (lf 120957688315946) (lf 10182728842672787832836)) (node (lf 133603213631667) (lf 8264979093723850162192) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810643) (lf 9150503893848021368884) (lf 1810643) (lf 1810643)) (node (lf 8121147479) (lf 6124949611188743929864) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 107212853051420) (lf 127556637229126) (lf 6107389979)) (node (lf 101717107859607) (lf 810733698323644444) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 1004392885984198664) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 8560136001704948105224) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1140924421) (lf 3260709) (lf 8117315071340380995604) (lf 1140924421)) (node (lf 15100813457) (lf 107214061174830) (lf 15100813457) (lf 15100813457)) (node (lf 103916399665309) (lf 1008905279020367912) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892455) (lf 1044940127917113380) (lf 1892455) (lf 1892455))) (node (node (lf 5301723143) (lf 3490125) (lf 108862657576996) (lf 5301723143)) (node (lf 90068884478223274941366282) (lf 1080976071694614604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 113254932676652) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200723048) (lf 990896933999181884) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12147957909) (lf 878285499884830736) (lf 103366441533496) (lf 12147957909)) (node (lf 64324987412501) (lf 8264843990133075312664) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269451923604) (lf 918836583665762362) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528306077753) (lf 7305577260705321746440) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129237020685) (lf 1008895937198424092) (lf 9003056064037875679324) (lf 51129237020685)) (node (lf 35737953558569) (lf 963856087935975452) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101305037) (lf 1044940126038065160) (lf 15101305037) (lf 15101305037)) (node (lf 2056383) (lf 134149546344456) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1204363) (lf 3162371) (lf 6936723446222775697420) (lf 1204363)) (node (lf 8117414157133615939724) (lf 112163272884264) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 136901614297241) (lf 8264979100320919928860) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585337444088922204) (lf 12818939916) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 10403029131) (lf 3506479) (lf 108861583835156) (lf 10403029131)) (node (lf 88255274414894044026257412) (lf 1080962877555081268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 136347495432232) (lf 581699) (lf 581699)) (node (lf 8121032745) (lf 1004410480452206634) (lf 8121032745) (lf 8121032745))) (node (node (lf 88520417976457) (lf 3244381) (lf 7231952430489609371686) (lf 88520417976457)) (node (lf 11142328850567594852366) (lf 1117024662070427760) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758931085) (lf 7527082325669036064814) (lf 13758931085) (lf 13758931085)) (node (lf 16577880275) (lf 1004418178912763974) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 1080971122617221136) (lf 107764756545596) (lf 14429642887)) (node (lf 134702322573477) (lf 810731500105793560) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711950551) (lf 1008926169741606976) (lf 16711950551) (lf 16711950551)) (node (lf 9445854497302812360888) (lf 6936723444023752441864) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630814725) (lf 3375377) (lf 8560136003903971360780) (lf 4630814725)) (node (lf 1564833) (lf 107214061027372) (lf 1564833) (lf 1564833)) (node (lf 94905178124557991190806554) (lf 8265105201110486532124) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876131) (lf 1004403881905946644) (lf 1876131) (lf 1876131))) (node (node (lf 42334217707533) (lf 3391803) (lf 91270471270436) (lf 42334217707533)) (node (lf 88859811084653856798556166) (lf 102265520652346) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839118407) (lf 1117024657037197352) (lf 5839118407) (lf 5839118407)) (node (lf 16040943819) (lf 12819251250) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3285391) (lf 7305739408983605051434) (lf 12013723795)) (node (lf 32439284441139) (lf 810727101253910544) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026216531) (lf 8043618184630142189620) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662517) (lf 15570821224) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094446217) (lf 918841536568459288) (lf 115461874925636) (lf 101715094446217)) (node (lf 9002857884217955877012) (lf 1116976278525181976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733439131) (lf 8855446074954330406990) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056381) (lf 8117369107938839773192) (lf 2056381) (lf 2056381)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 9003001976861882023948) (lf 9597689991)) (node (lf 6509830173) (lf 119857706909740) (lf 6509830173) (lf 6509830173)) (node (lf 35738222026805) (lf 819750793317302312) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564549) (lf 1004400584444756004) (lf 7852564549) (lf 7852564549))) (node (node (lf 7526974222789667537028) (lf 3342661) (lf 101166076067876) (lf 7526974222789667537028)) (node (lf 31338833158153) (lf 119859854393408) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047012361) (lf 837769590141796396) (lf 7047012361) (lf 7047012361)) (node (lf 7449731119) (lf 1004418177973239864) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836931263069331460) (lf 3506553) (lf 7231952437086679138354) (lf 10182836931263069331460)) (node (lf 8929061900174174208146) (lf 1116971880478670864) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832787605) (lf 9150593965840568942644) (lf 14832787605) (lf 14832787605)) (node (lf 16712130791) (lf 7305541231908302716936) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 878300893853155356) (lf 115462277578826) (lf 14698127515)) (node (lf 135801968418983) (lf 927827290380107804) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839366271999406604316) (lf 860288693024784392) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1007727) (lf 9002893888271801679880) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2751668233) (lf 3211559) (lf 97866467393556) (lf 2751668233)) (node (lf 352291) (lf 981891932828155950) (lf 352291) (lf 352291)) (node (lf 103916332548252) (lf 100059853537320) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040927463) (lf 1004406082137194534) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745239183) (lf 3457359) (lf 8117477209723059650596) (lf 11745239183)) (node (lf 837765199679471754) (lf 1008919577168183374) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634004080183119200394) (lf 131948912050220) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 202318730371176) (lf 1004411581708681284) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 12147925125) (lf 107212047712272) (lf 107764488110136) (lf 12147925125)) (node (lf 31339638464533) (lf 819738698689347608) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672326) (lf 1080966172667019322) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710259417144) (lf 8117233999950018412552) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127537679366701088780) (lf 10939105320) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 66524279136297) (lf 1116978477548273692) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890863261) (lf 1004384090159480844) (lf 123709890863261) (lf 123709890863261)) (node (lf 1958111) (lf 8560280116893024223240) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 155659) (lf 8658034801) (lf 6125057699778824273932) (lf 155659)) (node (lf 121506572230797) (lf 98959536488483) (lf 121506572230797) (lf 121506572230797)) (node (lf 31339638497305) (lf 6862999529118679597084) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832738461) (lf 860285394758287372) (lf 14832738461) (lf 14832738461))) (node (node (lf 684626317392527492) (lf 3522857) (lf 8117396136133673811988) (lf 684626317392527492)) (node (lf 1466531) (lf 878301994975412276) (lf 1466531) (lf 1466531)) (node (lf 516143) (lf 1116992771199516712) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 11140849702) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706439) (lf 3227987) (lf 134151425392676) (lf 13892706439)) (node (lf 33538124898341) (lf 981902377450422358) (lf 33538124898341) (lf 33538124898341)) (node (lf 42336231399437) (lf 1008918473160097836) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974505) (lf 13154115652) (lf 1974505) (lf 1974505))) (node (node (lf 3691175955) (lf 837759150552727568) (lf 8560181064089500958776) (lf 3691175955)) (node (lf 64325524299797) (lf 1008889885857480728) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430134471) (lf 9150593969139103825978) (lf 14430134471) (lf 14430134471)) (node (lf 136905775456441) (lf 6789140484234552836104) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 8560054939110678544396) (lf 7158066364012550996100)) (node (lf 270351) (lf 119857706909736) (lf 270351) (lf 270351)) (node (lf 1116994424628740248) (lf 963856087936139292) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1153045214564941984) (lf 990896930777956364) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 11476885643) (lf 3309875) (lf 120956211920916) (lf 11476885643)) (node (lf 1026919682161262724) (lf 878304194132918326) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 1080976068271767592) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 1004418177033715754) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1204243) (lf 3408225) (lf 8117414160427787976742) (lf 1204243)) (node (lf 11745419407) (lf 9150269686876188377104) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423038629232654) (lf 1008901980485582894) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9224480056519836713138) (lf 14966931530) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 107212584583192) (lf 115461338054716) (lf 31337759285257)) (node (lf 101716973625493) (lf 819738699360550936) (lf 101716973625493) (lf 101716973625493)) (node (lf 2039961) (lf 8043708269816829296716) (lf 2039961) (lf 2039961)) (node (lf 2056435) (lf 6567806576947399835656) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 108861046964236) (lf 10000375941)) (node (lf 1826971) (lf 102265520603180) (lf 1826971) (lf 1826971)) (node (lf 138001394393259) (lf 100059182366760) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 1004411578487455764) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136398098442) (lf 3375425) (lf 6936741473815424745508) (lf 81000834017453136398098442)) (node (lf 819750800901554310) (lf 981886984287633466) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023109831) (lf 918829986595848236) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974507) (lf 1099000916571226162) (lf 1974507) (lf 1974507))) (node (node (lf 1220629) (lf 3506545) (lf 7305793452179133595690) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 1116971880478507024) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512453668770955282) (lf 1080962874132135988) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114405) (lf 16376389748) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416458905) (lf 1008895936929988632) (lf 9003002007648207601732) (lf 12416458905)) (node (lf 30239992635415) (lf 9150503878454858579992) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 9150666047623862812768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105533) (lf 101164197019656) (lf 2105533) (lf 2105533)))) (node (node (node (lf 13355835527) (lf 3440927) (lf 6936714443421567451156) (lf 13355835527)) (node (lf 6509830161) (lf 131954482479148) (lf 6509830161) (lf 6509830161)) (node (lf 33539064438813) (lf 819754091852234792) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638241477) (lf 1004410480049553444) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3162443) (lf 8117414159328276348964) (lf 1171471)) (node (lf 10920940896786378424328) (lf 136352529055808) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 180326886834184) (lf 102258876825644) (lf 180326886834184) (lf 180326886834184)) (node (lf 16040943823) (lf 882810542942093372) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537312403) (lf 3359103) (lf 9002857882564526833714) (lf 10537312403)) (node (lf 31339638579221) (lf 8265123208911926280208) (lf 31339638579221) (lf 31339638579221)) (node (lf 2007261) (lf 1008906378532094006) (lf 2007261) (lf 2007261)) (node (lf 16577781975) (lf 6051198663690790535176) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 107212853215260) (lf 127557442535506) (lf 14698373275)) (node (lf 9076653869361651826838) (lf 1116978477548240924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 1004411577682149384) (lf 15101305051) (lf 15101305051)) (node (lf 2105591) (lf 8560181037701221892104) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1204357) (lf 8657969217) (lf 7231862344203410636812) (lf 1204357)) (node (lf 121506840682637) (lf 100066497314856) (lf 121506840682637) (lf 121506840682637)) (node (lf 66524816023593) (lf 6863008536317934354460) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 860290892316508172) (lf 778327) (lf 778327))) (node (node (lf 83572548509828) (lf 3326251) (lf 8117414150532183326740) (lf 83572548509828)) (node (lf 55528357437477) (lf 918841538447507508) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806208975238779568160) (lf 1116994970222805032) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 1099000915765919782) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1224988445433233416) (lf 3359063) (lf 9003001990056021557284) (lf 1224988445433233416)) (node (lf 1351112876580225060) (lf 1117010368419266646) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 12249052438445024641036) (lf 1080981565829988396) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7852679251) (lf 990899682979577924) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893331) (lf 918823943845543952) (lf 115461069619256) (lf 10268893331)) (node (lf 101716973740197) (lf 819738698689380376) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430036119) (lf 1008918473160097856) (lf 14430036119) (lf 14430036119)) (node (lf 16712114409) (lf 7453223270889304653832) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 6936804511016068513804) (lf 2483101701)) (node (lf 221199) (lf 123158389325864) (lf 221199) (lf 221199)) (node (lf 33539064487979) (lf 7600977378459460927516) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 1099000914021089292) (lf 942183) (lf 942183))) (node (node (lf 1155085) (lf 3424567) (lf 9003001981259928535060) (lf 1155085)) (node (lf 56628003282983) (lf 927841589735833654) (lf 56628003282983) (lf 56628003282983)) (node (lf 5167947781) (lf 981902372551442472) (lf 5167947781) (lf 5167947781)) (node (lf 136355549880548) (lf 1004403883919212594) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 5570207763) (lf 3514795) (lf 8117450189224807006246) (lf 5570207763)) (node (lf 16174669969) (lf 810727101253877776) (lf 16174669969) (lf 16174669969)) (node (lf 113813078204559) (lf 9150593962542034059310) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675405039932162100) (lf 1099000918181838922) (lf 1675405039932162100) (lf 1675405039932162100))) (node (node (lf 101715094462613) (lf 878300893584719896) (lf 8560280145480326545468) (lf 101715094462613)) (node (lf 134702859460773) (lf 8264979098121896673304) (lf 134702859460773) (lf 134702859460773)) (node (lf 51133398278219) (lf 8265123241897275113548) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 7453250292487068925960) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13221666949) (lf 3326229) (lf 111060070252556) (lf 13221666949)) (node (lf 1564815) (lf 13086752812) (lf 1564815) (lf 1564815)) (node (lf 138001260044443) (lf 113254932512808) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 14966489108) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787531) (lf 3506497) (lf 6936777502612443775012) (lf 112709673787531)) (node (lf 8486322024707295297670) (lf 1080966176089964602) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575865442498) (lf 98960341893164) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175112397) (lf 1004410481391730744) (lf 16175112397) (lf 16175112397))) (node (node (lf 29139004497941) (lf 3309941) (lf 8560181056392919564330) (lf 29139004497941)) (node (lf 133602945179827) (lf 819734301314039824) (lf 133602945179827) (lf 133602945179827)) (node (lf 14698569875) (lf 8043699249423435006004) (lf 14698569875) (lf 14698569875)) (node (lf 2007221) (lf 1099005865245966440) (lf 2007221) (lf 2007221))) (node (node (lf 3959660571) (lf 89620666974236) (lf 9002920943954426413126) (lf 3959660571)) (node (lf 101717107957927) (lf 9150593950447406153752) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1004379691844468744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1810621) (lf 7305757404690416893960) (lf 1810621) (lf 1810621)))) (node (node (node (lf 7305658333200028598407) (lf 3178789) (lf 8560027921910960783380) (lf 7305658333200028598407)) (node (lf 15100813469) (lf 878300895061114926) (lf 15100813469) (lf 15100813469)) (node (lf 33538661785629) (lf 927840484519739432) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876133) (lf 11006631972) (lf 1876133) (lf 1876133))) (node (node (lf 5301739535) (lf 3375437) (lf 107763145932836) (lf 5301739535)) (node (lf 58827831877675) (lf 1008918477656555596) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 1080966172666970156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040714415) (lf 14966816828) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537345173) (lf 10939293740) (lf 115460666966066) (lf 10537345173)) (node (lf 64325524299827) (lf 702645109048705048) (lf 64325524299827) (lf 64325524299827)) (node (lf 2007189) (lf 9150503894947532996662) (lf 2007189) (lf 2007189)) (node (lf 2039929) (lf 6789068426640514777096) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477269) (lf 927848736091652124) (lf 134155988795496) (lf 33537319477269)) (node (lf 31339772813353) (lf 85766202294300) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853197) (lf 14966390792) (lf 14832853197) (lf 14832853197)) (node (lf 2056439) (lf 115457848393736) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204359) (lf 2105569) (lf 9002749775282748817420) (lf 1204359)) (node (lf 6936696433977169445004) (lf 10939269160) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 94300641405253634983526424) (lf 837755296893321244) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1827031) (lf 1004411577950584844) (lf 1827031) (lf 1827031))) (node (node (lf 5033287691) (lf 3359023) (lf 8117450179329202356244) (lf 5033287691)) (node (lf 88255274414894044227608610) (lf 981891933230809140) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11806492703664705568800) (lf 119852807749672) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121098345) (lf 846770194809847850) (lf 8121098345) (lf 8121098345))) (node (node (lf 79724190736521) (lf 3391835) (lf 8560054953404329705510) (lf 79724190736521)) (node (lf 25841409253391) (lf 1080987066810892384) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738507) (lf 1117024657037197356) (lf 14832738507) (lf 14832738507)) (node (lf 16846332147) (lf 1004413780866187334) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 981874338628845584) (lf 8560235107285029503032) (lf 12282159251)) (node (lf 103915996995733) (lf 1080947480969183256) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843415) (lf 1080977167783411776) (lf 1843415) (lf 1843415)) (node (lf 141303956185273) (lf 8560027915313891016712) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 9002839847275296391180) (lf 4630618117)) (node (lf 1319067) (lf 136352529055784) (lf 1319067) (lf 1319067)) (node (lf 67623924949035) (lf 8855355975473992138780) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 1004396185324437524) (lf 1925349) (lf 1925349))) (node (node (lf 24740152582149) (lf 3211577) (lf 6789149506826970382372) (lf 24740152582149)) (node (lf 30239724199943) (lf 1080971125167358006) (lf 30239724199943) (lf 30239724199943)) (node (lf 15369543813) (lf 1117012562409111592) (lf 15369543813) (lf 15369543813)) (node (lf 2056427) (lf 1004410480989077554) (lf 2056427) (lf 2056427))) (node (node (lf 10403094675) (lf 3309923) (lf 134151559610406) (lf 10403094675)) (node (lf 16107552912) (lf 981863889644093456) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998018190) (lf 837768491032854580) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114419) (lf 14765514844) (lf 16712114419) (lf 16712114419))) (node (node (lf 12416393367) (lf 878304192119652376) (lf 108864805060676) (lf 12416393367)) (node (lf 9002857885867424759972) (lf 981868287690801176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 67626072694811) (lf 9150593979034708475980) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056437) (lf 8560054936911655288840) (lf 2056437) (lf 2056437)))) (node (node (node (lf 4764803079) (lf 3473689) (lf 134149814779916) (lf 4764803079)) (node (lf 2214830105) (lf 113262784528428) (lf 2214830105) (lf 2214830105)) (node (lf 9224227824150619963546) (lf 131948911886376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 1099000914557960212) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479126669) (lf 3227973) (lf 9002812838871671652388) (lf 112710479126669)) (node (lf 31338833174537) (lf 113260637044800) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466157489704943750) (lf 1008905279020367916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 12348809272) (lf 1957999) (lf 1957999))) (node (node (lf 10182836931263069331474) (lf 3424633) (lf 127554758180906) (lf 10182836931263069331474)) (node (lf 6863008549520194945170) (lf 927820693310537744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728709) (lf 9150512901047276126260) (lf 1728709) (lf 1728709)) (node (lf 8121147447) (lf 6789032397843495747592) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 783715955829489692) (lf 134153707094086) (lf 10537361555)) (node (lf 135802102669479) (lf 837755296490520604) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398229021) (lf 1004393985495842824) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 9002857859474782650376) (lf 1056879) (lf 1056879)))) (node (node (node (lf 22541666230281) (lf 3309861) (lf 93468420816916) (lf 22541666230281)) (node (lf 1335331) (lf 918829992434565166) (lf 1335331) (lf 1335331)) (node (lf 12685107381) (lf 1080962874132037672) (lf 12685107381) (lf 12685107381)) (node (lf 7047274567) (lf 1099000915631702052) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301985295) (lf 3359055) (lf 8117459195324550135844) (lf 5301985295)) (node (lf 90068884532266470469812234) (lf 963883583041880142) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129207314800843) (lf 117653516058668) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723713640) (lf 1098983325056270396) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 99516339626117) (lf 734172510832263184) (lf 8560136028093227171896) (lf 99516339626117)) (node (lf 33538930286629) (lf 9150287705672744402968) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 927843783054721082) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 7453151213295266594824) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 51131384569877) (lf 1008913529384468508) (lf 51131384569877) (lf 51131384569877)) (node (lf 35737953558553) (lf 981870486713892892) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843421) (lf 1098983321566609416) (lf 1843421) (lf 1843421)) (node (lf 2023663) (lf 8117513223126915891208) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1335435) (lf 3195139) (lf 91268860657676) (lf 1335435)) (node (lf 8117414155484147122316) (lf 113260637044776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 136901614280857) (lf 8855274910680699322396) (lf 136901614280857) (lf 136901614280857)) (node (lf 1585320401457348640) (lf 9396019212) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 11476770955) (lf 3522863) (lf 7748524305053594992660) (lf 11476770955)) (node (lf 98967120789636) (lf 1080971125033140276) (lf 98967120789636) (lf 98967120789636)) (node (lf 614467) (lf 927853678659469352) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820840) (lf 1004411579963850794) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731940489) (lf 3277149) (lf 7305739406784581795878) (lf 9731940489)) (node (lf 11142328850567594819598) (lf 684626310882066448) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832738445) (lf 9150395804158429397038) (lf 14832738445) (lf 14832738445)) (node (lf 16577880243) (lf 1004423676470984774) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 1116982327450206224) (lf 8560172059089269456956) (lf 14429905047)) (node (lf 134702322573461) (lf 7527082313574408159256) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101255833) (lf 1080983764853276736) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 91268592222216) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9463472261) (lf 3440913) (lf 9002857861673805905932) (lf 9463472261)) (node (lf 1826977) (lf 98966985670700) (lf 1826977) (lf 1826977)) (node (lf 103916399648939) (lf 8855446047466539712540) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 860290892853379092) (lf 1925351) (lf 1925351))) (node (node (lf 42334217805837) (lf 3440955) (lf 7748380198661611896868) (lf 42334217805837)) (node (lf 88859811120682653817520134) (lf 107214866481210) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6912925767) (lf 810743593928343596) (lf 6912925767) (lf 6912925767)) (node (lf 16040943787) (lf 945860937054306354) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 3375473) (lf 101166478721066) (lf 14161207443)) (node (lf 32439150206995) (lf 819734300642869264) (lf 32439150206995) (lf 32439150206995)) (node (lf 50033618214931) (lf 8264979113515059462196) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662517) (lf 15570108511) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268876937) (lf 927848735823216664) (lf 120959433146436) (lf 10268876937)) (node (lf 9002857885867424645268) (lf 7896125281440327368728) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 138003542139083) (lf 9150593980134220103758) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846135485) (lf 8560090965708674318344) (lf 16846135485) (lf 16846135485)))) (node (node (node (lf 10134560903) (lf 3473693) (lf 9003056020057410568204) (lf 10134560903)) (node (lf 2214797329) (lf 119859854393388) (lf 2214797329) (lf 2214797329)) (node (lf 35738222026797) (lf 837765192095219752) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564517) (lf 860288694903832612) (lf 7852564517) (lf 7852564517))) (node (node (lf 918813498284261508) (lf 3211591) (lf 7748461263454904713252) (lf 918813498284261508)) (node (lf 57728185999397) (lf 123156241842240) (lf 57728185999397) (lf 57728185999397)) (node (lf 7046995977) (lf 100059853537324) (lf 7046995977) (lf 7046995977)) (node (lf 16175194347) (lf 990896933730746424) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321931657363) (lf 3539321) (lf 101167015591986) (lf 86321931657363)) (node (lf 8929061901273685835922) (lf 8265060158517142978576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443400389) (lf 9150666023434607001652) (lf 16443400389) (lf 16443400389)) (node (lf 16712130775) (lf 76974940848136) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 878301993364799516) (lf 120959835799626) (lf 12550627475)) (node (lf 135801968418967) (lf 963856087935942684) (lf 135801968418967) (lf 135801968418967)) (node (lf 1567305453124927516) (lf 1004403881100640264) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 974959) (lf 7453376393276635529224) (lf 974959) (lf 974959)))) (node (node (node (lf 79790579942186610048679940) (lf 3375401) (lf 8560090972305744085012) (lf 79790579942186610048679940)) (node (lf 417827) (lf 1008901984982138926) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 918834384642424872) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 1004410480183771174) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892722831) (lf 3490127) (lf 8560199067492894195748) (lf 13892722831)) (node (lf 1053944579064422562) (lf 1008919579315667022) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058123378647646346) (lf 136347495432236) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194345) (lf 909834889686761540) (lf 16175194345) (lf 16175194345))) (node (node (lf 6641530511650192507012) (lf 89619861700624) (lf 8117450199120411656248) (lf 6641530511650192507012)) (node (lf 64325255864357) (lf 83567179005976) (lf 64325255864357) (lf 64325255864357)) (node (lf 12617996332616565440534) (lf 1116994970222854202) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710125199416) (lf 8559955857719852957704) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85837127663781805736280076) (lf 4496654376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 66524279136281) (lf 6715398554930970476572) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101304989) (lf 860277698176778252) (lf 15101304989) (lf 15101304989)) (node (lf 1958079) (lf 9003056017858387312648) (lf 1958079) (lf 1958079)))))))
set_option maxRecDepth 524288 in
private def p33562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd72182c2850609135e25284d689a7129426944cf894a133a268c4a509a113f625384fc89ff129c27f52038dc6480a2e7c6150b9d172e30a85ca8b9318542e445cd8c2a17328b1c4a722c5189e3098626a5df129497752c78cde499a94fc285253d194632892c6876719c41d942a585020a92110c2870441239e24588e6a60b04b41a3929302b54c0e0d49301925221564ac8854a5ff1a34165486590ca08d2450c8a112c2252c398488192b2220297ec8b1122b24bc48a48af92b222ba97dc73125f3236c4a752f78646028c18052f5909a253a979c6c70d9a194a978c1e5245d0cae401832b04a54bbe036868d09ad4bb614387ad0f4e0d7a080c1050202009a975c0130c760a8a974c643003649da973c60b10221882972c7ab0be61f42971c28100864ae431a82a2a5c30a04341921500160b3296fc1e501f2094a96ec6630d554b6e13492c8a5b309c40e552d78f5a114a312c60b0c494b5634186aa8dbf1b8436f8652a5a7122c0c983e0a5a324a44abc95912ad4b3e96792d116fe0fe45be52d188220ffc63e52cf88260ff42078ba69eb33d6496781f703f23d42967cf7d03e63d82966c6830d4d3d667b88f5903ea3f4a94bc06100820212678c32105fd321e3399296975b321c5d64c2199e230b4610845f17f94b2e40a9261256e194a964c60b10221884959d26b092933c69598cff08c233c2047c047011d4b1e321801b059911562448454a58b08dc12081ca911f23144474c87a58a10341fb8c86a58b32741fd8d6aa58708fc12681ca975b2eb45c583f517794b0695a826b0482086a95fc0130036021295ed2b725714aee1af802705f2078c22b52b980c20b3295bc68b0d0e200a1a3c27f068d4ad613581caa567119c2368d7ea5631eb422a5261902a4982957c66f054520ce4918832a55b28844df840d15b14aae02081bf01154aa6141868305914a9e076831ea54b09b423c86072541115e2448456a54712243d68456a543076c10e529f8d8a02ac18151fb8dda1ba432942f784fa024c17b4d35a3f64a7c9508d33082234d2950c3f707fe352294fd1fb174a2e6c1fc8b9ca53b09f404c82f6854f0a0415348db9246236a152c67300a20a9294dd23902b12136491884c853f012414f49098cbe09e44848903127a258443a894b0536104c39842a780920a9a94cc49b0a1607d4923925b11ba213e462884ea52f014415152058d1a481294ac6630d060392944c7f50fe20b1419646238c16203431143b385020ecc9445293a51a211a948c0e51026200a3cbc4a50c32185c26b47878f0e1e5c401528f865a029408484fc85eb026417a528d92c22282945c281074e4a2602682a4a50f03fc0925285828a154a1e5c48507954996240926485970a0c036832905954a0e1e79204a503028427d527f8c2e066401381d704a549f6463889792d2225a93dc23d049e04920fec60b0c4607f493cc92710bb259442e40e58f521e9c32940e181c20034072527785060b2a93ac0a109f948161419204a4e707442dc45358c32042429a5271814213fa937c6630d721b52936c60b04d24994311926b919e24b6497892ca4d319a4933c049054549961348496a4c71e940ea8438a4c31b7c401525f809e12e292ec7430fa10886392814506b5087e10f82370441496e1ba812d02b5496620683fb1ac5495e32d829aa4ab21c4417c963105d494e18a810b066949463d68802a49f243c4b48850a49b00fc08f80dea49709e41c28307053912c624d84b0823b083408e80daa49318f431b830091cf1dac0cf83e48373239c4b088d4835b06e40d68252a48f197401d84b0a48b1c1437f8802a48704bc0ad52418cbe0e2414e523f84ba08d4310886312d2249291ec4a10e1e04bc2a3523b82b648e643a884b927a212a91bc04b097148d60c28755035648ce3be923190b224bc4ae522f8f56172a916c6690541023e04f80da811b023c005808ca4571e143ca8802a453129c36280ab09f9489e04f8321060104de0bf801d026a048406d4135826e04d412945358dde14d2912c6190dde14e2911c287073e462a910c1930832072a90fc6190a6948763f186fb12ce25a449f521b92c2239a90cc671242124ee018802b208523ce4a288f29113258444448b5916a105a412c82512112086410893a91bf208446f521785020e9c14f52158cd20a8a43ec96310f9484e140829e85470a04151487b92c221ea445c9531115484614082a6a41f0454420c92b033b2514420419983320674013520d8336065c013520b8322063c01352098f5607742e5520781da044a902c06d0599480e30a84f50a6912562408494905724ac41589430df148061c8813906b547fe8ff840507da100464351ffa3fe35ac1f78c9ca3ff0fcc2048c7ca3f747ec8ff840b07e62e9a8ffd1fb1ad60fc45de51fb880a0fb42018baca31704e438d835aa2ff08e4120821ca2f745ec8bf8507231545ee284850b22f5458e0ec81dd09fd0a6613c8298a2b7458c8ff915a86c747ec900836306ee4342900d16506ca43928ffd1ff21d60d948b35163a2c60dec1b1837721ad47fe1b4837f219d456e8ad9163a2c60dbc1c290cca2c7438c1b59162a2b743648ad837322f147f62018405139947ee8af90dd06d645d28fcd1f923f600ac0179000a3f747e47b380351ea147e6016803300723d4a8fbc2690925) (ReplayFast.packedGroup 6 0x4eae175843aa75324442c15321902e4c82980c625260206aa9d3c0d902f208629d2c80f27014e8e40b8d58a74321e446e532780f24c9a9cfc89710794e7612481caa7371e9427585b8a733124c98f81aaa72f48341f3539581ee14aa9c9c7b50b9d4e4625e938f8eb24e360c68582a717064c1f2538981de14ac26e86faa70f03b49c2c49526a204429c1c6db27034d549bfc9490df14df60ea87a50875217e42f8d5d08b64d346a4537b83260f9a9bbc06124ed4d5e111843a90bf4d5c63c845b103635249bc8b4d00f64ddc9908c0d04e6189c2e8885ea6f3206c9955377974a10ac046840d1f8d4dd60e4808ca6e74d4424a45f98bf2189a9b8c1dd0b994dbe36c8528a6db01ec089536b8d1a13529b4c24302494d5e3e39356a6cf233c4968d4904d2357c4078624a6bb1b649ae8d1ea6cb1a6c37b53638db2355a9b0c26b02de0862117c22f26bf0c2421d535d9aae13d627a8534a6474c8c37c4d5984ea17d62fa86268b0b16146ac535b89ea4d660f387b50b994d5e22d9357181a35249a693211ab94d5e63c8d5f0d36116c6a486fda6aa233449e86f78dfa1f5c37b535584b64d4e4078494a6a3210c467534f84d2204424a88c9061f224c187534d84d24d2e40884952693233c4968624a64317fc9905347862622544665345902212529a1c04324214d0693c81fea67f20744238158a67b0674089533b8d36441299cc0ff24054cde99186faa66b19943555333927a1bea998c1cf03fd4cbe3d585cc90bf09642fd85e71aaa356c05d81d103fe217c0ce807b022925264688948a65b09d4313532b84ea4ca62fb8626a577010c95d485390ba214a993c115264b06744958624a6474c64312532184de189a98fc859119d472e27584bd23954c7694a8088a637188498cc92d128d4c5e36e831ea62b1a0c95c53138d021aaa988c82511b14c3e28390eea61b147c07053099082044a96fc8cf125a4c2a965c0d70431223e447886ca57b013495dc66924214a9e33782a0a53320a4492520f84ce02f49078620a52b017402f825290d7209c435528f8cc61a9a939d20f261149b608886f9108a2522930c6e30a6d497600a8084a4b7198c966525781de044a925c0432425490614192caa47f0a1c95d4137808e04da195c48d0655489e305923ea3ef0a0c95e490986fe24220fec25d03f933c6253928e975b1204936496d8c2a4b7a4b5c7a924c125a61418cf092cf121c9534965a59e2eb24b1c2832529258601d929885eb1acc17a49598c1a49ca4a9c0392481253632f924a928b09e492b411d807e04724a1c03b24b524be409925c92470a14913429584f20a5224bc481092d0c76243831c85e709f417944f3893e13ca48cc265240d0f3624283cc857f09ec15f42bd84f60af215dc27b05750c7e243831e8637121c18d43c9890a0f2214dc27905350a5e13c8296853b09e414e434984fe0d22469c48123ed124e240849289231204248448f8902123a2a2c4a10a89131624e84c48a8312842a045438942150a2dcc60d0b7114a6308852890cf234c43348d191a62342459c8d31165227e469889e910f234c443484591a6211211ac92f04692186497886091eb24bc47a48ff925e23fa472c92f1231210e4978842918b24bc4724859925e2162004c8c5001121e646288789077231441d48279246209a490c923124120e649188389217248c485493d928a250a47ec94511f9238e4a288e2912b251444a4883928a220a454c959115124464ac891091c32564470491792ca245a478c96511e122f64b288bc91272594449493592d224d2414c9691051243e4b4890e91ef25a447b48bb92d222ea455c969115524e649e894c923f24f448f48c3927a230a45cc93d117124764a9891c91d3254c474483792a620da45bc963116d24ce4b08932903b258440e490392c2240a3f1c96d0fc524de4b587e2926b259c3f14633926a18ca499c9330c6521b649c863290d724dc319423590d608d2434c8690469219e436823490c7219c11a482990c608d2004c8290011209e41380089047208c004481f903e002240ec81d001110f6241843c8873120c21c443b890610ea2ddc60d0b7515f6307857c8b03183c2c045858c1e16122bfc60f0afd160e30785828a4f1844293452b8c2214aa277c49f09dd13c624f84f08a8f12842a346218c16188230ec60b0c39187e305861ea5ef0a1497b52f18c2a4bc2985c26925cd4b5e24492d6a45f185491752b985064ae2958c48925614a9606b92a4a5071a34941429f85020a7a984c2670c454a764089264a5131acc94e4105820a4a22940c4a725014a163929284a4e3129c93852478936491a931c48324c548b6140922ca4eb129c93a525f8946497a91bc4a3246d48262f99208a60f013490b432d891a0cb2150c281054114e630c853885fb0a1417e4301850a0c0217fc28505fd12e625184b88b8f18542e34501894e140227dc4a709f513e625384f8a4030a1c900518b850e462a299c6190a6514c630c85308a6f186429b43e389160f8a1f3c48b07cd0fa624583e888b3122422c44538912114a228c48908a10b3614182cc85930a0c16442cf85060b3a181c28506050d5e143835686b70a1c1ad45538952154a163c283058d135625284d48b2b185c2ca43e189160f821f2c48b07c90d7e143835e86b30a1c1ac435d850e)) (q (ReplayFast.packedGroup 6 0x24e43985445853a510e3989441927221d2a1fc489091650f61ac83570c7250ee0079210a85f50bc21154398e221cc2a1bc70706654bf697e8582a86b2104a055433a8660fd41fd8b9ca8672dec1fb8c6aa863169c210542f8fda122c3fd879d285b0704210521980864862a15c48b091a4f0603082c6a70b09949c247238e464f02a14d085232a0e2486e542780720a52a12c0bb04b207faa11c81b2659508639d874b23f51dde3aa8776a83f1a5c37b53c381ee4f0aa0ec755030a160aa0dc0d704da087247ec0ef1226243c47e89250a561f5ca055255a4aa0a6aa0cc1e70f6a172aa0bc0f901f6009aa0ac1d903ae504e0418081004d4d469a88496a8231da41f4540f8ba613ac8ef540d9022502a9c0c2672701502e1338624a8131d640c683cca80f0614a02c7550b01500e09f8026869b4834013834d07c94d0612e81d10baa4d0431054018d2e32e29ffc75527f6257449689150c4a08942c053fd833e16529fdc7550ef14fe60eb8216827f050c09f8252a7ef087495081d906054fd6404930184c64c029f9c1db08ea085a9f8c48903b6094a9eac07927a94e9e30193a7264e009a42fc3010dce217a9f7c6ef021214da9bec45f05d64df29f6c39b27794fae1b08d5f22b54d1613482eb08be1e940ea9345087710ec9f3c8bd11914f9604f93e18d760c0293ed27d06394f3e23c93ce912b09a49a2489185d6117c1888891112a225c466831d0fae1252357c1db25611ab635686350d5d4f6e406826727c14f660b18173004d21a64348110a64b099c9928112a79700fc06d52998c16061494c8624a753015415f538780f206aa9b3c6c306054d7647e892aa64f075c0b38218a317061411a4eef867a498a6afc13906ad35762a985749ab712a425385c890a7214c0fd48fba75223ea6abc1e104a535562e68243243d352642a88629a83015433c886a9a3f011c06d426f84de4eca66dc063255531e60209295004d2d3694a8084954709d440b86269543232c24b485f8d8a487a17dc2fb169a09b442f8d491a3e035c08f8d55264235745508d5f102a31e414f918b279620447f893e517592a865a693211aba0bec68f80d71aaa046406980cd1a92336c136885f15462a846ab8eef08be350424481db2562086c09c8027264e174c6ad861524124f64129532790223cec5d68253032248344b24eef9aae0bec5a68d1f01ae35546a493211aba09b442f8eef25b6174c6ad81dd2412156c10d4d5785f62d3468f80d71aaa35249908d5d102209a408c80af0ba217cc3108d5b124e24ac478893d0a261be427484eb0dae487c6ab4d1f9a92336c17d8b4d04da217c9938d5f065e347c8c592a1043a35040ec845f05d60bf48a153279a922d349908d5d04d2336c17d826d10be1bc48c592a11a82117c9b39344a31718145a64c0d860e40425a6cc0d05f62d346aa8cdb2316048499392491ab94c9e12e93db1a91462e66d8b4d1aaa303405f885f231640e2964c2752493205c9944b4d981a336c5a6918b88da35225d2c67105412d3660682fb2746357412e8d49259217546ad88110da24d746af4585a4260a84006924885f72d3466d93e7264235741338d4927a2355417d81dd03b6356c6a085d308be4b2217dd3d1270e12346a482fb231602bc9f393211aba336c5a6885f15462a842c28d5f102a1b9463c829f174a117c6a087ad08ae11543e8809f0e36037c979800f008e0d6c10d8769047e200a5d2c267268a43944678707108646ac17081148b0b4f449f393211aba352440882fb231602bc5a6826719b6217c2c2845f1a821eb422b809f01be011c10d826b264e2e929b1c911125116165a693e7264235741339387231602bc6a4881127a2355466d936310be3bbc9a292c9275e232c46685d3046203bc488893d1ab6355c37c92090dde14dc3ef853b0a9212ec2c25387a7ce4c846ae8d491022462c0578b4d04ce4e1c19b53cb8ba6356c30a93ca85f70bec6a4518ba7ce336c42f8aa31542352417d821f27d6388481c8e1d08be35040ed87ad08aa0ce440a87d10e36462c38092f30ed2200a9f5cb4d19b602f46aa93d18da20ce217dd3e7264235744088b4d04ce336c42f85d10c0e17cc96486211aaa117c49580bd1a8206749e881db0f5a115c0888d1f05f60be407784ff0a6a355a9f4cff31f220b547cf53e799b62d3442f8c0d01724f9c6af8d4908da40e436880e0a7cf336c5a68c0d0172096442f86f11a920cdc236880f20724e1407080ef1aae146429a53e585ba440a9f1c917124d17e6137881b0bf117f613785fd27654e0e24a81ff10c2233a9c0c0ef02214d769c0938326b94f8636c80ef24d94f7e48789250c494f764968620a7b7176423692c8a4ff034c93f53d9a41a08829ebc1d703b2009a9eac18303550f6e12983db065921a60ce8868a7a7245c47c53d184ce217c0768111107a067444b892b0c421f5c18e82e905d635049e7c1db25454f360eb816704354f2e0ee920925ca158c10d53c98b4a02329b1c0e702124d8c936538799b6217c68f938708be35040ed92a3013e1b1c18053c78ec6200a9e2c4eb27871b7429453c18e3e200a9dfc6dd06394ef602692109043208443853bb903a21bc14e53b981da04429dbc7f706594ed602681caa767206c31353b18d760bfa9d7c265017a4e12471c8e312554eb60b5815f004d) (ReplayFast.packedGroup 6 0xadca4854c782661c4c2a34d1b83ee1f2c71342b9859e09ec244848d068a118468d82b9056e21b440e86b101220c12a62c30728be3812a61c2cf091a0a6c7a7c2d51e9e0cc2a60c8d112bd52ee68c82ab18d118be3178348a943098424b549f9016125a602c489091634c469984611809526e2d78546a8d704b401d815925260d1aa2ec26510d118be946894b0e650e4e317834685770aec1c98e6ca87f1c1c36a43939e620e4c9638e2c9e631224245871b073a0d621c9c873258e0e4c7058df7871e50fa439c48909160e6c6af439387260e544394393847a0914707821707d61ca424487ed0ff651ac714879d0eea308215dc33b059e0aec330865f1c26515c789836107260e641cf94551d9a3b9c7218e9b05a200e46fb8307284e21dc426815b03ee159c78742bb85765222782c00f003a037a6f8c01501bd37ae007801d01b90aee15d8e4b059e3cc4168810b1e0a00f46f5837d053621dc43a883312723c84a2e949b059e00f408582d106fa0a6c43b88331e42236c4268df1096137de09394ba9be3140c1be803d023e51cc244848b1be237dc097871b02b60d7c0f5949d801e0074071549ba8e6047c70e8df0a8bb0b3c01e82d106fa0a6c43b887512722134a39848b1c52388c097815903465174716870f259e1cc2a2ec1a309161e3c4b24f319e0a0aec6f5949b007a51cc7258ed528ba5274798545da8ba3d0aa4ec3892907520c14d549b9e9e51ac714545d8912122c38d839306b13d3e16782d3091a047c19987071be93c1615d947306760b3c7098f0b1c8600e4782948928ba520c14d82d31e9d520e387947aa8bb042c19d8f0500720b3ca2b8f1307263b34168829b10ee20cc7908f4f823e3782790c055034e01fa782c3611bbb0e24a2b42bb9bd651cc16784890916488ca548d5f0e1a191c1b08391072e37747888e131e163c4c7668ee71e0a12841688e9b060e0a5c437887710ea20cc49c8f211bc200bc15d8f2d891a1c1c19b42bb859e015443d810b00fe0aeca2e82cf04f612242458cdf19ce3ab615c82f112650aee167848d05760fdc6624ddd891612246af839106c20b3c246803d1d5a254443c829b05a23774a318e0a9d5b122c2448d5f06c252a438692231d5a1ccc7164ead891612246af8361295218e4386864124463ab43b787330d563d3a782c489091a527a756d4730916488c01e84891abe0d84a5486470e1a0b3c3fa82451d5a0b4414d887711b612c439885030ad2172c7a692710a0a3cb2756c48b0912357c1c8836129521c3419d87311d59377616782d105a637726f5c2cf0912122c16a8f05007a37ac91194a91abe1c341b08391128a21d449c8f431daa3d263ba87309bd7392c782803d059e0b54a39949b128a21d449c8deb1e62387638787329bd738746f594551d4537ae01e82cf05aa251443b88db109a520c7a4812702b612c426f81eb0a0637aaa41c87711b6213416786790912122c097815b0962137c0f5850329060d7c6f5c00f003a037408f8deaa9071c3438d9482a93751cc244848b06c20e241c183590e363bdca4bc7cf0ae9520e24d82cf04f621bc43b89031266236c2a386b3096216b4796850329053cf628c94829e431234a314e85915e20fa6f2c5af09e10b3e6f282cf0a3a3a14a15927b29113bee70983091d350b3e79e8e85059e525c0388f211df5525e79e8e85059e5284a4e8e849e7b525c79e4e199c0a526c70c52a9891a0cca790d4971e423a12771c12f02b13ab62458ee324463ab26f2ce8525523792a5fc21101c552f63c786a4a97704bc7a4c489091651cc1af871b1e9152e62d5870f0ede1cc277fc093012a3a6ca4d8efea96f0dfc14d54b58aaa1732447c6b3111e4a22a59c3ff0822337aa58c00b054552bea57865b0cb23992a57cf110cc239d2a44c48d06613bee77d84dd1bc1379674294891bc952b637886d4a95718d431f86d4a953122424594a782720d7a918d231035149d635c9274a94b1fb43fd94a38e921e72a19d43318cd50be3ba82fa9bcb50bc6f28f2189b60b3c26f8f209bcb0b3ca5294a31bc95296a158df4a9471364a17c2cf1df6528c7884821891650ba34fc8210d3d515e244848b1e26515c75a54a389ba5272a50c4d909be3792a4fc09f0609031604980c4a93b50ac6f04de5a8563792a4dc489091a1b140558304a93300bc1b98944a9133a14a44848d091618d41645497a5523a12a4ac00b09715226a448e84a9271dbc2128eaca9232074437829aa913122c24694890971523e097870f0a89523632f837305352eb640885d31759522e30880f7046948e609683712471522600582c6a90f209c43b42cf89161234346806d059d4aa6245848d2551521601c837d034e48e2a41c6b924e1520604a887710720322a3fc58728fb018c26a547b90ea51e649c8732a8ef1e44a3ac7070d594a6e94d829ca8e712242459471828a1c941af546f808a12e2a36c667246d51ae2469436a8d320dc06254678a3a12e2a32c6710545518e08f8330a8ab12242469454a8c30034151545f891212349d8545d88221cc297ac15925ea1cc2a2dc21108f9515e38d835890e70a7c244823d048a1f3ca2b4837906e21caa2cc7930849515e10c847ca8ab027c17e523982b248e44a25453807251460ac92390535513e2b5879ca89b161ca25c68109a95126a21829aa88f))) (q (q (ReplayFast.packedGroup 6 0xa9e33882a69f0b185c30a8eb09eef185c30a8619099e134431f80150a013dc62ea8bc09edf142c2584f6d8e9e1f427b5c88b02b13da636c921c9ecf1e747a7c6170b553d3611f82471e5b11ec0bd821a9def1e742d54ef581ee4efa778ceb10ae93b7e0e481249db720449328ec581ee1b7493e4e2b901e124209dc13b0aa523a64748e2a9d7f185c30a8127025e04b47128e090e4a154a758c4a925093aa603092aa9c73010c9574e2d87120a6a701ce1725de380a713c66f2779374633783ad2779243630a861912131ae427c48e98c2e186426f84d91b9e385c446c06309a121b63aa81851016104424b88cb10aa24444ab81ab0b0613743be48278f6a079c22b463380da4daa261c477256112fe40a925085ef04b4388837502b24a4c1a442b5846e4da205ac35d06be0f9c20c841b0b55013e02280511f2238b438782790cbe0ad41c4804f061218ca027c4c300520bdc71682b5071202d4387804b008a013c006888d104e213492184bf060610fc2b28f58904f197c43644c380520bdc716865f056a0e2405a870f008a00344138309098622361c4865f0e1e07d40ad888b909a21b64a787328c5f10b418144c3898612fc181842d0c5d209e32f838904f21c3c31944f180b60af2261c5651f7912de35486ab0dc61e1a17bc12f056b013c0228f78816b38b425b804500a2013c014800f0d621ae405a8133025e3db47b38f77056a21bc90d8de50aca3df215ac65f1ba63744323863f09e20d841c2837f06ba0d6c7b88f6f087e110c1e78f6b1ed20c2414c82d51efe1aac35487030f0d02d671686b90c8e1ac4387804500a2013c014800f0016128405a8f671eee09e432f8095098621bc27883611c720e141bf835d06b63dc47b7842d087e0f3c7b58f6906120bdc14c888f111a0ad441344c38c7e1ac42508903126620742a285770986389a278c29d06121aec7b540b5808a01447c88e2d0cbe02d41ba827f0e1e13c4319d47b12a513c671680b506ea0c2435c804500521aec7d784f1097f15947da40b5808a01440148eb111d2197c6e684bf10f202d44a983090d763ea225fc8e90cbe01440228eb10d621c3c250890d10da151425f800b0c7e15dc26a83890d7201140148fdf09e23aa205ac02911d2197c1c48051008a3ac4358870f0942213c43c924302b2254c14d81f5061202d4004888b28f218ca445c63f008a002c15a89091d7e1aec7d3888b1f313b0e19092769d7f1f3c7e449098e1e0114014800b121215142bb84c309aa3aa62b28fe491d3014402286b90d621c3c7c78ebf120e23a47548de5812a14246f24ebf808a01442a385af1d513ac613c827d0d763e0a754c5651f2938fe45e84389c7338e41b983751ecd38e67b683891f0913c604a812f03ea14242d7815b108e486c48184f11c6b18c42a34e2d808a3fd270cc6bb1c3137361868dcc9c53490c2a38903108d389e26a8f749217242c4534e23870a0c3414e4e19887e0c0a703c38703e6490a6fdc7ab0b8d37d635d86d49b9b0e0c0f9923b0539346e35c84fc9a330c0431f9276980b1b1427f48a5838e06dc129488b879e0b3240fc87d103d1e464868629909e05622b8c76b27f90f1e01e829c85e700d40178f5a83df0b3c24582d505a6108421181bd0f2237d20f6ce0703da0dac0f742b9a62212c20f6c1ed03df1f3470741ed8cc200f4a62829d10de21dc94688db0ac615c42588e231c4e1c4c0998505069210bc70c40f19cda0aec179803d0cc2222c07881ed1c0e37ec70794c506e204b414e8877109a346c0ad41ed83de07b41b583711c7d07b60f78661007a07b471f94c3025a21bc43b8903109a236c0ad84b10ab2159c77888a51de907b60f78661007a0b3c24594c310de21dc481884d11b612c43a781ed07860ae4096815b02b2068ca2c8e2885730b3c244848d28aa38d421794ba83df198401e8e391d620e0ca618877109a3b6c0fb85671d8507b611e824503dd03c6330803d047a09141de86291c5a03c47588ec5298621dc43a884d127207b40f7cc050c0a086a0f6c1ed1c3a3afa0f6ceb11c7207b40fb85551d8507b671c823d048a05740f68c090aaa086a0f6c1a309160fdca49873481e3198401e849b059e122423f848d1dbe395477b8dcd025a530c437887710f221340ad81eb03ee07bc0f68c051e9a0f1c15c8d371a32524407885f710ce34fc49892e6857307ac602842f05723aa276fc7110cc200f4a3d94c29c5b18a4330803d1c0e383ca628e2d053a1c44a3d4edb82b604bc2ac8ebe9c5315642b38edb1dbe22962eb94c6911739b415d888b1c0e37ec45287cd1c5922963888371059e1234a6682d5286e38a2445ce6d05761f343148e4b1d7a1f347a18711059e12347a794cc8c53532471c83891d890bce73682bb1d6a384c72182f306e20b3c3e68f130e22533416a82d31e22378408f8f2c85e73ad41678e4328c60f0c766812d06e200e477394cf298618a431594551d360c1c217942706920aac452888b05e5533e75a8e43025a0dc401c8877109a05640d1848b084210a43a483bca8c70b3c24694cf05a6518c6f054cf80720dc409694cf1e2615642b38f0b1e1e1c4c1a388a7109a056c0fb87cd1dcd533e32f871105360d1c946886ea99b00e432f947b0535532e41488c6a707096c9c154c986e60dc472a54918cc200f424d827b0556) (ReplayFast.packedGroup 6 0xd1c2a294090eb24bf2328c6190c2e4bbc04294c7079e194426f8efd0ad64fb494287329d3f04bc09694dd1d161c94a644e7d9d02129404294c705c200bc32d829b10ea24e43098617290a514473d81a30b561dbc3c993ed250a1cc2491c38907064fb43e681bd8c2e186473e4085a5ce06f404287cd1dd1021697393690c6a0214701892329b639a2491d3690c821a4432d94e0810b4b9c7408061037a4da4320863f0c6a00fc933811f1cd2021432d81a31d025194491803929ba0e0c74f83072535538605a94dd1b9b00e46e654dd8c2e1854093812f0aa63a2aa67c2111a3d06f69b4864327da4a1497381bca50b185c30a870f0e223a2c94294c8837b537473482791d024fb432b93690c8218fc33a8691037a533c05a8e4f1c0604ec9a18e8b1e2e128449994df8d66248c74f54cfa9ba39a49f6865700720e24a678e7b0eea0b7ca2454cf9d0201849f694dd1cd206f49468389299e0b1c32b93690c7e19d41908e9f29be535c77e54df807209e430a8619093624cc3598f17268613e47018503061212c49d08952837b195c437894b037a00e41c4829b0d3a1cc20dec94b10de3a0432b93690c82393c0de9201053600f477e94d71e9239ea900c37306fe532473d83cf240106f634880b51c06393c74082df037a39eaa6ed3690c6a536e02182a2a6d34da478d462fa51a09fc49983490d6218baa64c6170c325322a6cc56d1c9d535e0e480452921535677483a10549534e0fb888aa9a30b8414d54cf87820f3c75c812d068d533601c81589cfb3ba49778e7ca9933ae49778e789d17185c30c8e8b25de3c72a62c6130c2e1d0c2d54677807e022a33ac6770cea531478d54c78c2e18646f392ef1bad50b6727836106fe39eca628e81079e50b2a62c6170c32133a73dc6170c323b449778e7aa9330b84a4c4e038c2e1864701435586aa1082a61c3cf07221082a5dc09f0601519e35d892291d323a470a54658ade393a94bc11f037e4a5a0dec1bd023e4a5a9fac1c901094dae336804b28cd4d0e30a861901421402939c26724e54c9620192df83524c7c24952518092519290bc0b510464b1c6fe40c9861607e40644e83a55e38c272cc3e71abd38de3878730816b02d448685151e8237a63958f089b8304e40bf4dbb82660d220dcc67900aa0b6c15e40b5816a15a40dc4bc18d760c0a447c3c31cfd208e02692ae8e57137c26c8f1b25ce37ba318ce5925de39a2316c26910224b7c24b41b9816a3d040dc856509b239122afc1c90b5506e605a8e4703723914336851b0a8f185c30c949509a106e60dc8f40816b02d472741b99c8e4b9c26f8dd2816b15b479d855f1e82156c05a849b0cb200dc285854703723ca4797870f09622354316893304f209fc7358e371d7518b630b86190cf219dc74192ef1e2d06e67a086590c5a142c01b8de5037212c2316c55b1e69151e79d855f016a3d042ad854709be37cc97384d91e39151e79d855f016a3d042a3862d09be37a2316c55f0a8e3cec05a8f4125ce136478b45479e76157c05a850b006e3d0432c84b111aa240c43d86310c5a02bc3f586130c2e08fc12387f90d6616bca3d8547000a049c3958eab1d8e38dc73b84df1bf201040df85ab0f3a0e44a49817f1d1e087416a82bf087e0f041ab472b8c62157c79d80b50a1600dc7a086590962235448185af0a8e15040c488d91272223c39587751046070426f8dde911f02bc309861500e206fc39587750a4236bc9fa8bc0906b03bc99248238c26185c9b540b59e82184c30b8f011e2a02d43b787751d9e07042d541639cfe4bbc77e40b59e2a156c78685af0e1e3d0432b8509012a1fac3fc81630f3a36ec77e84dd0cee378ca498e7f04f6016c05a8eb7104600d490b8e66816b524c73f827b0082070404a80af047e091c09c839102fe07ac10e80b50c72223c1ab8835268600d4733488f893e10b421f93bd111d20d61e0808d2686042c73380c305aa20d443d82be816b04e41c88e7f04f6127c12686130c2e1fe405a842d087e484c447ce9d1cce0c244474dbb8382156c78685af012a02bc12686130c2e08fc12387f90c2a186497784cf09a239fc31a86410016014c00b806304f6378c01582db10463adc1c880b502fe0874945843f18a6399c1848e9c9047127ca3d81331045058e30986170c2a18646dd8dc10b5612f40ba816303823bf417d8ecf24a20da475b52178082485aa49c041037a5246030808aa7db185c30c8e8f25de3c8a09dc6170c2a04ea729c13906b938de33793ec97ef2034991455f9e8215bc7298e490a12025471b8bf70abe391432c80371ede237441d949101912fde72980af047e091c10c8e510b5e18545fb949183f21f3472054618cb600d414e4e378ade19ac3e68e4106160c3471b8e3105421aec33587f3048e0e7422a9461060551ee2d794c6a8f310bc94454638e3604e41cf835c878f19841e354598d72140249bc957126d222e387888b2485208e4128822a77f4b443be405980b220727a7c6131e9d3ea67d488d8a6d71dbc2d5536980c61e5a973c6170c32223293ecd51181617546a752658a0e12c2928c24d0c2e1fe430c92ef099e0f9c320835a9f9312c49d083c69f7b191c2a946298c5223727dac0ab0d8a14027d7c71b06b903d63eb862081e703cc07a881c9f5324e43954fa7847e091c713829f0431)) (q (ReplayFast.packedGroup 6 0x139aac5c5490ae156262f99370a46348c43bc558790121892ac2c34b11cd560e8ab84df229156060cf83e8aac3176493cc0bb20a544460c68580a1ab202465e507fa0fe558486a9110a16342c4883906906ea43420ffd27903fd55fe82a877520ad55f67af905509be410a86ac3750712435247dc8fb0a55531ea639104aaf7493c0d555798c0a1f42abbc1470ae9526ea4d91c2a98f531c8775575830a559aab9c34b098555c61a584c304820fa2ab7c18307954cc612e8467266155b634b8269266d55ae234951aaad3053c4295567897a1d542c15565901a1892ab1c80d0c39558683f906e90a7095c42981a8aabf1a5c99b555d8bce1732aadc2310a5543b626f84dd21d949567c890ef09be441203fd25500fd556601e84b0aaaf04d40d046f39b461bcc6b355558eae0ffc3be5337901a4cda6a4cd4903514c064089300aaa7050412955518a9216aaa7fc46b29fd553e2ad8594898b19ec262554d833e0f9aaa5c03d0535552640482670c4a210408644f18cf613c2aa3d17d1f8e136c8c15545a292453426d8fb0aa8722ac1e65541806a55040624001806a0004aa0c837053154fe3cd86acaa7b10fc1dd553b915e0f2aa9cc5ab0aaa1652642cc9b07f23212a9bc80b273151ae1e1871128d52eee2098bbaa73309849cc551f813a547aa9ac05f0b2954ce40480caaa6301b493b552f874a1e4c215551d80d25472919c75724664f52a8bcfe909253ffe7c8951721dd3fa6a60877c9fbb3fa47ff84d91fb954b6035858f09a953f665c94fd193554ae42a88af12ae0f2c0d483750ef154a600680150115549e030805f07d15496404952384c61892a86d50d19ca0fb467f55218806312aa8fc20501b553ee02394faaa3b0f54166551b84d253f2a8cc09d040a038a92ec00d24b9545e26d90f491c7238c31246f3900e1bcaa8ac0f31295544e4aa895f115623441e68225092554462228302aa1f0984a7e550d87e6101466f5303a6061892a85c7592a1312f42c1550782720d6aa82c21501c1540e09a817eaa034ccc4ad54ffa61649ac46954fd90224d2446954fb842205fc00e80daa9f304fc2a953bf82ea0efa065d3bf0c49031e3ab877c8003032c00080c6a5a34b4431246f38eae1bcc3be8957128153de04f80dea9eb09b410b54db80c6134a1a4c711025a0d22a15c12d24754a6613192989e93195c7a441ed857607b2064c09301913c8616b8f20a47300e491c53d584be4f528fbd42b23ed33c62468cf0a93319f4a6d51d5a3aa5262a42c1412909270e12e89c2a5fb175497e54d18cb65342932c11f2795248e01c8922897f00dc93243ab891212fa0f7c3ab03dd381e0198e069edf00dc7b7548b890e522a9e2c0f727894e6e0ea939a90430e9c41053ed8ed64fb2a79c46d26a90bce01e82f285eb09f417a495384f2254a469c81111a553c60219214a9df051c90b526181fe4982904c615241153b60ed84589f9319847e454eb8cca1e3c96a54e98cfa19fc4014ec38d063b0aa73c66728dd0f2e3ab83ca84df17a413754e583ba172aa71c6430c761a92a70c06b09a1537e12082390431537635e8500a9b71ad43318652a9ab1a1426954d380ce094aa64c26d01f6094a7eccfd92992475426e91c0a99352647ed4fd9a99252647ec54c9a3aa46daa63c4d921e9526e8eb84d923dd45ce33c82bca16342c41b8838922e142c6855837320f941fe8589173071241fa858c37306e242c28eac4df09b64752a4ccff309b23f82899c4df09b644ca770c2cf05aa0b44770482187664a2c334882083db07b47095485848e0914a28c72306b950b613081a8a7fb0a0c252868d01c94fb62ac93fc9387175431049c19382270c32953df8a0a16bca3d85e1123a241a9c4c6d901de233c466884311fe24f49c481128dcf1b9c3294fc9807a3f229b4c09f0605355e138896d282618546ab534384da035c94352fd83a207fe12e81fea53720249fd528580720e24445523b8e220d1a900c80904c64f7ca034dab87120dd472e4c3d8c2e18542ec85d51b5530ee30986170c2a30c461d85d318793c7e097949a9dd304bc0968ec08e33185c30a87190aa53a7e01c923b05353a2e745856b1e113a36108808e9d1713640424e7b8ce20ebc1504e35864210fc9bb863f05fd380e48789549bcb19c41d482a092470df414d46b18ce20ea4908465192661ac49a141bd90124d020d2c5af1c6a37920b1c67129b50216042865727da19642b58162810b0214a638691034a18c490b802d0c2e1864328867300a2248c9f685650aae3a2c70181a71cf63a7c9778e8d1cfa06f41d092109d3f3c7ca6a8e7d870e534a701c651034a18c415286510aae3a2c251892327da4a1434881a50c62485c74f8085298e00b41b08159108e21349468903129e151439887751cf60e3ca648347031a3ba2491c56b0ca3058c04284df298d18c630b86190c6106960d28e4f0ca2156c74546518d22069405a8e031c9e0214a63802f0cb609e433a84a10ca24fb438789231d0239f4499886f29a2526490094c90c8250b273ec6b12686537c78b4923834a1a4405a8e03010a531c26f81630cda14742a34651834a51920b1c6170c32058a0d2ce9f010a531c01782e10cb6185c30c8923053621bc43a928d120624e4a4294511cfa39ec0d292ef0ca253247748e8b09be155c77e4ee98e26) (q (ReplayFast.packedGroup 6 0x5692435c05b10d5590e7aa83091f313d567aa82d51ec5590680a82db200d448e88682db218143fe90592d89f0f3e1c21450bb970232a42088c90a16f43fc16d90ba9f4b103c1fe8cde9f370efc7c3c3cf07791cfe39f96409f0342dc7cd8f971f020b647c34f9b9f360b7c1688fa49f373e6c7e550b7a16e0b8c16b82dd218542de89190b705b64382891c2e105a6448ab20d1fb066558fe3439276ac7b1a1c19492769f370b547cd55dd885257726bacbfb1ae93e667db82d51f3158eeb1d8fd51f120b547ce563bac7643a416d90b8ac770b4c170912883ff09740ff56398cfa58de33186a8ac6b1554b19c4290ae216aa642cc85197958c664c8be308c23232b16cf9f2c5958be62a92db18953e7eb178f9f1f2158be16b82dd217958b689090dd05a63f1ab11d19322420b6c7e3560988520e34ac053e9ac124fa27cfc2d11f3d570e8be8fc709be464a2a8d5c30a3a1c0436983330dda1aa47ec87012b860ccc37786ed0aa2133aae1d3330e021ad436a95cd0cda198cae186ef29aa3f62ae1c70106651546376952d0dde035406b86d302421294a6a8019002e47ec2a884772b8558761948332a197432c16d82e12165432e86582d3222d5826b0482db05c242f2b04d10505a644d2ac1d5831f6157c67e891ab09be4672acbc2872c1130a6acb8c289aeb3684615825d1ae95776aa983ba9b2358746c855db84ba57c2ae2c8971de9565e6bd846719f5058613881252c4205826bacd751b4955060ba92c4a64711dc22b4d9f901a098c9914d91abba576a6bad5e11b2133a6230846d19d133be2338d74983f1d54a8b4bfb99de2fec22f8c1e9b0b004400f80e295771a5c37d4aab95562aea6b4cc2b1b2e35a46cf8da11b361754acb93908e7b1cf42d595c52b4d35c632d9540962727e42ea8b128e7f1fc43fb873e987f203c24b46f38de63682573c80b1ae2545c3be895d125a189461f84611b092aae5738411155555e63ab83c8a807203c37c53498fa215a41df533388f61fc43f49578a6634d2494e504d89b641322a8c6b50ffe1fc43fe9417024a094c28c851f019e07a42e385870aa2500c34386529b23364467e8c2b26664cc46be53339b2217646154c159016305461f895b0d2e4cca60ed623183a117c5fc562b8a3e049237ac80f0de958a63f487f72945589e40786f52c4b25249a94cef88da1184677562388da1184676554186125502a9dd2d72a764ac2b10c23904920492b0fcd8305d634b2acdc7550af930564058c152b3630fab0ed5dd04c2096c5ba5553aaa60d7a55dcabb1399586e2839188a5a32024968929a815b090412480ad24155866275904ea533074494c561780b60afab0ac17b043d38fe05d85d7207522b671f88acac2717dc3e853718e7a0ef22f4c5e926e1584601f80dcac1f0e0c855560d8fe21fa42fb8f6cab731014adc560b84d21892b04d553004d581e4048755019558167ff837f2c07470c8eb84db1fe958060b692b491f7309447d8c26abff05b41df55fd8eae0fe4a8b44c580b61312afdc2672a6557e611b8626abef096c2359516abeb004400f80dcabe70d3c3934dbb8e2236eaaf8c1cf03fd2b9e55583f913652aee57383f71575554e3ff87fd027a554aaf7c80f0925238e47184e4abdb0cf46b655eb9016124aaf4c5d51b19579e8b8836b220d52d6872916506e646b22e7d4b50b9d579638d835aabc703fc29955e19012202c6d055179016545aaefc0fb00dd35c63aa87571ae15776134825d04c62dba8fec685099d2a3654691fd05f610444d74a8d951a2b9c20589b8abb72ee412b8c28a5bf061496f55d99b421a5c37954038ffe1ff43fb806f0b2a12a4a014dc59b8e546c6d246bd8d7a13f26b9cdbf1b8a23ec6b955d7813a026c12955d580ce134aaadc755097a556c2c146bf8d7e0c02ae9c0a704a556de90595b7004d574610080e2ab9f0d2c261824107c9553eaa785aaab9b002c00a80e28bff17fca1155cb83020fa2ae4c5d503a2489a998d3310c41571e02f81a0ab8b0e54ace55c38e7a1fc43f4851f0fa154ae0c187572a552aae4dc83ff1555570637486ed0fee12a4acc91fb05060fa2adfd3cf189156f622e8c48a6bb12f49ae8624a72b19f4354535da6ba4e52addc01909a505860e5816102e2505aadcc25b08d6124aadbc161039553fe20294feab6b100c17d55798e9e55e252dc4a9094a15c452d4bed97da2fa42308ccca4831ffc3f887fd0fee1b7c9208285050e56ba5f6c46b08ba2fb2ad9c3e507c6066c93b553b83c60c02431d53b10c556bead783e8ab63134c2b855af84821162ad6c04702fd11d60ed847506961152ad5c603043d56a6141828707c5569e3f887e90fa21804ad2c6b50da91b9e37586e6ab47004c01080e2ab43100c96f559f831a542296fc26125bd56763f887f70a961cfe39f8726ab371a5c87952df829e11ac96f5599850e12a43928652a1f326a44d5865294d729a4535865294c729845318652a1e70fe4063477fa1f2136c879477b8efe1f543bd5597921e249430f52fd84ba4bf20ffc1ff0c3d4d0605f9340a5fb187c49380bf10ba4bf29e9c0a306014e6e9cd93d327894cc649380bf10ba4cc2acac0f711f7063447d5399830a4e62ac9c8bd10c95646208950e91f712f43ac88faab17562c2d55131a26644c2ac7d193230613648be558d8d3a) (ReplayFast.packedGroup 6 0x23fc44e4ec59d8a2252aa6ce8b1e814dfe407937f092105763308157825e514a001c15d0006055aa9fc7072a7d54d634086a88f0f198c31f86b70f0e1a9aa43d487052954c684a84d921392eae20683f517555346138816d282a085a942c65f25093c860168f20a6471eb49915349900e5782999c7ab2ab94cae1ff956e9adf00bca684d638f565622614c76b2a9923ee34695308d5f11e435744b78c3212da1edc48d07b51d3603195348de71d3c1df43c78dde1b8c19942cb98520f1c1658d92878f0fd42078d6e85970ff46b14161878e4ca4b1481611c721ad43ff87fd0fd21fdc379811f0236048c380932b059658740da8083037e02049bd82532bba553c3a686d50a4215ac999934908b6554cb0688faaaa723ec343c2df06570b6485e42cb8fe21ff43f487f72a5256744b285ab2b9e55340cf93330d0e0b2c9bb832b0b2a15240f453298dfe58e2379c1611c721ad41e387ff0fe21ff43f486d70fee58a4b18932904e206d404181bf0102577408d8701066658f499682530dde4dec3a6954f0daa14842b583bf2666166c2ab845b08ee171cb2686d70de5553e25380a92b2e1d3c1dd474d8c721d341df83bb08ee554a994c3c72c5205843fb93290cda0114a37808b2746155c031805f0b2a16aa994c161078e58a471c87e90236048c380961d06661bb437794db2652553aaeec7cf2b831f2c1df554f8fee1d3c2d593492a9a11dc3e795c12556017caa755c1877615d439295dca17742ecb2595c11b25592e2078413176144868c9912105aa4372b1fc8090c4158d6819913f06124372b19c6392b49583689a82d12209571e2859032a6931fc43f49348ab8310345e3559d801e005c04543c78e020f1aa7ec2e51102232aa6ecbdb191611846484ce999e633a45f854d5802200640454d9f80c653522c5c81119390f1e3a781611c721fc43f4858b0fa215941e383328e7f3e8c4a48cfa8187030c864830b20211956892873f21c90f1e2c5960d0fe21fa42c587d10c0205840e486ef0fe21fa42c587d10dda536cb1c96310d6a1b5432a961d064a4ccc2e883eb06c21b5cb1a876f29361cd44a8887929ba531c6cf964b01860f1a6cfcd9f1ad153766c886d729fa531c892873f85aa46aa2c5c16103920e342c584a30cda0114045855700321cfa2c5c58b06654c7e0d5931f091d42ce342852d29b5236e030963e8b1711dc0b081c92a520e8c1c6847b0f9e58c43fb86ed0dde536c46d93a30da65674b2a841b0a4253742c585750a9e571c859458bab82162c85955c18fe21fdc2ca82410b95567637686ef29b607243f887fd0fd247dca8e841b2c6616acace95c091b71f3c3f4932d11b540062ed88d7923a235a46dc6b50daa19540b086ed0dde536c07e83a308f61f3c23b845b2c7258c40e483eb06c21ffc3fe86d70fee3644a7e85752c3a592cb2a876f08361664800949b0e6a048c4a7813f11b6594468d90b3002a0682800d49b0e6a253c46d84b1248e00f401b9000acab58242d55651aca23dbcb29c505209d5946b2884bf23bd594682d84d9209542ce07e87ff0ffa048c09f8253015217040f450278612450a803d007061642ca061c30d060e406416a9026800f07d40ad80070185592e877912d05aa4702b18c11f02c15766050851901c547468f391d109ba3fbaab1c40f179d05863808160a2730e3c1f4512384ea4a1a415c80d1056558a7cacf9522460b841699138ab4f359c1fd8bb8a637446c7e082d321b13e8e406931b0df125264a48c3e9b3f18b45bf8d9f193537161a592d69aeb15943e84d73970232441fb8c7e990b312c62c83f9188d30a66548c9107f231fa60ecc4b16f2104462c4551983a30a212acbe508da315a0b0c55102c209d419980fd02490586999964b2c3a58e40b08f812c5215443fb8c8504a935a664c8be308da3152642d62106660f9c07e8965182b09c4092416182c219bcb29425582c258e4b2596292c3a15443f886d7056a0ccc19280fd08ae049412a96510e9e3084b1895a72abe1b4c6ba41618fd21f3c996816095cf25249a948fb8dae1fdc47d8fa31b224dec39e8c9919060fe465d473d84d21cf247dccbd19363214208937b17111bce379822711f635ccaec825b182923ee113951b04ba23ec60846f39ad21bcc6d08dc50d3a2b9a379c69b2c4e1bca6b4d51b17ee35a2b26d4fd2c9a326412d8be2ac9b546c39ec25d17b105862a8961d2c9658e4b14845b08f6058436986b50dae1fdcb10833307ce1bb407e812504aa09c44b2873d1f0253f239ec28125d61cf43294161ac72569431d863d0cde3e0436b87f72c4205841f38d9112ca53f2b25d64d0da6592cb29c74f2b4d5946af894fd190e58eab26d64b2c3a58e42a887f10dae569431a866d0cde0ccc37780fd064a0ad4092932304aa09d413695f11fb2133c2cc8c211aea557c9f49630ac970facb0e96390aa21b5c22d847b0742592c9d1833301fa5932b27cc4b2a363152b26c12504aa4fa4a7ecfa329f93d767ae84d91ec5476e26f84db23b521b6130886cac971544b1c95a50cda0ccc07e86ef0c6a0e34b0e87f72c4204941f4827108523f642cc84ce92932524a01564997f633f280cc30d060e4062978d2f11a353e8e7d18bf717c53e8e5fb93a519313e567d18f9505aa3ff2b23d01505a64082b21d6431ea60c2c7c156458cda))))) (q (q (q (ReplayFast.packedGroup 6 0xd841278e65091a00d4156829d286e52ba156c39f1d6a0ab40968e4318ba122c158839f1d6a21cc1278e65059e10bc77383a31d9a0b4462342ad90de093c73280351dfe122c1588a45091a3304167827b103a0ab462342b1873e3ad4439824f1cca0b3c246834307863b343968ee707460e9472180f11e2600e477f895310de0ac451d82ab13fd0ac6167827b091a207415b82b118851cb662f8872873f0d84439824f1cca0b3c13d848909161234a3882bb1e1600d42508c7b1c860e441cb94a9073e3b34773870d0c8e3c4c16882ff0cbe0a5474d886f10ea24e4661872d1d5a3312396c3f90e59330e1b0848b19be11845f5872d02da52cc5c74c7b89160d845248c47049e3994167848d18f529261278e65059e12345248c7b85aa0ccc3838f109493122c24494711e1612841278e65059e0aec01a8eff025e09ec246829510de207415b8c4290e7093c73282cf04f61224245848d10e631ec72180f100723bfc4b58cc314920aac15b8cdd06c20a54437881d025a04bc75a94711e1533761278c7b01e225ac7218e65091233341b88ddc98f721cc1678489091a303c66182ab1891303e1678489104225ac7738e130576084475a847d07860e8c7664873849e12242458cdd12d60aec07888731d6925ae1278e65015e517c77d48738916122466e88211dce093c73282cf10e60e8c76682d118f521ce245848919ba2084773824f1cca34c41b987cd1e2520861278e65060e3172127c8731d6a0b3c4108ecd0786093c244848b1bc231ec62382eb18b9208696388731d6a2084721896b07423b9c127823d048a384c10b81f3181e317e2178c5da8be3a6a607c2cf0912122c5eb82ab181d25ae246833124960a7c93d487390e637dc766424f9e62093c6fb8eb4849f5aec1678489049e08f4246896b267e317a4b5cc5d1e620b3c127823d091a0cf4198896b1e220b6c6308c5b18860e8422f8ee698bb0b3c127823d0916123462e933f85b60cc4788896ba4d225aa798c2cf0916123476688731d6a0f0c62e8de1859e0b5c16c8de129e23c42439c2cf0912122ca3882bb1e6221cc7858eff1e26390c250812f00660e0499f96bb9c72378299fc27b00aa069c99f56b9874603c2b5bce1326c603c299ac78f26695ad6467892d2819550e36e95948197202434e83fd0556031c0658955044a550ab59c04d24295ac671c812484fb09f4049881c90d709ec43556af8e0e1aa29b3c03f023e4d9ab56c4bf25f34be470e56ab8ada1482a41c16f011540ee32f94828e8f1f2c3e6903a8e731d1c39c8652ad5312343768802ad4f1a0426741e58bce48ba0f0c1e503c15a963d582430ab2172ab51c0af0a4107860f08026ad4309b4943523387fe48ca938d2710ca557e635c84fea727079c9c947b3902e179cafc93328f5f1ebc3d98652ad3f1b8c90f569d8cbe0e1470e569b8cba3dbab4cc0ff0a6d5a5e0319686ad2b0e8414f46b38e02200a279c6110c1a026435984f2ad270724b43569187023d22b47c0630115575629795d4a96f0b7ca5b5363808e4d8ab46c0a1008e037ab45c5190142037ab44c3891add13be308860d09dd5a1e021808a8a831c3c306860f0a815a16336946e8137026c050921ead071bc40858338ad030b7c49144ef812a13bab3fc1f50bb9150e306860f025e150a9b1c2112bb1218e3898346863f55949b18582825703dc18f4129825604a40968862acfb010c9b3c0610111452e2458761100530160558c049f2f01b47cb51478ebe1e72876c81b0dc6189c11d85369f57004400f80de9f1b451c8a584dd1f551dfe7c690ed0efd3e5e34684d29f1b3e5c7c584d91f19111e2239366acf718fc31b86aaa88b1c8c1ac47218cbe511238ec7210e3a200ab3cc76310061c842ca56778d060b3238bc7170e2a200ab3ac7ad08b14db6132936cace7059c0bc8100ace3099422f8494a62f03dc98b566f901e4cc23adc75d0eb6194ab36c4970462232c42a938680ef103403b566b8d764da2b34c81925e61d6c39b879ca6a309949a856678eaa1df2b32c41f0d59598e20e937aa6a34d44089407780ee4c029c3c25f270d5986406940aacbf104494e45b78dba121c30688cb119e231c488948b126a16dc2c0496ba9e204922c9c6d101fe25ac930859300c61b8c90f86c722c64aac9a1c26d29ea1f3c10c5271803e13fa4b5c11f0b2703fc371921f24c2186413681252686164c30c86e312d63cf440a936b0d9a597a2c9c7fb0d121ae48b1927104a6164c904496b902a25ac40187ab24e10c4e1458312acbf4824057926701e2158c10892e4acbb086405780f08b27164c03584d4875f0ebc15348d791ae178206cc17701b2087ab2dc4cf23fa596634488028d4b53a4352565782d6057c246810104a607649d6564b8d2e31daaa7c2830659540694f832ca76f4edc1f453c380ce13429c4c265092947ce34b86db2a021dda8f1c80f2712125255dd1e323ea16bc8f94941900e2aea18fc6dd2786553c18f46fb8db2201c34b86fb1282251c488964aacab4d4408856518326072ab26c633065954c6a9890a8ac9723fcaad56398d2e1df2addc6452b7558c636c8ae6a6e74dcc08a562982de086ab0ec6d926fd5786181832cab2f018c0444fe99fd2125a27cc6c109f156263a1879caadf202c998c2692661557635186a101c9554e77a93c32a9f) (ReplayFast.packedGroup 6 0x2bfc9cf8a80a7bb181430089eaa77757ac531c46d14c54e6e2408487272303d45375373865e02229b7c24710050ae601e86610a0a0ae4a3d533f8cc2552a450c65d0e2222840994ae18ec20f8a25fd21b11aa12fa04bc1db08a1016604b8058882b1214240841495bb09e401a809527752b661ad83c1057d2b560778ad515264e7c5374ad581da03dc4c2898d15252afe51284bd144129d63308298949f19ecb0b49e789b6411a47cc5d3273520de010864906024f3a3d9c605281d0cde3d98ae1066e009400d80210026263456c88f9106e29d452789e704ba2b52527ca4f0042128c30380d7053929d600d8013004a008419b898d11f220dc5278add0f662b8425185d10baa0a7406b89e6949f17bc477498d894a129caf148f991f22b7448bc5eb11dd23e63d98ad915c203d453a85d309d64f149cd88f911ee2afc48b8925131a279c9e782e92aa526364ac87d313851ece964833781ea0cdc00d8013004a00843d986d1106d1ece9b987b315c2263413380f514ea129c2548a4f017a4ee499f883d05d623dc55f93c527211ece2fb850311de2b74572936f15b21ecc57053c784ce04429b9cae515b14dbe2538ae5281e2b62660c5e528452b9625284a726e528de203840b146d03d607a8ae519822b7447785ef278d330666089e726de2b842ea825d273e2b6407a8ad5278e2b961978ae4a78f18ec32494ac95ab1b4456a8ae4a6df4b2407a4cc181ea0cbc31d86490946129c36a80d70c0e148265fccc1197d49ce1eb82cc9497129c25481d1039e297c9c98a4a9ffb590417096469ab72ad42b88b0a95ab1b647d14a19901218724dcc9b91636203458e49b9900e202458c48f386ba4eda477c4a7095237ea2fdc6d917ed03d607a8ae1273e2b642fd87b281eb03d456e85eb137103d64dc85d1131a099c9cf8ad90bf62b5407784eb01ea144c05e8a4e81eb23bc47988f7125603d429449b9a73e2b642fd898d15aa008400984a7281e2b746ad89e701ba5582480c17b0ae917ee36885fa8bfb17f401084a30026129c422c0db0a411ece56a898d0042004c25393210f66279c06e8add017658622fdca1915ca26342fd8add00f649ca2fdd3dd131a01ec572939f15b203bc9e38ae10bf64dbc48088450226097c2d289b88bf72b94012801b0c7600843218013095213ac41b85fb0d521a6c7fe85af1ff14f7600d801301114f1e1338113033a24acb305273894e12a46b187ab13ce171c2e885ef0bce2b5457080bb24e54e7e377939ea7234e4c56e48fd897a23f49c8539f894a129c0848538a71b090411c821aa707129425386e30a7149d693a8a00a4d72044a06926b2ce14dce37185309ab707746ad533fa7024e7c77a522582124892987c26b02da086a97ac34b056d4a2e32e96aca4eb28342348a18a49f54f41df516784d64fc286bc21f03d142068ca910706ee46b2831d063070a32fa831d08120e20dbc831508186da0e1c86b507b8f8a1eec4014f6f8a2e487a798c4052a353cae78883e69e270d2c2154f118d121daca3e40cb8eae032a787c1ad04313c2e2e98c7291c71a744714eff9026562277dc6890ebe51f2773c50b0a0e3caa766c6e31b3d3ad620183f118f93ab635a86b710053a6ea078a269ccb102c6354e438eb20614abd938c9c5306140d5924f0afd388e344875f09ad384e10895ac9bef146493a4de181fe03e427e4ddd81fe5a7a6e4c4eb017e144a6afd0391a63409c8724d2587fa34ca691c2672b0d2c866918b2d00fa2c82691c07b00f22de2362c76b2b011b06334928a8b7f1b042df84fe8d471a8c3ad40ab81561b141804cdd909a000a661c0b3103933061b98385071241ea65fccbf06e20e0c8b34cbfa1220dac8404c7b8ec2598a62fc26508da02e49b94c5d8eaa58e2607c46126a92ffe32086390d552fae28d94e697a3185c9e34bbb8e460d7a524c0bf27052916387812f25e929061939276947711041af49ff8cbe388a4dec26d043526ee3308f6e822b04bc6e683830c5638a2087c10f044e04524b5c5d309d616e21a7c34f085516e631093e30b7110ee2309355039e10ea4a9c80d27b921ce28c968c90c70bf405195d290b70bac863483795aa2b4c0134821937a26ec013481f903e56d45e3481f880a10445cf41338266218a396c65b052d19ce98790fa83db07b46ff447faaae094a21ad0332c3645f214ed4590a41030601a829d106e03021d8c40f17750e7e5e8840d1b490af6322863d0d4d0aee142954e856f1d841f242b1a7ae085a156c0510ce612e2127c81f057907be16a92388263093c732848b10e60ab409882b11dfe00d40f78e43056e3ad4a2b83891492332a15bc2cf09160dc415d82b7199507be1278e65056200d477f82ad026221cc16784890916357c75a82bb056e332c1b983651e263b340f78c46856f09ec1a1833d05560adc52094868577122c2468cbf067a3302158c2ad026221cc12784891c260aec07894551d6a3a6c217945b1dcd0ab6439824f0fea1fb411e824509161234410896b1dce384c078821128aa303c74d82eb17fe5adc3e78f0f0b9a189c69185d51a4904c61b08873049e39946e482cf08fe122c246839f1d6a0ac46608cdf055a384c0789455028e3a6c2178435062e3b9c1d183b104223b347898beb05a2197c388825b052e07ec437885b251a20a40988346855b)) (q (ReplayFast.packedGroup 6 0x27aa0dec8090a66502c495819d04ce03740a489170ba2181429f81fd037a4f74410c747017a03d49dc89d8837b099c05c94ff08de4ee407a81bd14f907f61338a8f152e277405e81fd27724e4229fc809281624c4468874f02ea0cdc935929d07f222541f5845b08da0ee44f1834b13bd14ce06e81a9122e266429985d10c0a18044bc899103fa0cda299c1a9029212b44c28747066d03760d480dd1301149e1f5929a81bb20240d48149122e00840098267281624ac0ce85270a6618142b3856901ba14fc52f8a5313aa539c05d8a572706039c088453f8946129425384a929c63f64a4d95310392563cabf8775070247848e0928b23cd14ce29388090352052448b863b004219240098a5f14a61b54a7385d314ae4e7c9c18a3d01ce090c24380df094a12a49b089d50176292c91390590af6412a293c809281624ac49e86d1283e299a256c4a309521d3c0ba85748353149c48b81490b4a2c4429981a30946129425384a9066e208454d874f02ea05842ba81a90c022bfc57984bd09d647348e7909b236a14f429f803b095a3daa410c4050eaa27dca9e95f68a67149c0a488ef0a721ca42d28a9b066e1d5440584050ef225744af895b122a234449e8533163250344a045339016129c6ee8aff2ace089424b45278292202429983372c1624a44ab85270e8e277429c87290eee1a7450647479012582c49888d104d2101424b4539894612a40b786050ae9149e404960b1262234448b85272b722a5a293c8092c16249447b892912221754a7f853914de4e7c549955b0a4e1b6427593028a7309a440484a52aae4d7454992612abe2a7a293c92511ee24a448885268a67202448b84a309521d3c477817502c20cdc2ba82692c1617443008929124a244447b81a90a721d1c29989ef09d6149eab384bd0462149a3a3c1a9101209c43aa8afb097a567c558922100e2238c514453983522024138875515d212f4acf8aad244201c44718a1c8a670744404960b124a23dc494891104d207f4299896b0fba556a299c1610352295a0fec46d25f906a625284a70a71052648b80250036008400984a5094e1d1c5508149135e27144d1874f03a206a44e488090baa053449388f10a6605840fe8821120214e44df49018c9a18ec32486431b9243e20fec4a3094e12a43008575028e5a8c0fe4533934625d4299864d0c76192432193408a6725d448b89c513460534495819d04ba193431d86490c8606f487c93b908da516a0d4c1491542268c48b89c5004a006c01080130bee574c41085d7259225d406e9278829b20244e141499542245c25184a9030a05243a7814d13e6095c2998851124a24042ba8147296606a2480c9170ba217dcb1f8b108a67245c550814d13e6095c0a481850c1e22ac48785332aea2bec9cf8a7d090e20a40e681cf159255cc2618ab106760ffc1e548659206252c70e4533829a039c48b84a5094e55d42998afa90bb27dca2b899b03a24f8c414414d829a21544659487066e202ca50414da95a05240c28aa10c1e053419b957b0e9e193431d86490946190c2548481082250b40a385750ba217dc30089f713362bcc0e893e310ca21745319424829b52b40a4874f030a1d5431d8649094612a4a43833710160984a1681470aea17dc300898d15fe053424cc32f0da9053654085b7092d05260c28aa10e8e245c0128013273605fc4ee8149152e26144898a9b10122b54ae441498e8e2a84009802502fe27743aa818504ae244c54d9201101225cc9cd8499131a2a4c51b923112024b44b03814d029217ac3878657152e1ccca8a95c89227128c25488170bee15d43948913265a2612489c91315264e7c5728a6f23e62a7a550c74711de26bc5468aa0a6072a3c3688a9e954323bc302890126422a6a480c185094612a4404826325a24c0c394957691df181425184a90e9e24023a3c361151a2a843a389c90c9a18ec3248643066e55ac87c4747a6422a8498588ef138a0d84012801b0042128c00984a902fe268c2ba87292aa62724ac389ab08de574c41095a30bae1d1aae9c01b0946004c25293a30bfa021cac4d4e31fb1561e326863b0c92190c87c80250036008400980bf017220849d18974aaa723bc4e283611012270c49489572536554c4d35341817243e2985caa10c9a009400d863b0042192432180130c0a17dc30085eb1346272441089c5101243e496fc46f26812a860c2840b0eaa0cdc405826125be124c9858aa0a64b205401080130f5a076c3e8856f0da2087c4de80dea617102c42a895703520e1c3bc449384c2202c20584a30952124c99288cb119e051c4ab892d0ef21ca42ba85d10c0a17dc98589f6ab03021c7ec51f3900e47ca918c4a309522024131923103521ca442a857512521744b1f557b84ae097c4bc556181163f62aabc4a50db61b7454f9261152528deaa98a371419554eaa789cd081226baaa7c40708260bea9aec6dd26b9552e25184a51fb154f634e8a2ea9cf129425391ca9ab7129425487550eae356a7f2c83d02193f8e25284a91fca16bc7f1533d897a3f82489c07901de097c0c29567267a244a9f1c0ef01da4f8aa59c413145152b630d85770b5552a625284a9144a15c4508548788220cdaa2dc0f51359254e25184a5023e3f624a3c953128d14e607f8538a8af120424380f51501503636c86db27c7) (q (ReplayFast.packedGroup 6 0x12942548aff262e226c42a88af28122c2c2d0875f0b2a27240c082610355128e06e801b002616a404584a28c9b193419b80dd07e216a458c464d8c9a26740108ab7037a009406e89cb03060cdc4228261163206ac2ce898d10a22c34580890f2a1519360de80130036042c324c0890947009406e84a3094a3f643cd8fc688eb06f40108a33142219244be864d134e11d451786dd87e20cda326c02503064e1c12f8857033a044c92b80e727062882324c32f140a129406e801b0946004c324808b1fb21e6c4504649894a498451086dd01ba1684aca8a24837b03742d381bc87e300942fe41bd804206f432483f11166006c32182cd065e193447784a524c22172326c0250946129488f84db223919260de80dd0f36006c0108643059a128c252864924c20cbc32688ef1442284450295430b322892477c07d135a0aac4d9485d81ba166455f464da26244cc26e912a8c93272c03e8a32837b193432489a68043037401085390f3606f2326c07d00f225f22fec8112661008629c802107e328cc4e58025003618ec25186430026129404586a900fa0fc47e140218a72008406e85fd0a664ba49cf92bf094a12a42b8885d114201f4324c07b12e917f695f84a5095215c4012864d0c76192432182492706217447789c112ea26fc03d85fc91df01f4450485da57e009425289a712fa2afc42e40218a7200842529261004a006c00989ab14b6280452b808b00fa17f2010c0dd0ec2206425284a90ae214e401088e38e0e1e72459c025094a460a010c0130036022c97584a524c2009406e80210c92128c3c7832f06024ba47c08abf0efe254c89e8309206122860128fc690bb01e47e24845804a4c022fec4bd1f890fc67e284d91f95009606e85a707e2009406e84ad8b46272223ac5a901b90fc601285fd07e24bac19b802507d6037422d846d08d2117c23a83f5134e49d44e887452bfd11d69758025108a1eb425689a3135e11d44d944ada5d60fac06e885d150e277463d84ad279d21763a293be908b03744db8a89154e278c3a28c7b02da3e6a41bc76110b117f69a683368a73169c06e43f181ba169c4d540f591fe4f12043c0bd0221009641b85fd07d6037432680250c86021c1ae83f10ec214e407a95b28a7314e4043c845010e1bc41f580dd0c76190c3b086a910b1021e19b8087081a28ba043c263094a21141e0808703460cdc2068811146652a493092ad26ba0cbc5024845908a0cda42cc813294521161fb840d1421021e01085fd0c922114182801b0026068c04384a3094a216450a8a0514020bacaa24859908a0cd497592e90036004c0d1808707d61c1c7c048458036004c0d18087094a4e7c07a83f7081a4ab4a54897d097a01e47f048378b460372410c36911411f8e3f887d08e8f137c8a745fd866e0fdc2068a1101ba1d8419b8403081a0facae78a0c8b6b1d84ae7453f8f5a11dc300892e8a7310342018a0c8a671d841f343f187e22a1c2038a1087e30fec1f88a0c895b0c8497444a78fde1f420fec1d10bae11b452441a984c230fa0a4d019200d037619b80dd0c9a18ec32486430352052453541a981ba06a44e681fd1342097c2538b05273e2a0c5728b1d26a601e446788431231129e06e81fd134203bc25384ad1635129e06e81fd134206a44e68917162a006c00984a5094e17dc2cb8b0f010e01e425e8fe31fbd12b624080dd0352273448b8b15094a12a4408951b15562a342b888ef161e4a644fd41fd81ba4b2458d80dd0c9a18ec324864314d603740d489cd04c60cdc408960b02924aca0d4c33701ba193431d86490c8629ac06e85a516362044b05893111a209a424a814981ba11a423682fb11de27ea06ec0dd035205240fe859b144a0cdc207956e89271a741fe95fa83fb18ec32186ab037b006c2518013094a55820d4c0dd122e193400d863b0c92190c00984a70b4a17dc2cb8b09138206a49bc8ae5132a021c2fe8af700f22bac2758fea83531694a7192490036128c00984a504ea56020a4c0dd094a12a46ad8b0b0ae2166c55a89c907fe05240d489b9163250340de89f703fa21644ae877d0d3228ba0fec59b1392095c25284a90ae22ad40c184a3035601c4ac441bd956a245c588860d28ae356c326802511de2a6c1ad86af159a1e9419e87e311664caa0d4c1a904c20cda0d4c4a71bba2bfc1ff8183122e2c44306945703520cbc54080f7105207440ea89f7106e2b320d4cd5b118e06a456681bd13ee23bc54d833708ba124a0dec33708c257aa0d4c64d0c76192432181a913ee4eec19b41a98c0a11e499241498b36272425284a90ae22ad41ff8183122e2c444cd825f029221449ea414993364f8c3069457115620a442e83cb03aa0cec3578acc81bb245c25284a70292169406e8b1103521b445728af323962bfa0d4c1490b4a037458c940d1372515c48b8b110eaa183c25384a929c61a5c8f091e70b6a487206ec1a90042128c00984a7037a18044228149037a180425688090a66502c49888d11252255c06e85390e521ddc34b833724d61d1c44a8a89153e116c99241bd901214cca05893111a224ac0ce80dd0352052448b80210026037c0de84ad0a7e07f40b7821f08b6225419b453f84ce02e49dc853f01ea11b444a453f94f229bc96f8a7c83fb05240de84ad101214cca05892b033a099c06e89dd1042) (ReplayFast.packedGroup 6 0xc5419942ef855627f2169c2eb14d10aee1fa92d3156509de4d292d3141d021e2f7831304ee021c4bd832f01fa0aec4fe8a1714621b5c3f8826905a6284c22f8ae685a704541e288cd144e116c4e785d525b5021e0438313142d021e0438277062617bcb41842d05a603bc177845104ce4d2a177c81113fa117c9d786d11435021e1898277010e116c1e28a12810f09dc18985ef0d0e0a1c141828525b6021c3728a13065a090cb3a4087810e0a1c56781150d5e0bba169c2d3143d1a1e13382d3050e1a1c96d91e31586045457c85d50d5e27b2343c2d308b60f145618a4727b617d6140828506160c3486445ef8626021c515431384ee0c4c1978707066e0064008828305024fd49f443e388f64c3a1c5d67508f90cde19582810506448414082832c190cae14082830d221a1c89043138e660ce4195811504ee03f415d87f10fd20a040b085ef066e17d423e87d10e520c4c5268a8b05164392189c2770bea03f415d87f7010e0a1c141831307160fac20083f507c62a121c5c2770bea03f415d86d70de90c4e1408b1714ca27e454e88950516100446588c921ce22a4449838b03ea0c4a19bc5ef01ae09b40ee92090ab60862195c27701fa0aec3f887fd0dae021c246833701ae09b409288cd06562af45718a4d15b62b7c40686f9127e22ec0b086071516118c777897508a62aa2195c27701fa0aec19b80d704da049436b8087050e0064140863d0c8a004443485d102c21aa4045816f043e1f342d381c9065641fc54e82fb2ada2a62195c63d0c8a1aa4140828312fa0cac1408283224125f6140828305be44824bac01900223c3c04548cd850e0a14a76486984ee03f415d86d710d225d413b80fd05761b5c434897d010e09dc07e82bb0dae05844668a9892fb021c13b845b078a25d4530845f159525d61348fa290d309dc434845b078a1142434c08713010cde13b80fd05761b5c04385f510d20cdc4ba897d13034b6c58b497d84b609dc07e82bb0dae1a6cb134975810e4b6c4fa433784ee03f415d86d7010e0bbc0b08337119b100437ace2b119a24f434d86f490d3021c57189e515b62b7c2ea825d1f450bbe5898b16810f09dc04382ef01fa0aec3f48d588beb116c1e28529149a27942338abc8a5314a44e98461148d14a622f846d13c112661328c3e88a70a1c14182850482090c9db445194ca2b8c22f8ace85df09dc04382ef06710f16143828508a2114c12187f105750bbe14182850dca206c196823b0be9021e13b82d3003e192c141828509fa0bbc24c87330dca0cb407382430492021c294897f131225ec1e2886912ea02fc4bb897d133e25ec325801f09fa0064140863d0c8a0a1400895bb09720224355877f0d3a0c248a8497d89d609bc4cb49759f56413c2759333132d14a6325801f09fa021c7d58529149a02f482784eb26662b6a294c64b003e13f4143828504ca25d44fe80bd022220f40ce93332cea23dc4668a27142613acb3887d70a5125d67d583c510d2006431e8645002202243558973017a29a403d885490d33eac325801f09fa0064140863d0506004425c8089086a1e6c9f443c5850e0a0c1f5840f07ea10341f08ab90b5226c2043c28705060a144c98a5515ae099405e8087090220f40ce88bb119a4cccb3a8af9158618340ea87a52ce2117c43484391016123c1e28b0307d62b84557497385020a0c4b8cffd1eaa3d4a487c24906591266325863d09310bbe13b863d0c96126413b9321131e27a4afa82ef0e6718f432586d485df006400893731436294403d80b91ebd0b4e08486ef057509de199890f14e625cc4c1826504ee4d2c53f42779472250453b8973130602f44ba82d312e20a1c140827705060a1440d87cd0f9e4044812902d203e415c31387070cbe1c441b9823720aa1cccb3a8679129629c4177893292e70b4c4b98a7f12f31f3ca114973928229dc4878a73003e192c96d85d90ba625cc4eb497592820b4c4878a731b0a3eac10a942314fe4b6c16989411b0a08547d5942314fe29dc00f864b0ba625ce53d859309fa358a4a9c6d9280525063688332922b0a0c4a0901d05aa40f2169c331121e0a04141891521ca449408f82d31fa1250614182850612445416a9144922b243c51c8281050a34c448a49178db209a45734915921e40e2489d02720710b4e1698a02921f28e4539845f08d229c442e8a6c92031eac3e848ef8b1a1352459c287050222860ba83ba822b079c08a485d850e0a1423b92d690af1ba4196485590164d420b5c01304e205ac9d69417019a0492422c0132aba4912295c4bd11ee243c29587df2a111e2e3a1860508f605ecb0a841b258e24bc97683bc8f03004c15a80d327ad1b7640480c68d7b004c08f94d08c9b1bbc35e46498b0e18ca321c45508a21b0ca5d463bacce380ca0e45398f021e2c40144ad8c663c449bd44a988f2086a252c75d0d1d128e022808888eb0b6c85f43f18cf621aa19bc9db1532175454a41bda07246a40fa908c822b0a1c14287b508b103760f981148043067c3b595388037006c7e684dd233d006e26d84d91fa9004e06e81a30026006c045863b0c86008437886a92a95037606e86dd0a7212b2012c2cd27d100863268475037a006c0108013066e19242529261065e128c01283f11569009625482ab004912a61f88a80804b0fc4540802501ba)))) (q (q (ReplayFast.packedGroup 6 0x445a2f7c283050a17bc184911305aa45022f7d01b05aa40d2294c24526dd124e3ab8492896f03fc7b7443788b6418a212c80718b90fce32d94b6878b03bc9b642bb8a960aea1a0c03d14e90cfe20d92f4866f2044b05431d828228ea18cc03513fd0c5e32d9680861f147ca8242ef88ee3712080c013062a021c08040078066001a169c3f32a550aee32095b085271044a9b429190124ffa139c80b21e5079606d845b010e079446685ff04e60bac526934d14c109ce46685ff050e1abc06d845b157a4d3456541e5810e0c5419882870d5e036c23d845b010e17fc2c981e5052209cc5268ec514a909ce06d82870d5e17fc2c9847b03ca0a4414582728523036c22d808715962b7c57e84011dea226444b88bd118e0aec24787d326ad09ce2c980db08b6021c1398ad71dea0c3c44c427381b6116c9a741e581b6116c0438a9915163b1454840db810e036c13982eb050a07948a1427393fa0c4c0f288a884b30a4c1488341067e21aa06dc8cd06261b443998287050a4b5c56081e501b6007c32585ff0b262b2c27e8abd1ac62b1c2e992da83cb036c46681e50c0e506c06b82b501b6181c10f80db00320044a4141e583ca1bc439941e5919a036c0f280d70e66096406d9321119a079406b8287050a4b5c00f864b0b2613f46b1827315962b0c56087b3158d096606d9321119a079406b8287050a4b5c043801f0c96291c5328a5114c2164c27e825914a909ce043845f15a62b7c56b88f915b509666b1825883cb07944fe8281050a17d4606902484b323e452e41e583ca0a1c14292d704b226041408283050a1c1c0614259810e0a145328acf05d617d481241e58c7a192c28186d501b64c8428188cd0502007c3258283050a164c27e8d630e0e0cdc06183eb149a29845d68a5c839f03fc90f40db839e279412c82ef010e0c540f293a301b507960f2863d0c9650fa0f2c287050a4b5c0e789e1010e0a040f289d310b60bbc13993a303ca073c4e98d85122a273a139c1e5010e0c5406dc335039e25dc143828525ae2784043801f0022274c06d82eb13090966143828525ae14a20f2c287050a4b5c0e7852913c9073e17781cf26f20c4a0e7c1cf050e0a1496b8087003e00444bf898701b60c620e7c31702160bbc143828525ae007c0088437039e036c0f286d1158217dc71f41e5839e0f1418b82ef096e0744306808704b203b4143828525ae121c0f28829046a0b4c463889d1182290c9c4848f24c61f5c1e1896683cb0a1c141831d14861b1444a41cf886e0f1418b810b05de007c00881e501b609cc25b81cf14860c760c185ee84e7205c3098287050a4b5c1418aa5158e291c3d585e701721f44815901d1c1e1c041e188030c4e40bc3c182730e9e10920e7c3c5096e073c0f28437010e0c5c12c80ed0216121c143801f0506004406d8a430da2294405d902b203a38441e1897c83cb0f1418b825905de0a1c14292d7010e0a0c36281e5063a0b4c3078e97158a0bac52c431d863a12dc44aca59030a17be2d289a8896f096404380ed0172224218ec287050a4b5c56281850b4a26d20f2c817050e0a1496b81cd039e2b1c3d585e703ca15643e842d3810e03b42438287050620a411a88c7113a4e2424787d710160fac18e8ae105a62b4221bd253010d0f160858287050a4b5c55e8087003e004406d8a4d06330bac4c14317862e11842338a4c862f0a1c14292d70a522af2177c94105de0a1c14292d70a522932177c94114c2274c12e8287050a4b5c52381cf096e0f14143828525ae291c14090cf086e021c14190b9062e0c641778a43149a182c0438487050e0a0c4088895119e231c11a85ef12690bbe1778086878b250453089d304ba0a1c14292d7148e073c25b8283119a0f1488c843713a6021c1418a4d112a233c46388e5112e4c5c52a80ff06263774274895914ba480c52885d90bd6449a4acc5d512b10f160438989050e0a0c3628a59149a27f444a82d105aa233c1e28c1f14d126261778a42928312dc143828525ae021c1758acb13122504143828525ae0c4c50986d10e0e361448a494193120a1c14292d7010e0bac4a080af268e225455e4941850e0a0414292d713c2021c18a900d017e25045604989850e0a1496b808705d627842368abc93031b44528468786e61c4439044b7896e0a1c14292d7010e0c541418a4d14c227f419883330a52204488a82bb0556231c52188970d8a3bd4343926114a912de143828525ae12dc55e8529050a021c14392d7062a284c4c48332896f12dc2338981010e0c5414283331312285c5158895268a231c51388971dea287c99c8d85143602fc8114989850a0a048638283222a0b543839144896f27d4143828525ae021c140863d050619144f28529112a4d1474a9115218e231c4f888970f56273c77a82d105aa27b489d84b72289260600f801101b626044c189e4930b0a1481186d1017a27a24c1c087062a0a142339023017202fc4c786d106692606143828525ae14a48a1497da996123a4bdc60f0c1a2c1a4bac81b1ab123360438315066122a61408283224a439416a8707235521a60ee85ed26c11bd6b4c829c8d0f006432284d48bdf1d4cae5445184d658a215dc28705061254248889504c20fac51582bb138d0f160438487050e0a0c155831714861b1463d8a591352183c8c54313810e) (ReplayFast.packedGroup 6 0x91c22b890d13be16bc2ea8ea713c730645f882eb180527663f9824708ae243430a8c331a0a360469581f705d63a622bcc6150c324a0434889d90af1278648686130c2a18646d38da90baa30ba4ecce4f0ba208fc123821b13b2277e48686130c2a36bc61a85af13bb07dc77949d98d223cd448686150c3216bc6d88c331b4e1b640f893368af31fcc12384570ba208fc10d890d0c26182430c8dcb1c923bac7508f291e2e07dc61d8c19186a30bc61b8579086620347b4490d921a3c9c2828f09121a3c9c28489d893b704b475b49d9a6d638824ebc00b1be1275632b865b1ced274e7c28eb693a330f461d49cf8912184c40b87ad0d09260612f89808c47174c31149cd8bce4cb23d9cee10f6505260a49115203a0c2485c47598eb24442359c7090d65272e36486cf055d272630a816110261eac40189c78d961b4c3ad49c5807e2d324e0c1391c2526fe1c081a7148926e60f387b5104e11540558221272526de26a8fd8936b402c81b8373205126ce1c4907884ef007c143828304ed26c600f8a1a935f007c4fe489181ee22424d0c245047a59722f8c5f103ba26824d6c06b29a526ae05c93849353192c10c49a792ee0862254c1db0951268e22f934c934309b4965499f85524adc341954c933b43ac1ba90ce9337041c01345f388f607742f9930e933311b496d499784d6090410b8995819a034c16d49938bda0774228499191f614d47cb45b983a209742dc498f803e285a4c6c6450d061a040378026913f227c4af4989980230446129543184d261e405827307f21d5ca894985813a57424c1c7f70fd21e7214bc377052d2606077818500f214ac7f2416b82be05aa342c6852cb11a8e0bd9615258e0efa009c0130d451ce600987388f5f004c3d741e180260782158c013056125fe009967292fb004c93f497780264f5a4b9c0132ab925be00996688eb7004c3ad49678026595a4b1c013272d256600990fe815b004c0564941802656da373c0130dcd24560098d56917b004ca4c48a98026508244ec01328252266009941490d7004ca0b434d80260d3242ec0132759216e00993d88dbf004c9d34653802647ea325c01318f118ee00992f28beb004c36f45ef802648fa1fec01312c50c4e009929081cb004c07242f18026483216dc013241506660098198804f004c01342af8026194a12cc185260103066c78d8b1762362413184bd1c51024e04983090181079601c8686822b061444a401f810e0c5419882590656193c31e864b0c8a007c1fd83fd21f2169c534401f8656007c08a885d148e096416780db08b6021c18a8333149a07944e9881502c2096c24788cb119e231c45788e5112e502498b8a5914aa185c9308ddd055e1eac2c68802855f004c274864f0c7a192c3228a5d24e21e949d1895914c1045612c832b01b6116c0438315147e0fbc1998331149a079423e89d3022a096c52e848f119e24b49bc8a611022270a12cc32b148609642f7885b055e0c4a12cc32b05060a1c52186c514b217d41788a69065621b4526401f84b2007c04382ab0656036c22d8287050617d44668a4305b6293417883e114d20604b108071052517d6327863d0c961914521833521f10bc6143828308362b8212cc01f010e0aac19582870506290c51f85ef25a62b8442d89a92a9e0964157c1e50be9096604382ab1486216c5238283050e2b8453492d313521b1452c896f055e0a041428a65057a1a64403914122c240d4870863b05e2024c12c45f588fa036a2f7c32b01b6116c043831507d6226420e83330662293453481e5101611f44e98491022a096c4678a5d125a4de453085d52c7d007e0438315003e004419981e511390b6e1958283050e021c1558a430d8a296419a89a9030a036c22d83eb08362934534826105261d5416d9516866b0a1c141841925a50cae04383150666079400f8011113a021c195886b066a106445485ef055624540e488bc8bdf036c195833511520e941d1886b03460724043828705020a0c45e897323f20bac18490b520c20bdc862432b810e0a0414185f5055617bc454832b218517be4668281050617bc08f88a91f0117be45485ee8beb21ac143828325a60cd414082850bea432448ac915010d17d6435828705064b4c19a80870bea245617589148beb0a0c14285f522260b7c45491168beb0a1416a82d11152450219ac86b010e0c5406d8287050a0cd4199833103ca11f4b3a86d11b0a072415a4335810e0c542fa83350e0e004400c8283050202247c045f590d6169c4358941023e0a1c14192d301b6193c31e86450d5617bc2fa831303ca1c0423e83ab0b361db24a0c2810c7a0a0c32296af1f0121ae454886a922b036c23b8aa490b7021c18a828705061914142885a9153021c18a94369133021c18a88a903ca0cca435c087062a0064008886b066607944548899011622f614182850502432c7cc8f829153004c043831501b60ccc32782870c7a0a0c210842b08fa1d8492083e9049a0eaa44cc087062a0ccc0f2801f0022226444ec6d101c5226606d808705d60c5419981e529aa25cc23b89e10da202fc560489584c24c7a435c01905020a0c008808b1f01216e1f095b304821fbc22c47d78d8a10a23e9c5cb05391ece1678e7505b2397a2fac2810506398474482d91e8117be14182850bde0b7c16890210612)) (q (ReplayFast.packedGroup 6 0x184c30a8daf0f4a120c3f587f9046a36dc47186130c2a36bc30c8da90c2e36b4304841f178606140b9848e846b096c30986151b5e1e9424186191b52185c6d686090eaa202caf588cf118e239445d89350b764df42928d2d135609420f8c24d0c261fe41f583f907ca35b20b9c8cb119e244447282350afe148c2dd414b8ba21fcc3f58f6c818301dc309890d01e635442e887f30fd63db403b8613121a03cc6a886151b5e185c6d6813b049a1fe422d815108f630d46c7814b028e05d41d1839701822f0c1f2818510a60fdc6b6414b8c26243403b85d101e6354423d874f02761b3461a85750ffa243430986191b52185c6d68547097a391c0fa8e1681e70d84486807702761744079814b02e63e9c357873b0c262bbc19e81f11ad90cf640087f3049a1fac3fc83e9133e18ea0f8c6131a0e360c19e89e31cb905ce0a580f30c26243403b8aef1a0e04ec40087f3049a1fac12387f9186a1cec3e6863b08de3acc22a899f1b060fa4af6414b8c2a186448483610c26243403b8daf1a0e185c75881731c4e052a0b9c6150c2e3ac40b980f30c2a18644848613121a01dc6838c350f9a11bc72089df1dd505ce30a86171d62186448483610c26243403b8daf1a0e17447d3814b93c639ac2d78e7281e7184c48680770c2a03cc5e1813b0d9a1864484814b03e2030465283610c26185448680771b5e341c09d87f3048e0a2c1508e311cd638040b985af01c2038c739809f1f0a0cbc72d84592c3d07c6309890d00ee17440a580f317860d846838fa7194a0a2c0b78e3082a307440ea8c3508f2360a0a5c0770c26243409d86cd0c2a186448483611b5e341c30b8ca505420a2c4f28e6b1d6216bc4f540f38fe61fac2e887d108b60d843098615121a01dc6d78af115da18646d48d070c2e36b409d8609030a07c461a8fa708f2363c6c1848104c2100c3d281d5103e34b42d881510296279419d85e324c6246c46080f3046916c630986151b5e075413084810c2e36b40c286191b5218246a480ef04a30cbc5af41f18c2e243430980771b5a061430a8daf0276053c0e880c10b6255a2060c707016901de486807713a218540f88251018227643cb85b6903f120c07b959327551e5e0c2881108065684ab58bf0818301dc30a890d03e209442e887f30fd61d3c3e8845b0b6e0304a8d45b7abd2308a128cf7116e103064868615081a328c2ea8bda80ef01dc0f8890d0182094440f8d931762102c6a1425180ee0fac09d87eb0ff21d0c47140c18ba23d3203bc5d1047e091c7968077121a17443f980c105f624bc22d8916818317443f987eb047e091c12881f1121a174430a861908b6546c67989091f4e32444868bb10c2a363430986170c320a2c73585af00fa030203bc077121a17446268f4d18da55ac64842518fa215bc10d40778ba2243409d81f10ede09447a682690c2e20243b786150c323e9c2158e610f2e340c6808d0517261d540c2807716860cbc66385b725391e5e13486171012185430c828b253a35346a78d4b173e1d540c296b50b6e1e5a128c1f1121a17446798f4d1a8610ac1458fa71cc107c648685d1047e091c0f8825102de086c22d847b122e3e9ca8d8cf319220a2c7384917aa36350a47bc11f11af00fc6f880888f2f34741978b4a854f0054044425187d624342e8824d047e091c0b793610396086c9738e4f1e3611ec128837d070239c41538f4684a3185c30c8d4d097a352a0f8c1f1121a169c61c825118461bee2078bda84a307c44868bf1184617443f987eb2a36116c23487d10e9e27620f8c90d0c2a17546c681f10b4e36ca0f8c6151a0a11b4a8d840f194504ee4868615027607ac4f081f104a227442ea8db10db2097430a85a71b6655944948925122223dcaad42518c2636d42d38db704521e5c7a042298b4e1ab20f8c13b03d627840f88147121a184c30a82291a0e36bc6da8bc303a21b6412b8d8f29e611b4467886103f6094405a45b18c26101c6524229827607ac4f0890d0c2a175412e85fb1b6104ee0f8856f0ba224340f8822902f615b40b387f30fd6185430c87d1121215e46e8845b042211e448b813b06ba16c47398e5d1cce4f7c73545b18b620dcc7a58f1505723cba2d8ce091d823aec75b89bb0b5e235a128c6912c4d08a648689e1187630dc1148b710b4e30e437d8c36845324343098c35101a27841318625125624f44a98c2283e324342e8823f048e094410c81f113d230dc3f987eb0ba2278436c880d04521f4422d890d0b622b9c61145b1921a09a461142918b4e30e2114c615121a30cc4e886090e521d3c3a189d918721d544f6829125a24fec2d88229126d27b62048bda93d3094472781f51c4107c62e88247047e094410c8e4f13c224343098db5186a1b640fb81f115ce363a4f1c28b1949276648686130c2a49f2128c615121a17443f987eb0c2e09443e8845b13b211ec14f891713d23ac44f149eb9e960e2473949e993ca395c71883731c75245e30986191aa635446a589171a8527966d58ec706e239da4f1c5d104a21ff24ecc2510ba2527430a86170af2154c3fed36b0ae91e5e34c8ca48af3191c31c86d484a3185430c9281121a17443fe87f304a2185c11f82470cd61f3436a821b0c7e191c35d949d2b9a115c2a987970af2393caa682a9065a27647758ea103ee278a4ecc9d90fe6) (q (ReplayFast.packedGroup 6 0x19a49de865d0736136c6f98ddb1c3a0f0c4a5928d026509fe060809906c209fc95e8dd4818305cc04c856f02fe014c03b85030cc2556446e8879018214941a0836106fe0d941bb8ec71df20bdc12687f9037e270471783091d5610fc71a8e58818301dc2818173013215bc16882dd068e0dfc7e48501018216ee0df855f823e0232060c56f068e01dc281855b1be6375c387868301821dbc96e45018a02375c6e783091bb23b0c190801527c1140604c80770ba2185430c81bf2a520a721a3cdf91d523a3a0b9c0990ab615bc02980770a06184c30b8edd1dca1c3c32e817306c209fc6ef81bf257616ac730876f1f52556213fc4db02fd05ce04c805302fe16ec2b780531dca156c76e870f00ee140c3098617037e16ac3b780c129e2398204cc17f00a6174428085751f0a02640b9855f068e09fc76c434786c24aec4f2427f8abe00ec12680530ff23e141f2931500ee140c13f8ec71d1e0f0c1a384b10cc253c473b4347825a185c30a88d511ba4a34427834702b21c340d1959d0aa509fe12680530ff23e141f29315093a01dc28186170c2a197492388d9127209fc73c805b0bc6049c2a986410e1a18e4398876f0d55178e03b850304fe39e413d924711ba213c46a803b103a056c04881eb03ea4994704427fa48e2354946812d04fd157e12680530ff23e141f2931500ee140c71e8e571c7638cc32e83690786157caac94f11c61157e38886170c2a235446c928d127248ec39881270ede2ffc2a9417381321744280857502fe157c0b984db1ba505ce02981730b77136c6ef41739f0a05cc1c083671d8d05ce7c28173025a136c6ed417382e616ec03b8503108e23540ac9247034e37e20b9c0770a06376c76381a702e516ee94680770a060bdc13fc71104fe50aa17bc4db1bf109fe32e924702e623641ff94468133093402987f90ba214042ba8f8507ca05fc24e86150c323b3c7228f151d6e0e0413f812d0bc616ec6f18057034e0bdc0ac842d108e207404894591e02025404c8e152cd63a722ddc12d00a63b3c1c0817f262a39fc33d805b078648ec451887d057e0b4471c8e668a0314042dd85e39c8a00e40198e6724d238522ddc037007600f46fe92691c61157e2af803b0062374a2afce45005a378a280c5010b76157c73345bb8a0239142ac8f0d025e014c767878f02fe1274309861704f20df42d581a3299a53ac423884b1cfe21ec43a805b05a213c4a13881d062a0bb404893e11d390e66a6681271dd20e641ad45018abe1f3402985010b6316c42dd8e3d06ee39022ddc37d07063b2a2d8ce611c620de473145018f1e184c30b85ab0ab2014c0d194eb0a02237442788790b62198414d85b71c7a0b4471945b7a99a000c09789dc8b6339cc7718e308a0301dc28184b10cc239c20bfc54702fe39a4280856f0abf1e3c02986130c2e16aca7892c28a03151c0bf8e691dfa014c76880770a061744791865d0a0215d47238f85248e0e0475c88d511b204b4388928d127205cca1583ff0e61140632e86690a8e01dc281855b1e3a14042af92f90961157e2a3803129e2379a280c361277905fe2a38efd00a63b4403b85030cc200f425888dd10f205fc49185251c8e0dfc2b78f2282ff014c2a38ed10ba2093430b87f90c2a0b4416e8e811bce53ac98a806107ca4aac7784151808205fa09dc6830d5102167de850080a7014c03b85d10c2a186404294d700c20724a9486770539021602982a902763d0404284dd1bdd04ee029879b0d064b72094c6311baa136c73340538c26185c09480530f26157a029c05302a23754094856b0f26399ca3a813a80a704a402994771e81014e094856b00a507be0fa8b7280a716c432d81291d160b5430986170c2a15643c985ab034607240f780531e1a378c09784dd28a63bf41c18f771e0216bc65a8c971e6232da029c65b1d160b5433a80770a06185c30c84d92ab2149426f88d506c2379c6ed887b09a21c6c029801715b116c6a3281288aff072430986170f3616aa094d53f0251151e30b86192d4d1156387871108aa39ca094c1511d1204a47a080770a3a37a2292d55927424cfa240c72b1e8104a67a089d5090239c47a38f4105aa0fac09494d90a470e2401c8ebf0536514c43a81a31272155c309861729723892094cf4105aa19d403b85030c1202d40fa803507123a7c14d800510de21dc43a887b109a20e449c9173057e000c003848701da097c094873489033d044ea85d109020b542918f151c2a02d40fa8147071215d474f8f8513b5148e2408f4113aa01dc28185d10c2e1854aac88dd10f24cfc2918e2f016a051c77889e48a470e2405a88e88903174473b8e671c0202d40a389610aea11567c28e5c846b19c438d943b06b505466f2815129de09343fc823507d211541d0825088ab1fcc3f585d10fa10cf634b869b17cd0946a188422846b174430b86151d620e3c152857483e3196401d84b082a31e6c0a886c10752321c2e886170c2a15d45ff8553001e48520b9d247007618a20a8c66900ee174430a8619054a484400680490539052e99f86612742556209dc4df1e8103ce7588edc8183197497d955880ef24342e8824d0c26091c3fc8615027601dc6838daf01e63544060853b1f0a052c22d84c31e9a1d3c0a88d83186a363c0b983eb03e20f946db8d6d0b4e0fdc5e1417384b6) (ReplayFast.packedGroup 6 0x3cd40aa803b016a0564a788e7100b63d1c029903a82b312040aa412b855604aa0aac1591e1104cea349460824f190431c86a8816b37bc0048f3b0aca02d47a084df1e1102d60048f3b0aca3c242a384db1e350266593840f1645014e0298361254d014e0048f3b0ad239c402983891c9d014e0048f3b0aca016c09384bb00a602d42bf8098816b02d47a084d9024f0554099854725ce3d04093815909be02d20acc0090aca3cea0aac0091e7639a42a392e71e82375426f85651ccd04ce02d8e4707123c8a093c05b1bf20e246e940b580b63c541c48e4480a7014c1b0805b1dca02d47658385070e398471e92bd242d03ce00e8302816b00243e78f3a813337e478a84db1e45014e029809906c248b204cc053242e0e047a0836100b60a9478a924b09be37e2029c0091e76016c2b4805280ef00242b48f3a80b700242b38f3a80a7014c73b83811c61014e1be837f1cad002600481a30c2602643fc80530fd63d9c00481a329890026079856b00a6049c0b980991e8203ccaa682d5016a48e475781470512196c30a86171d623b7409794530b621fe412682a907ce1c6c1b08359087e3a4c25080390266377c13c80770a063b3caac92e711aa2374768887b10f2016c278829905da002205ac12700a61fe4126809901e6553415483e71e8205cc32d82790cea01dc2818e4f016a15cc2b192231c1a3b3c76e8eaf0936556415c871311aa1944769412781e6519402987f9049a0264079954d05520f9c7a0817305aa196c491837d28a621dc093884d0e323ba42db871b073103ce04c8f4102e6196c03b85030ba2055407982df02b2051c1be92390aea14944e9415981e605cc09980991c9e02d40ac836106fe0ddc1b28df91c5e3b1c77c81bf1381056604c8f4102e603cc16f81550ff2014c3f5879d0cb601dc28186130c2a149478a877505f605d40bd8b77179617545e740f382aa02647a081730cb604cc02980770a063b3c6ef8ee5007a556446e887901e638340ac8e4f034a3abca4682d5252e3a220d2c0770a0602647a0865b00a63b3caac88d912723b9430b86151d623b740df969d1d960e5c4e0415980ee140c04c8f4102e6196c02981551d9e556446e884f007a17440a381590aea3e1475740f380ee140c04c8f4102e6196c02981551d9e556446e884f01e602d20aac0531db202642b68e4f1e8205cc32d82df06fa0c5c43b884d000607d40aa936b0a4505ce099809900a609343f586130c2e08fc3fc824704fe53bc0b98de3039615ac77b4173813205ccaa68f4100a6091c13f921705ee07d42b58ecf05b21fe412682a907ce00cc0f7884710f64b9c11a8efd034a3ada17bc1730ad605cc13f8671048e499c70a4173813209fc90b94ef048e3d0402985d1049a1fe46438ecf0aea3c547c2838107ca3adc388969112964a340b94155a6d638ba079c0530c2e18540fa803302aa056409780f31d5d05cea1583c302e509fe12380991e82014c7308e670ad639dc9b584551c0202d40fa9691070233744a74247826602647a082470076485c13f424781323d04099824704ff375497384d91cd1091e04c8f410cb201dc28184b111ba213c255813300a6174412687f929de485c1238e892a9a15d40ac8f851bb60f9497142478132485ca778f410cb201dc28184b111ba213c25580530ba21fac30986170ff20aa4123879d0aea16ac7c292c325ce056426c8eb882b3014c096815906ce0dd4772424780a61fe412683e70132485c7a0865900ee140c25888dd109e04cc0f781f503ee08d4123812d02b213641b38ddf25ce3b42123ceb3075e382211ac0530ff209341f3839d046907be0aa8003024e04b409783610e32579476041a58786293a0b9d2e31d1104ce04c81331c9e3d04029856d02e6137c7674173813204cc727861302e6185c2d581750ada485c2b78f4103de06941bf84df1ccd069604c81331c9e15b42b781a51e8107be04c8f4105f61dd40d2c4df1e2905ce04c80530fd61fe42b7879c8267014c0a380990ff23bfc11f824d00e2014c0e58f4e8133014c03b85d1049a08fc1238615013215b409981cb034a147428a821902e60bdc13f8f271c4216bc0f742f7826637ba13fc053034e3b620d2c0990aae3cd2099c0990aae04cc79a41738132155c2b681731ca104ce0998e391ce105ce0998077013215b425a8e82826702642b68e4f013201dc28e85150ad604cc0fa92851e8d04ce7178e1b0e1e197c1c488651e3d04a62d394748183486c48181a4813302640b981bf008204a402980c10ab63c34767856f1e2a4aec733837f0e1e184c30b85ab0ede197c398894b251a04cc6e081eb129e248403b85030c2a18642f085af1e0254a4a2c41298c2602640b981bf0c2e16ac3b7856f01823c542ad8f0d0e1e014c2e887f30fd60d840948e670cbe1cc44a5928d02660e5c3e841339d9e09343fc83e51d6e4c54447813282e702642b780c11e2a156c78680531d9e378c13f8361025205cc733427f813215bc0608f1500a63b3c17b837f04fd0bde0608de3013215bc78a855b1e1a014c767817304ff4af47334173805e05ca0bfc02f06fe05ce16e903a82535acc04c40c1818239c4a7880c1013215bc09496b31ced04a6060809902e60aa4b59812882e705fc0b984db1bad05ce060817f02e6136c6ea417384fe05cc04c855b02fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32446528c9f1db6318a53fc6c302e529f6ab18bb894f74a74a6086dc825713ac09541e5891211240f24a7998fe327c6319543194129de652934d1921200e004880302b129d643591470731259e215896694e71dac0cf83e7071e1b12538c4cf09a218d4a584a6f96f62dfc2028b8a94db0b241638635292929ae6458ca5134632422a3c61905f6103c69242ff85fe18fc361817305fe151c32381950ed929a61ca83a107c905c6138817125b1299e1cd827f0779299636386cd01ca2852531c7bd0f3106863af81a083a34d340e84865830622523cbc8650f2e29861bf90aa94bf16342984a5d93ba0f9252dc9dd27152966368925e94af029ca884a5580f22cea4f6c3a329f5092e1cd89ec847b08f412581ca9343029c18148c18cc61b5238bc68300d2230210ac0cd042a084406989a112b20b6c38b49df891211dc4ef4a53900e1df24c4c0d5019e25620ffc1550ae905c60b8894083a326240ff95db03a235e2240c6630f8e1ef42404985808e261236fc0f90dbd05a60b480268f631ec422c490ba31e457c8c49195232236ec485947a888b06d440084450a8d29469f089bb28be03e40ac4a4da2fa1dd48e14a4b80c6292640a876302e5291e400925c948742148c79033231200cc8c84a3fa10a463c8ca917d248e4c44a47497d819a25f251ed4710ae907960ac813d03c928eeac78ed513c916262c485aa8c2f00fca8f861694730f6c0714a378da61b2c4ee49d1802a27423b1c61509aa1d8c31d4a338f7a27924efc47d13be1b1c4ee82b8945f01a416349e984da08623dfc7bf13d128a640a8a250f7a08d2512c6e5062a021c2468a218d8e205450ec6cd0f7a28564ee81729423058423e4a0da1c643341ba906493eb27d47ae84df2099281606988c094070f9c1f4838d085528063b0841b10b127fe409831291cb484c150800b11c927f63728315010e123440c875b02e527ee20c938a93f308fc16649f782e608fc4ee82cc93eb410482284dd1eb527ce1eb817293e32f443b382ae8b1316242ba49ef8dca0c54043848d0d9a21124f6c3ab0ae927ae39c898293d31f240b949e58c2a134a4f1c9e321323dfc26d90a293c7278c26f84d91ee9278e7b984dd212527867e3919309ba460a4efc47d0f8e0794b3a49dd8ed21d9415749db83c217324ecc58d25dd27563c1878d02e5274e35d82ae93a300740d049c5827e15d24e0c5910b5526ee22280a7178126b618a8087091a1f1c36586d307560aba4d4c5910341267e3de87c702e51e663c4879902e526762d881611089259e61485aa92c330ac2338d7c92a709ac10b4937926e40e24a5d19d235613648d047479f1a252c3a38fac9297136426d8fb6922f4dac28c81cf122d24d67e88935235524de8d491a5211a00cc8d3485d8eb61e7200dc01b10ba466a49ac4dd23412496abf90329237487c48bcf971fb124363e887ef11d31a3c0724643813e190c17e48e58c6a0b32471c68b24e5234e15482cf04fe0f742d882ae91830b344bb82f102b122962cc8632911f090c11d821a90d71fbc3f2879c841f083c103815890cb1e5c83448639f0e10aa42fc1a102b121768d184df1f9d214e8bc838921051c0e38191ac908b1d6c0f7481f8f820e6a025c04b0a3a037a401c58f09a1070e0e181b307b520060da81c502b11ff61c090ea8ff30f6c06f47f38272009a3f5c121023205623d7d50d1996333c1fc82fa8b8f1ebc2e3479786fa0e0488347878cbe00e471647318e1e510a381c3892119079613f835a81832fac06041299e863af473681e51c95030638381290182048c38192a9048d1c0e2b686670e061cc433f96ae8e071c0c9ca47318e621c2c40986ac8e630914060811f025205cc3988017002a1ef43d690d68e6309143d581728b87170c2944229a9120d1a060c70704520232019c12f03ea00cc060884702b51136320806100be005c210848b28220c4c123844d06b91cae48a815482530114094808a8e47078c0ef80268e3b02a427f471985ee573238bc26b010222640ac80f9022e217410c471390d60492360c23b27391ace245819302b11abe13880fd02b11a9665f899d20cd1a8e20c960082030404196406980d201940ac46858246056233dc375285519de10081588ceb01042db465187da234a325c0a702b118c60ac89770b6d18a63fb8689039e134a30cd1ff18ce0bec1fc8c6a801300244d646178012271230ac0090d09184e00489a88c13002435945e38012211229cc0090a71178600494448b6f0024a8145b180123ab22d7c00922cd15fe004907a88ff002423f4573801248aa2b1c0091149151e00488628a4b00245dd452380125aa2280c0092cf113c600494508903002435244558012259a1edc0092bad0eae004871c8737002438b43998012596a1a3c00926390d060048786862700248a541ad801206b217bc00929910bb600494e8857300241d5427f80121c8a13cc00927e104fe004813e84a70024325424d80120f6a123c009252908fe00492b6846b00248fb41ef80120c4a0d2c009248904d60048134826f002409b41738012200a0acc00904a50556004871d29f102d623d86050e9e1a8a03bc53510bd016e00482830f6e1f0436592b7055d014e340947e801301dc02980091c9d014e0ac8663016a53c4738857f1db20b4474486832d5d00260048f3b0aaa) (ReplayFast.packedGroup 6 0x54ec22481e5035a1bca0a4c32f278211340f682b12d0a047c383800702920cd4ac794c705a218640df86f2866b001c06d82b101061b1c0408a4b07a637742cd888c83db0ac4b42811f0e121c04383832f000e036c36386cd0eb60cd415c87b7276205cc05681ed01e111360e482b18562046c09187090e021c1c197800701b6113438f848b2d0a54a4ace884f08561b1c3668a6513ba15fc32086090572508c3db87ab03d20d7427f815911ce456c6ee94e115522a74ac7484fab3a54a438f848b0562046c09187090e021c1c00380db0ec20c4c2d88a6505721edc3d581e90f3a13fc0ac8ddd033e53841ea84a48b9f1ed42e747f589160bc4013815902820fa238fc44d023e0cbc00384212a524f8438f8965227e40cc18591748b8b1c2468d95f90b8a49843d586148b8b046c0918d1b2bf24984a3e952d0b1a05642e286088e3f001c22684210e121c1c06d86c70d9a1d0c42e444d8562046c0918701000e036c36386cd089a122c4ee82b90c121edc3d595292b3a07a40ac8253077e0f441de444d823e1c24003844d0fea517c38f87450fa21594056856901e11c7ea2f89650852382c764830b1d21113619793c10d9a1b1c15881230e121c043838007089a54a4ace871f08524de42d5874f0ece336c1df471f81b61d143ad885d0f320ae43d592ed03d2094c1de444d8d9a1b1c384870101b62114072863b085205cc38f8715076d0f4e0f0871c8563047c091800701b60ac436686c7089a047c09187090e021c1c00380db07a610ac42780410c0a0874950917f290a25dcb428a5d00c62a4a427c007023e20ee302821e87a705eca7a821f048a1f2caee857f077a0f4c214444d823e048c38487010e0e001c06d883b0d8e1b343ad884f1dfe10842458a650afe1134955821e909f001c3838123023e20ec36380db0d9a1d6c42c959d0f1520ee06d82b18102020c0df82b08dbf0ef49f9835e8b9b2624258d62125b1111606b826d24f6588415a812505ee1b7a003c6d1000d0cae5c38c9907ee320a056cea3061239b200cc24710bd001e05688190e0e1f3436386cd0f7a27f400380af27ca006408f8701065621740e08a6326d603c2195c0af0f9e508c0088287010e263c1958d8514562aacb3a859304d2284c4488a1e80331ef4056870113fe111400380af0d9a1b1c3e688190e0e4dac00c879d0962182200cc75d0ebe1d6c00c89b689635ae42104445823e001e3e794230f7a1b3436380ad000e09c42228125250e49ec15a8de10c1217343ad8a1b065628ac74d8a1e888b1b3436387cd015a206438383350ec21d7c77d875b24c2021c1958a0f1446550c50f433583921e72003c7cf28461ef436686c7015a206422d80070e0249ec0b9875b131e0cac9a68a2a800f02b43de800709161d8430440078d9a02b43de86c70f9e1f3440c876f0e0e042ca6a968510ba1d6c21083a306c21824a57813101e2111479b80370962237446c884f107624e400387351ca902b636880ac842b0d2c4fd40ad934a0cd405641d18c5a3244649940f192d02b610a8707102a0cbc3e794230f7a1b3436389a504e202b422d8a5926d612e4536870124f6588415a8125250e4d84005800f0022294496c850113be37841f585cd27d229e455a8ab303a12ad66418c651962550c65541d183a245541849102842b1c1c55a87bd015e02b410a842308f60e8c0b095cd1b0a03c45248fd8842b2ad405787070f7a02b47ec82151bba1b8c2c993632b9a36140788a48842b1c1c05689a51fb22ad4add82152b9a166c2684ab58e0e20543de86c7134a09c4056870124f604940b980fb1bc218a63148fd8956717f42ec8bd8956332d42eb8be2955f1a347ec49a592f22692556d27700162aac0344a998ed616aa4d2c9a50656287454c49a59532116c50e89a5131d2a663688a98953f1c1cae14a998f9e508c22d8a9f0f7a02b438387cf28460cbc3808a989557546415a4aa998da31a46378c7518b623e46394a99885229ae366881512ca570c2d5936b097229b4b10927b00161402056ca99015a0cd622d87cf143a508c4c7832b066a28ac51a8f31141102b636880ac9497046c40040ad815a263c1958a0f146a1f3c1fc94232ade28aa056c32f15325a1405680ab0102046c08f87010e0e1f3c3de8a4b1492498468d80a91001292eb428131037e07240788a4b059611162858f36815b2a6408f80830e0e0cbc38087090246046c22280ad01020b1c3e687cf0f7a508c0df81c914d6245428081fe94d7122409880f10f663b9c53545018d9a1b1c52485010ece0aba222d45f08892a9eaa78a9d080210245de4a9d953a0bea552c0452d1d2a663688a98954335642d547678ece1a3a54fc98f065626964d28a352b2228aa54ec413081e2e72339c67320212a6eae3919095335a14a6a8a99143b122c38487010d8e287254cc96508520cbca9493e129aa047c38087070f7a292eac7913f1496382c1848e5e952f415c1849158952b06141494a9392ca563a2a3d1ff0a8d2a4602482812d2a0eb40e58959152202846ee407f805e01fa548c06b032a135a547d139085105c614092d902e2389a546c3e707d20e3c2154a8b87ce3c4c1f44a898aca508a010c0210b550b6e17882db08512a1e85b8f8e950b582421549bf805a26fa50dc32b14352a0e209840d18590fc624e83f09503)) (q (ReplayFast.packedGroup 6 0x1cae39587af21d20b747ea47af85be0b8c7c4472ba2ee43641708fc085ff0bfc86c90b905b243a217fc2ff05be0b4489441718e0e05c4169c12905a519564058490858f15b42b58f9a82e31c1c0948655058e38e40b8465582520cbc47d86548b7f377425b85be8cab018cb4986548603077c44e42d385a604a4197889085a758ec64395f0858f535c4a541718caa04a61638129000e0b4c62c8171188a001c62584050b4a0c022f2c6d118990b4e2d38129800e05c41638c45189604a45bc82610806123c46588c7112e1c7c3958c5910160b4c43685e48e570b1c00381710e56311238fc007065e1c7c621472b800e2de40038c4b0806168c180c5fd18a90b1e383817102520b1c18086d10f5e3e043d98271000e26bc197872b155a064cb2886350c7e1904370876914ba0ae472947af84e20a7c909962127690c064278171249625bc094832f000e1ebc4ba42c78da205c49538979000e05c409489af065e28747c082c705921cac00a80170c7e190411b826d06020d6c1c5497982e2492c003896f025226bc1978a1d059625d69e0912092df1c1c0948171000e4a9c3d989af02911e060038c591896202c1978c430822124446588c712ae225cb338c512aaa311c614871f855223ec98b9261189d17966288c29188d17367d28cff07ea33920f6c48903d905c6383884f02e1140647d8f2a826700d409944d793ba1a3a165c2cb19fe10345cc42cb881e104c5c841718da204a40b884d7190e0cbc0038a6d1f022a2416544d78da25a120b8c96f0252001c4d7832f02e21c7c2f285010b9a0eb426b4501825225bc0b8871f0b4a14022f2cc4b18b2311c1fc95c28a0305c4094832f000e0b2c2f282710e5614047ec472b9f021ecc1638a2f00162aaa2f2c17112de04a438f450184e20eb496c962124ce18d454842cb98aa3134b1785d908f62f4a0b8c9790da205c40df832f278225bc09480070e5617941658781036a020c040811b0246001c4d7815903da226450888150f7a1402395c171037e25bc09480070bca0b2c39587819c721e02395c1b5037e020c040811b0246001c4d7815903da226450888150e9e1caca4b478182621ecc078850b2c5d1796003898682e325bc197800712ca05c44ba878082e325bc4c78007025201c408f89652a52508c2cb8171086a1794afc498f800e25bc4b28987865e1e024b7c70712dd25de6258b7907ee311a4b7c129000e26bc1f0c96f0eba2162094c129000e26bc4c3897682531c1c09484190742072440a83eb065e001c3e787bd28460f8415482c9047f0b3c11f49878b4e04a600389af025228742104129800e26bc4c3838d07420e8ca97898f0ede001c094498f8e02298a4c3ca1d085125de50e842291bb335c2fe8cce909f001c4d78a1c8f031e0467d8cc918aa338468a82ab0d3a261a3c0c5fd19be33fc62580cb19891c8e10287ea8257341c6648c5519c2342c0958d10896f1b8c25b4629972201f462543e1a7d2593a0b8cb931a0606145c9889519e5001e003866f05424abc026800f001a002c9638e390e02321c140832f0e0e588493d86d102e2116c7ec88fb14921fbc3db87ab2bf237745388a7325da0ee42cc859b151d05c638380071c72321caf880071c724b1cb10832f0cde0a84957800b02e249dc163868b14d105c63148007255e002c71c92c72c42003433782a1074205c41ca8707190e0f8438f4629800e4abc0058e390cde0a841d08e7b0e121c1c643828110ba1e7435c862886ab0d4c1aa4619a9263e6a003c6d1000d172626e8f90889b09d409242ffa2360b548bb41ed81161c8c40041e183c217220e8d0e71fa60b848d74007889a4dac00341ad8ba617645f040ad81b61e0410d4007889a19b40d6848b015a1c04383832f000e036c15a962124be12e4a7a800d27c21b1c9bc92a313ba18242bf87b70f5657e46ee8d5f0aa20bfc7cd83bf03da18641f5884f03a1224647d893485ff0bfc234846308de305a17fc2ff0562217e2338c088c3307b41f383eb0c3111360d680ad0e021c1c197800701b61b1c36689dd0899213e2e985fd192d1b0622f846d183118666318c8b05d62a0226bcf8111f63f621e9c09b09ad07b6b1d964321960c2c7fe41ad815a1c2438080070d8e1b340d6827103da4dac92f84b924f60ad409286c1001e4bdc2b58251254614941de41ed815a1c1c197800707a606b413886c7015a1c1c003812525ee0cd20d6c6cd015a1c243808707065e001c06d8619109e4dac536925f097249ec15a93791f020034007814927c2259495181ed14d606b42b585ab0a4a10dc3f787ab0d1e0efc2638aa8909f02b4383832f000e0f4c30c80ad0e0e001c06d927b02921c7e4b295c28c331b3436380ad000e036c21484210eb61d1430c936b24be12e493d83bd001e4bb4304463b930a0ef230cc0070e0e02b419787010d8e036c36684290eb6113615c93b106690f4e9f28335abe24954183958285ff34f469c8d3f281e34ea158c45f08da301a0f6d02f21b20c2489d41ad81b61b34384870101ca18ec1cd8d7482931b3436387090e0e1d6c42e87b70c1102b63848701000e036c091811b05621b1c366844d015a122c35989dd14b60ae430494850f6e4efa056c11f000e0524a2f80ad1c1e38141838dfe8293113436381ed0562046c09187090e020cbc003814905fe) (ReplayFast.packedGroup 6 0x2054625826101ea122c1978c43119e231c47f889702560614628876b02e61eac62993c50bc903d600380f703060b4c07b80070252312c0c18c4708b626bc07a8bd308c211ac6248c4509121eb41498c5907f220541674293883e052207ac0f7000e04a46258183188e0cbc621845b0b26313c1498c4508ba0fb4624929d254a26e44678c4d01ea314a149c9af02da1af42f98997256a314c1f5862d0ba2174c1498c4c83074de407b8007188e2de40c18c4b07ee0984094845b18aa4a7446788c7112e20540958bd308c231243d6846b188a0b3e3a787d10ba218b2095c007065e03dc62181290b26313c77a948b05d210c4adf40f781ee1694280800701ee04ac20e8cfb19fe13e46678409059e2fbc12e869d0b36581c67b42cf89160cbc0038cc50252116c4d7859302d633d40ee81db19f2339c47c82ce8a03001c19781290256107467d8cff101213e46678409198a116c66f82ab0a02226c494931719ea164c5f784651386339c4dc8cf88a031d5c457895707920dbc3bc416b84e2064c35982f70fd6046c0b5895289f3001c095841d19fe33ec1978cc501ee032c66f859b000e33ec4d7812908b613ac5f7825d083233fc404832f198a09c467b935d02ea33d491084ad24c113ae0c986bd0d4504ae383812a82cb0d2ca9d412b883a04a400384eb092a04ac2fe816482571074275849501ee09c4094832f000e04ac2fe848b0326335c22e8ced279e076c13c858505ee03e408d8d1927d113ae094874f01ee05d4138845b09d610649108e39077d13ae0b080070252107427584f90b9a17f227cc55117f2345415c825b081e202c34e87531fd113ae20e80f704e204a422d8007135e0cbc2c9816d0d7a48842e685fd199234546708d0b0d3a0aac139889f262d12de17495c4892b100420782fa883b169c07b412b8b2604a41978007025617f420083f5199504ae22d8cd708ba33b495289b9025503de38380f682ef10342fe41718bfa345207bc00702ee03dc4d781710596107467f4177a6f205dc00382cb01ee17f468a841d8d3a464a16dc5fd172905de07b8007135e05c640c83e102e21e745d287b3029105c63fd814882cb335c2358bf881ef03dc2158429000e26bc20e80f7000e05c467f869d172201f4214848b08560fac67d880904c648d467b876b033e05945f781610da233cc2bf85d923d505960038cfb04c633fc404812908b626bc0b281cd03ba076c67c8ce70f4a1b442c98cf312d633d20b2c26d0fd6056410e811b02c905c60b8859701ee10a40b8876b08560fac094817702c20ae42fe855082ef03dc21481710ed6122c21583eb000e20540b086d10b2605cc3d584f90bfa34546838d111a161a7427591e082e303dc2158429000e26bc20e817082cb0b6cb1082b5024a085c17b80f902ca05dc01342db819a034c10382db0fd5107640d94230916058453287690afd05c607b85aa829b205453240f781ee001c0b885a319f503de2cc814d24c205c419780070b462e5403e83eb19922e546868d0b04c203da0a6c599065e23ec0b8814d0f12107453893e8883b1c0440c841d02520ae42c98550883b377489189cd1e79053640c8171065e001ca94888d1bba1074664814d0da2171220ed47d0c7e22346ee9423096e273427f42ff84da035c0924293a836035c15a41718b320fac003879302e20bfc93082930c5233dc99e8cf485ff0fac3c98171000e0cbc25d88fb05262e443148cf704c6390c66f841b254e4fa2167c6d119e50a4e1f585fc835719b428a84b90f560034afc4171865e001c038817124c217f45c88cc519ee33d413180f7830a03dc0d5852b10a105c6a9480711032001c25d8ecd154a336c44685fd172233dc1318e431c52337c29d83130b7e15d20a6c48b059e0aac6704129800e05c4149814d02521a443c08b7905fe0b4e2d28c54829b001c0b882ff05a504a60a6800702e204a417f8c55151257c217fc00702e24d3462542938e0e05c4003829318b20fac0a681292be2195400381712ade312a149c293083e107400381710b5231546258c45188e19444658911029a04a449a84bb271e1684628429387d605340038171189604a45bc8261091e231c44b88bb0e3e0a4c62c8429101624d44368c510ed6163c3628a8b067631249318c5305fe330462a42ff800e05c46258261091e233c49695228527001c0b88b7907d60a4c169c5a318a90a4e00381712a1e312a0a6c707000e05c416982930236312c09489af065e0bfc62c880b22ea10141fc8c45188e1af424581930a022f4c48a894b04b6314c24a88cf125a053432aca8918a90bfe2d382d3800e05c45bc82ff18b21c1c16942ff852601c40038171189610444058655273221944638c51188e225c38f8c2885a7001c0b88c4b16f20a4c094917508060fdc6228a01188d0a4e0e483eb00e2001c0b88c4b16f20a4c44a81852a3631442ce8c54852705c40038c4b07d62de4130848f118e225c38f88bb18b210a4405829309164e640c0822d18a21dac3628a8b0676312421c879f0c1105c638382d30e0e213c04187af02e204a4003832f112217340c985011296321c17f93770c6a1b4425c489182e204a48ba484f825205c400387af059645d216bc84f05ba0b5c85c484f9f120b447ce47af8e0e0b4c40c817102520cbc71c82ff11f64ddc3ae944f1295))) (q (q (ReplayFast.packedGroup 6 0xcb2352cb1f1676104459846758642030a315c66f1be918660b986150ed9184e061833901fa0cb22e3c13d06bd14c622481e88a571cd4315872e8a2713a4289417d8cd24b320b4c17d02d113e68c98fc705c24372203c38522e904de08c813687db101c1f64401864a1afa1fdc9470ded0fd68ca837321b90fbe1f783fb173a0fd45cd43fb881a0fec69943d98dce073a1e3c6832c6d0d7642990d8866704f41ae433192ee100447f42db8e0e0ce2145c0071119096654d917c844f1b9c29840219c7200840ffc48d018726ac1984021818610ac214808d0246046cace95290e9e49240b085ab0ed6067c0ac8021074611ec23b8a850f7e07a4a6b85490ae90086214808d024649242d5819f0ed610ac0b0874f000e0ccc08d8619004255c419689fb022b4a7c29a40218b2e10a40cf876b0856023408f959d2a520084ac593ed2c2a07a430c8a8a818716643cd80c308b61d2420d8761011a168c00383330246046c08f959d2a5253541f5807107b227bc3e787bd0dae0ca41e391fd0d4a11f4309824103ba0fa419d81ff022a17f41138d971a8e366c64d84bd051643d2113cbf7101a1be4113822504c624fc5da852b17650456046800700e204546a289af1b424cec64c4115a6fe272c08a8dc283ff0b6c0ff826317ee17f467e41ff9a1a045467d40c38b321d2404680070666046ca9489ef018627c4b2640c3aa52023400383330e9227bc3cd841b0ec2048c08d959d29aa0fac4ba857903fe5a1406141ff808219d4a4984f9279e0d72061d529011a001c19989ef0b321d0c3b085a30246046c08f959d00e223cc6c881ff0dae1fc4194892f0ba2171c6af80c30ebe09622e3c73f0b8d07fe40987430ec227fc2bf87ab03fd25d63b086010da624bc3f889748ebf526c1c294c68e9302340038333023654a421089e92a5210843a4808d02c2567408d8123000e0ccc3af83bd29aa094ca49832d0f32113c5e049fb93e23c4404680070666046ca9494db1f2e18fc54595e08b7b16f42e0852093e30f1c6cf49ef97820c943d689fe91e7001c9a1821f0482076c2bf860717820ca42bc88f293d3058440984770f7a2f0411a832c93bf076c5e0475f90264bb4292823502e60cb43af844900312736a008cba93972f245e68baf24c64f9c71549c3a5da1f422ffc6e5000e233436485ff13ba0b0c34749b9a2ca0dc4846498f992217f46524953870a583a381c70321c915c62b8898f12a5215e31f92b910ad26be67d828b193125d64ba81ee9357001c19946a5ab5e0f442208158886f10dc35249a58f821edc4284997980a14d21ecc99f07b20f5c0ac89bb0659263e2859652862302fc188445d841a08140ac413d827a11724b0cbfb12c25922370c6e10d1d0fb65be83ed16fd1fb63fd87ed0f3922560ee898e8ef31de444a498f8bda27a24c3d08921c20dc48b04407880e3ad24bac2c30949258e4b1897492f331ac2fe8c7492ef333c5c6840d188925d65cf840d1a8525be17d869d2c951006203840117210fbe203840107de2e9a4b5c8130f39258e20384011761254e8218509237523fea908b7886df0dbc1c290d084b331c463a8b7b04b231aa413d1c1104e478247dcaa714de23e647c84112b6923e67328c9c913f0c4c4fc489b83de267c06d47af8fee073c711478d89161d842d846af8f1a1aba055c7af01551de634e87791b4922563bc8c9a9123204c42e488d8fea2302432c8130fa121462458a14909f46a482981f3214d209e28390548f0705842bf40f581ea25da1d8cb97081a315a1cfc39f17121e0c64d439f87620e7a3fac63f0c6e1aa23d9d529292212da3d7d3ef245103d607a8cdf07f62e42182c1db06090b6e16d8b908b8f33f43168d128a9b15342e34431886235ca19ec33d18821a745f24783882232f23c0c66d0a2a51ba3bcc69b0d2e327234ccc370d3230e238fc66b0f8216c436a46bd946e1ad60b0899e8d5f1e0c2d8873880b71b4c02d45b988da26aa24ec5d50b71016624e805888ab09ac22a42b197da11a415846a38d8e27ba32ac48d0d5d19460c986a28c53205c4e645ff9396001c46645e58d9a1b1c00388cd055d08fe154823e849f09ec127449f893e2b7206ec03901b90d0635a8340869b56a41a645c588262d722dfc383070a422a165c2cb183916a642188848b27209c75845858f2e50a218ec3bb063a0efa153c00d054d10c692c843089f3549c3fa44eb89f213aa2b8d1df20a6141c8df450188222f6227cca7d081a104c6d144eb993232ec2088b8685770aec2d544b7ab52258a244cca52a36324222ec14102b110c65d883f5175110765048a0f07da285a204c8190f39096e12d95fd2a2e1d54640432f947a0ef2182c0a706090b4e69482ab1ad50b3e7f891bf09be47aa149cff1034e429a0c1c9f102e505ae02394be82cb0eec23b835e8257102424a8cfe82530334069802681ef16ac2ad857081eb10341fa8b8e800f001c197812908b603dc62580f502560594245845b135e13ac0b58c4503b656f2095c0f5000e03dc625812908b60cbc5bc812b02cb2f4c230846b189231143638164825703dc0038c4b065e310c09485ff0b263154627812b188a11742018c49253a4f3c25b88c68257001c07b8c4b0bfe3154408826101ea122c4d7812b092e597c1f58c5907c21d842f1412b81ee001c0b08593189e) (ReplayFast.packedGroup 6 0x81410d824503ae0ccc20c835e840b0e3410286b306b12afe0ff845c957b133caef4ab983fe28e24e6ccab2c3a32e2298ca6d1355029e05385308dbb4dac39e425b88b6001c12d458b84e204964e68124870f1a7434d838684b71b7412d93490b151cf639e89cd81fa030a39ec2711dbd1b7612d873d2a361de436e8c9c84b732ec5f18c9919721a5c12d496d8bfa273244ec5791bea2aa22a7c66d1be9146e28d968486d751cc1b5436d8caa030a1b5c2871d6209c42a7896d11390c061b590d106da43920f1c1e306011b763129607125232044ab86dc8e9708443a5490f8c7e0b0ca088303121d135e36686c709ae05323b6d4ab0af256943b6899e82db0384023816c942b07fc2d88a1488eb11d47c94aad83fe060a4f7c1c900411da655685748c331afc061452387561862237c7690a45118e237846317ad1ce639c875b0a45209e16c91048ce72eacad344f989f219cc7f982df1f2119ce17182dd220910d621a867305be209a0a6c48b02991c6638c89d691f34fac1ae46ebaa9e23e2263c6eb098d17b62f689ee8fe70a1c3f949d3850a274a53ac8cd000e2bd2518c8cd000e28c2502c26d14091c5e14187168ec71f9c3b147ed8fda29d2056c26d0159234e14388d287c3036c1f045d5996e175465d44018802026255bc9390a552ad61ae950722b52ace7af82e120a92ac62328c48909f11bc1588463182d05e6200817282cf05e40b38026837b06f44274aad8436075c0ee855295571aec97b46c18d8233a254fc6bb2a764ec24cbc0bb18991b7e9fc86de813302640b94913932e1afa480c8172c251ff65ea8c4508ce31a22dfc5bf0ffa244a42fc2b11a6e217c66745e7902e179c4804a178172334238ec71d142e57e23fec30d060e40922dfd01121920c2c87243879b8e17f46d2435d86ba2a7c1c387fd20cd0e1e1bd837920e10d761ae85bf21c60e1c83247fb8fce1fea203c40721020dec1bf90e495534c8c1af4aa78f8a15d2552c8fb12f1101e840840721b92a7e1be837706fe4242526ca4d23812a766a3841117450d5e09e8356953701140278ff91f260b547d04a939ebe013c7f747218e1e1c82548c4dd23a526e684790e7071246c244dc703126d128e03084a28067479c85491eb20aa00cc8f041bd937206f2252c4a511352a3e32d8dcc9513425485484df1ef127c610489f0937307dc0fc900286d726e41c1836b20f92a1612e8624865f0cbc9ac8a6a9503161c9774a7f848608ec10b4441848211041f44a7d814a346a4cdc64f0aa50db61b690688207040c4cd4a79a88214aa539d1ef2386137c7fa4a718e06394c1b747e38fd21f8a537c13d0a4929b60d68ab094d73bc41de44a78fce129a484d2f11211131e263876686df0dbca5a4a698cc654d22cec59d0b3e10aa532d20525fe214224dc49b094246f2531c2ed251d29760f9905a94b30b847e84a518176043a525d31926c9164e1de85750b260cba51ec03720210dbe1b795e68ff71fbc3fb87fb03051c7635c871c94474fbc90286be942b185415747038e06254c883838720d11fe60b792b48e7f3d4c171901488ab103c5bb444b8582112a095c12b0e7d112e0c98455256905b610487f881e73f748ed91b909ba472204cc6c3089603cc292406780ce169c04c40678132001c46680670d9a1b1c3528547153d019e04c806702da11ec30292c080cf28543e786d10d9a1ef400388cd01321b1c35288150e0e3f6438081ff03061864524839907560054033969f2bf25064917954108f9285650a8007119a026436686c70d4a205438395c30a8e05d43a783b90aea1f440a292ec942b001c46680990d9a1b1c35287072b86151c38087071fb21eec00388cd01321b3436386a5102a166c2b4823d142a1862360c6c119de308a2e7c1e70b9d286e5ec80bb16611cfe6258c59080a3112352c9dd26f5192e9c78c948a3f028c32544d187b6347a113c13909e1026611385a3013108e63ba8657137d026654f8707000e08e43688099059642ec05e957c84732a7c113800709a2206c00388cd0d9e1b2428f862704721cfa04cc0990d4913462fc80e0849b1664268422794361c1c511876115c220643ce82270a66065c7d782390492090424587010c12112c12680c2829305243a187ec94472a7c1f682278e0e286ca528a1b000e23340a44107a43e089c08384d4943f31542fe8c4a8df31be45ed80b91665092e2cc824b1ab92876a2a8a7f26d1286e54f85ab185225924bfd2c71f01086611d897f0431285e0528158942b09fc1cd83b8941f207c3db86150bc927ee5078a1513f62ee250ac40b0806368a507c2fb1a8a10445d049fb880a2f3a4f8c1670402002401349ef8a9e53924f4c55b0ab20efc11049cb98964d3462a49af8ad257020b2c165077d1d2e6f595ac8e771cec3a582ae935732946488bdb1946175431645c595c20fb204cc099081a17124bbd15d21b60dcc8c04975876e529c1df43ed87de0fb4a194947997632642028c7487a74814161819f07a60bc22e6c5cd190924fe06188ff81fa113239acf970e690fd61fa915e91e7179419c48538582030a24ac8531ead04ae24a812b199d214e81a82e120151bbe3779225021254023afc0ed26111d2617682ae8e7f25944ee83e68e6b30a426794e10d120f9a397cdf52b4a0cb237cc0bf017a2ca235fc6ef0212)) (q (ReplayFast.packedGroup 6 0x118e231880d21a9118e65c880719750d061a08844866f001c534833682f3111c0bc440392c632445c0840318d90cde00387f51182008c060811f000e0cdc35695290f0a4ca40ff85730afe1eac14e445d8b8a23ea229c57f0a410cde08d93290a6d0636011836106ba456c6e086032835039e0468c75165e099c633807101ce316c0768113031a0674638892b1a46168417d40e798ea2cbc038845301ce0cdc635445398ea2cbc133807118ee2034ab2883518de4fbc494891111c202346338071097613949c7896f0b4231c2073c0af011a31d4597807101ce565c6358c45008220449a68c5f017a116c5ea95ab18d9039e63a8007165e099c633845305f6202441a940b18de24ac371819d01ce044a229c007165e168463888fd18de1b8c0c680e781ce14da19bc3371082043a0c6c18d0c1612141338113107e20f40ce8911105224ac3ac81cd0c3e14ec2e885b3245e31ca14cc03505310d261ba8348846f321c71c92af001a2f0411b848d0e0e1b9400580db05721eb43b18fd8846f0ce495392af001a2f041c7866f0986090c12082370f5a37d41d48e39004658ac19084a710ca2a34214444f801e005c044443793860ef21edc5870ecd0ed67fb804f1ec10b261eb82c88717192c63e438790da32ca09bc023026d03ee4b085510bf603ea1b6c0db02cd0d8e3ef953286a3199c25c432f84da0ad410b42c58f8e1ef4365818285633fd48f784dd23ad09de26e904684e300741a88bc082e305c467f40fb81f609c460d845f184909c6233846d1aed096e15886b308ca217a122c33307d108164d0832c83db185426a41e9aca24b1451741cb8baa2f9a0dbd4dd091106ce1e1882083631de41c3896c8327191431e86a8822b045451141918a52113c50e418f8f2248f20a1c437028505d63fe846315622f4a0a1d2d710bd045e1db915b022d04f633786d4822f151c4bc40fb99ea2fcc2308cea81f3036c072886481e3006c3a3830b13e9029e2df81bd0e062fa2041c32913e500ce3fd8594804700cc08f802302de225401981ff0236008c041859b034616942d381b5100216bc44c8087003e25ec5138a2b04ee121c5188a13146a20343ab86db0d2e1e9490e4083806606cc0118271023607fc0ac80c3109e2262019c0230b160334069827102de166c0198083050226544ac82a32d2a1ac431c8769040e0db2041c5a70046162c06680d304e205bc2cd8033000e020c0e589590322191415e89b68107162c08c8033015e008c0b780f10b3606dc2b1845d041e0774041874f14d5020e011816f0b16046401980af01e206dc22e820f015a158c0ee81b70b1604642d3802301ae09c40b7859b0846030c16095df122612cc26786410409008e053811f004502068d58a5921c9008e2d380070d5a008c0c9848b014e1fac06184530b3600cc04086331fb1020604080230186064c053848b0fd60464138859b07b600cc7ec84d50b8218fca0884490605020601180c30326029c24587eb0232166c16095cd2bbe17040c9966b146e11241f44023814e047c011402589b64272011c02301b6029c1388007004a05d40408989258a5274ae68083009249441518941077218e404f8aa8810752741da83bf0ea22272040c081258e029a040c1b704e2029c01980af004a05d407883db000e59942cd80230232030c3f58fd90b821d3c1de832f027a11242f581e8804b169c01980070d5a094407c4023814e047c012802302ea00cc00385a70d5a03e2011c59b0066029c05780fb1c7203c404195d9022e020401280231c72029c08b808304e206d44008abd1471008e23e87cf0f9a07b42ba93590046266a07dc025014e001c2cd823d0b4e03ec140866f13121db207dc02501f64b640c792c5014e001c3a78ac1131215e40b240fb800e009411e85a7090200cc07cc5472b8500960e081c90066029c057802501f20e8407880a7036e1faa07cc033014e02bc138829f01e21f3c3e68575036e088432a83db27c20e2a012c2710b36001c01983eb014e090c12285a50b4e1204b4a8251074a030c12d80252c56271407c4025a956573401240f9862a021c4dd809d048609c4019962b01aa15d40138143058a0ca44d640a78e7a029c06d81b1049203e407d885b02364b620d8cc150106029c0df873d255e1bcc60a8083255e029c06d808103da06fc2d3873d000e07fc40080db018606c41ae88a90f8252141b141b18d5a25bc42f91aa814f06c4053811b06d707fc40041b18e7a12c405381b106d9078e1c0942e814f0ad471c873d11660ad404182450486090413880c3062a021c0f1891514221d3c450836b02821f243df80a702020f74537436b82ea166c01988a106d615d255ec175048a090c13880c3062a021c0f18a110e9e2b0a459c2b508fa030c0f1884f862a021a36ec77f0e8e0c244fa446599ce11945f745c18c660cb435f91fc865f15d453585c1065d050e0b08100810b050c04246b3909e217a259c2c128222af2042c0a90b8202121acc16f06b21594a6f40338d66047c35996850d6612cc0198083054500ce2ab856d0d66169c2b2808301021b742b58271023607fc01983bf116607b40b08ac38d7a0eec1df87c714dd00ce00380c10a2a16144b780328d674dac3594ac1850a0a1c06d88b307151ace13886dd2c420d662b681ca843707fc0ac42058b5e) (q (ReplayFast.packedGroup 6 0x60c35d828527ee59ac04f80d30f5a09e40cc88650b5511fea2f881f0e360c9454f418388fe19ac3a187c10f6e37d4a2f80230d760a140c18aa088ff0c940614403880642ec50084308637225c18d43d98cda02cc1ec444b8b1643820f8c50503e1109e01780391ef1105620a91050cb243ba20ac65b0cc24702204d435278d0eae40b857f0c4d0e5e01f811f2d150dbe334813a86b31f1c3de847b08ee0ce4508857314c50d063418283068109de383824b866e0ce2124c36522e107867af827720a9069654b910683031d0c12540f981f216aa0b6d03303ea421207cc8e711a630a206fc6330d7e4f0c2e040a181424f4407040a18ada0ce40ff82090402233405080d102ce01a42b48211279a094c0339321008e27c40b7855b0d921b3c07c85ab0f36037a07cc1990065037e2b68fd881434c8402380df02de49740508569119a156c4eb81e103fe05b4124818129ee05ec1048211040215bc2b692c7015e4f3c3f1809b100606942bc94ab14e203e423f8599251e3f6207cd3cf02de05ec2b7856d0ad203dc07c84830cc60cd20d2c5690ade1f8c25393cf049205bc0bd86cd102a1f4411381a506de0d6407b897308120f543474359a79e15a42b787e302f62054113816f0ab611fc2cc84271a6a45d489f890b085e457a15fc63524ed0a962808be685430ce406186e5065908f69b489a1042d07a633786550541077e011800700b24d3427589cc80b3008c003805916fd074e30995712cd5062e08c87eb03be263209cc397027106260ff83aa8263008c1eb8428821b184c0b0842a818b06f40bb40bd806a0c2406240b38d721cf203ac3952495016664d8c991926098c2fd40038006169463a40038c0a01640f581a3047a000c425887518da174c09882a50aae15ac884878723e1016602c85a705f5016611e80b3025e07ac0d18003108e240c02c853d0a8901666368023165e174c11e8a0b140e01d402c40b38a7648246394075831608c4404812f03d6068c001884d129e211c133861f12560674494895700ea12bc40e80b3021a137c261877680eb15ec0c0861f1252255c47084e109c61a540388e1d0a4e1fe202cc755101208f4097853b03d6068c0018849116e211c6368023165e099c2e9861f1256067449388f11252255c48889310c16282c5038583098248246398189188a02f4907850f022201d402c4189895e136440e877d01d2074c20a8866826307ac0d1823d0006212c43a884718da008c59785a518ea099c2e9861f125224440b7826b031204c42ac850d238904c6098859b18e2169c17d81eb0346000c4258875108e4a3443d816f04d6008c5048575238e14ec3c387592b3643c46338a4f0cf644bc8b583cf2cfa112c0f441898b3631c42d382fb0eaa008c59782670c3e24a44ab89111416281c257933f057e06242ba42bf901231c43948777253613641f5938f18ce5944256921921ed08f66368023165e169463a82670ba6187c4948957122205bc2d3859b047a0bec63887290ace15ac40487772536425c26c84df07d642849c78f7d095a319a11ec5a5047a0fac4bc423d857e31b40118b2f0b4a31d42d382fb1a4624a4488859b18e21d5440485d3047a01c49078c44847b05bc13587f92ca208f496281810b0612ec4f186ad0c8a019a15fcc6d00462cbc2d28c750b4e0bec691892912ae244447088090ba6166c638816f04d612ac152856520da42bc15f90870eea139c856807128da0d6215fc75507d607243be8f7d0d2613746b78073271e4284437863310f60afc83a450d82de31b42e9850d0ace15ac84b450d8e5214ec6368023165e099c2e9861f124e23c44948957034607ac5058a07000604bc42389030e86482417d8c73101214f42a287770d261a5449984ed0a1914f629e859b18e1062629d85810afa08c40c4818b09b6330caa445d38ba631cc4c9847918d631144d18c688e0b274428f42c98fde1f9c11f82c8881f202c2078fe8892f01f4130880f0d3653f424b420b9fce0b748c341a581ca1f42009c7050cc6001c46681a505da004c355413982720a1c0118713041637023bcd24707022adc46c476d80c2011404447698cca52f23b1c1f700051d4632f802f06fe0b7414d4749805a0e243a3c2e120751cf633685150da90d06383866306824b7215bc76112d504de108813729f5022e20d82b681130224011808a8d6319a4a9a468583ea000a32ac823077108de006823689a30cbc0bb4237846e4f820e1c1c324b90d1e08d8684837702a4523411d807e547c153811d068d06be4f68211037606bc268464b830607b2322c0692ced18fe64485fd191918f621595730851175600392d5011a019a241cccd19a6335459e8ccf0906184407781d528b9171603c8b328b67233400780171e0a269a1b6c6670275087610e81d906d916be3fb87ff0e3e1f8a14cc03529020a622cac65f06fe51222c5c309228114a6235846902ed13561339206840b090c0ed8204898700ec32e888a8967205433287b70d8e1bfc40f87488917010cacb424584f209120d0c31303411216011833882ef05dc5b685a517f22fbc5e985fd081e2ff4242817789162fe45e9817717dd12c65259564892f103424b448b8916165c5fa886d17dd122e2d18bfc84bf097c03c880b082259b49a844878d3601f47f944858b4e2db2232c08d1ebd) (ReplayFast.packedGroup 6 0x40f217cca5d235d0b5e08a80c2831f04bc0c742c58e224c1215dc5fd08e509c69f780c283cb09943ab840e8387410c0f9919c81ab07dc0f9905c80cb493408f81c280a3019402883a1071e0ea471c80d5190e079464383a7074201949638e3901aa4abc00582711eb207fc19c87070e021c242bf80c303fe1fbc47186bf13ca3f62142c1ff0afd09c60ff800702c20cbc30988e304e21e0c7ac4271800e0a140bb41e59f723f6c7fa8fd11f6210bc4a192930691019603283a1074e4b1c41d4065a58e0e8406a81e5190e01c4337838f05024b5c03287072be23f640ff87090e02030c36080df0b1a18242bf85b101ca15c43468cf080cb0e8433780d503ca321c03886d50d722234a5595a50c26019448d41e58da2321c337833902c20a041c783a1258e035496b92af001a002c03883a90c26030c138853514464fbc35c890f01be0abc9fe854b03c909c606188ff02c249ec01192d704e2106c48786cb05760aba138c023085209c44e49458850b184c1e395832be20c2cabe427183fe001c0b08613059a238c22994aa80a30e9ca9f8e39255e0144544424d8cd2014425c4025804a3de211bc0190c2500b62139069005a3e42002d453000a01fa0f4c7cd08fd06be0ff81ae83cb1d94af941518c820542032c0651481077e19b808c8033001c00c41d3841207fc33b41b785060f4a0d0c283140906360288a9a820f1b9c083418b850629920c1c6cf0bfd0566136897c82a318e42a64141902a283a091c66b1349045e37c8177132e2cb207dd1050b9243d206ac237255d00ce01184208033060c0ac80c3064a054400c80330c5603549648023085610a401080fb0c7a0d2c23b863b056903ee0118d91253e073c07d81de81ab4b2401986bb118200640618321004616ac614896500b306c48c94033803205440618321064a12340c18023050a4e8c36985ab058a048c614803303d2045a019c0c30642008c9d180190b56048c614803300b20c943b384cd07b6131c3208601050a123436982c50d7606640a8818301321f9406a800f028209c4957818d154903561af85ef05f2112406a84b50fa5048e01193a3003216ac061832100b20c9401987670b1e131c1ed8601050a123436982c50d7606640ac8d91085210aca08834b06c2074c1c8929f01f624da019c2850d76008c9d186d3033200642d5818301ca274c2a5872700660d3c21440338046030c00c8321274616ac61489650306056424680fd0c021b4c4e9854b050a039435d81990e4e048c2bb850300661d3404492ab008a28fa091c0232cd6048428e80d506a616dc2ba40338046030c00c8321274616ac61489650da6274c2a5828501ca18042468325058a01640c186bb056a58842e5803302463ed426985210016321c2b6818d1485048e0e785152b850166356801982a2030c192848d02b2060c01186bb05d20a14409818b00324e8c36989c71b22211444881730d021e7c3d6969901f601649a68be3197210ec64640198316030c190832501fa12340c180230d76153c31594ab1182068400c89132d320adc435896b1df617ac43295c308ee0fb200cc2b71026451c01181b702465674a6d80192b1e295c22483b708b906de3f68fd88343060c0c586bb11820adc409914712d6153c061848d00464a7c5e080150e0a048c3d78fd8831705440618321064a12340ac83eb0f321e6c3c487ad0f7659ac94f818b0a9e2a8c2b881b683172f0400a929f0da612940e7824c82a3030c1908325091a05640c18151031659ac94f8bc1001a007495781e5102606843dd87bd05ae1e6c4b8963b1f2a07e40bb86b3061a106c54384370a125aac36042d78306030c2468325064205440f281a10f7a062c5e0800d255e056401186bb1f0223049d18a691b225a6407d82d726350796061818b178200349578151064207943568f8083cb079406181590316008c6c8848d064a0c8494f81cf01f62f0400692af003a00540a88183050a10a421586ad2c761ef43e783a3071a267c35e89db0d8a1d942a78d5c83cb030c0c5966b02a223fa0c5c15101860c8419280fd091a060c01187ad0342062c40b93a314c618ac7c08429085618f41a58477077a2614226418b8306030c2468325064205443d6818b03431aec14285730f323e04337889083171ab401180c302a2062c15a863d06423e04953957312ca588a0c5c0c305f21eb40a88321064a12340c180230d760a1496381a103ca1fac52b8449031625fc214842b07d228dc31d418b8cc6230435380d5031507960a880c30642008c35685ab12fe067c21441a18ae61e644bf415181860c9424680230d7654a4091959d17821eb40a887cf0f8e295c4cf8aa3068e091c0d089c082a3008c06195291782567471c812313de0cdc190832501fa12340ac818302a2493c2568347048e4ac4044804507be13040f28221154d130615b896687bf205c1d583df03c912b60c18e390046030ca948bc113de056424681232b3a054492783370642112422e912082a30a140a883b70892094a241c57324b50c162fb85aa83331fec3ad85aa82b31aec136815927ca0c149d8934308f215a495041598c0a120c07e802328be4c8413686bb03321ef452b8159033e16ac19289fe890703f4011945f04da1aec302819914ae11e40ac8bc10e0a1644192899e833303f4011932104da))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac2a588f700cd004e025803b00261a0499a405f86fa069c0ab404b80ee06ec0d78ed71e7e012c0098e6f00be393418b886f1206150c059404b802619c4933804a80773c6400980b300c63c1c01d854301fd00ee26c890511be00ec0098e8729d63cfa025c04b01ff017c726404b8026012c059c5591e65012e009856700ee150c483891d0956387c306860b009659fc79c409b861a0e0ca304077802615ac78340638ad6004a02fc56f0025017602f805d03a500ee308860f0989004e031801300763d1470f8f251e0e197403b4063802600ec7a28e1f1e4a018c2b28f3880c718343058509013613ba009c03b1e8a183c30586b91c3e018c783866d016614543c081ab055a12e440a8ded1cde002c0068011002657e468d8f3f0bd61b8c17084e7155a43b4658406382b23cfc07f8f390f761f143e780db1dda1ae426c8f19034221d418c84df1cde37b433790b300c615fa0d7c9ef1bd9068641285410aaa3cca0acc6b901fe3ce428b8707118103fe306860b2d36142c800409b91d6209448f85410bba3ccc0fa85611c9901de28384bf09dd012e70f8f390a163c1a01dc07701fe00ec28c926f26d63c1c79f811f034100ee9b58f251e0e012c75284f311d6247c41288ed10f23d142a08f3302b23ce43e7855d1dda393401d894d01350566306860b0a0a176a07fc33900ef4dac03b809ba58e39ba03bcf070e0e3cfc0258ea5000e3d1401e807701363c9427988ed243621e446a894d07e63bb476b830f035e3ce40f88e4c8137001c79e851904de038203bc70100963a9400386110c1a183c305807716c62d145b28b67060e3bb418785490136533c2ba407780963a9406187071e7e02bc11987d90c1601dc9c285c1060e0b7c62a40778c22182c64c8d9505c214d41cb8dec809702bc7a282330fb2182c00c809f009603fc03b86f11e0e1c1ca33865d1e7e3a1c96386791cde00f416a85c71672170464c40779e8a02bc00c80ff02b2027c02586bb1e0e4bdc03b83970a3237b446081bb89be3cfa0acc7e10c2208ac11987d90c162d8c9368dbc81ff4f9400c80af0fc21844306822b04661f640dd81590a3214d407f8b6124da36e20ddc6f10032027c0258f070e0e519c32e8f3f1d0e4b1c33c8e6f007a0b542e38ed713de068626f8dec82b34c841de40ffacd61ed400c93590bd24c32052c0a50375024e07f81592d4101062498cfa803f008c0d095292b3a047c19b801f04da0fac0208e392d0a024c21a86b922c6094c9a14093866e008c201404187d601040d083371c7207fa020c1a100460104003839f0d3623ec1b0811f066e042c0f5806129225a1c0228019082a41548ab8093220901060d083eb00460fbc3b087b3008217c4022800b2a52047c2e4963d0c060a7445296988b93008c3b087b300860cdc0ff43ef83421724011896507de007c19b83eb138e21622e4c023034225941f7800707d6006471c93cf0b91172e34588588b9315e43a2847b12e916ce44686dc83430684286c26d024906869638f9f019a034c08c801f0046068455f82f108f60fba0d0c3eb019a034c06b811904da001c2d992150d0614340d089850b921da41df45c98046214c1f745b3a6d616cc06680d70232068431a868d246e3f622d9c06d1fb1057e135802302be16ca2e3c7750d3e0fca2bdc57b0ae117061329654874f09941d343d187a212d2223c015088e04122dbd10903ea41aa1b9d3a306710dc6506837321560dc48b8437386e626ca2d8d3a327a1164664e85fd1975163e492858f0b221dd470c96348b23441c1848e1922b1163e88283091c32455a0ffc1ff2241162e71c89ef224238e40ffc1ff05a20b7c89a41ff904e42f20aac1ff02a9120e0ff8482869f07fc1a7458383fe171a1a0c1ff068106060ff818086b307fc1ac43ab83fe0eaa09bc1ff026d06ee0ff81ba8a3f07fc28f457f83fe192a122c1ff048912ce0ff84b2802707fc009417983fe05e20f6c1ff03d9020e0ff808286af07fc1ab452383fe148a2bec1ff144110060ff84008af707fc38e409983fe02622b9c1ff14c5158e0ff8a6e844f07fc113414183fe0502107c1ff041d0cce0ff833282b307fc0ac454d83fe1e0a2a5c1ff113d14f60ff871e8a7307fc4cf452783fe1ad2292c1ff0d5d14860ff8a668a1f07fc391450d83fe1c5a280c1ff0c2d13c60ff8a32834307fc0d0448183fe1202273c1ff1491138e0ff89e489c307fc4fc44d383fe2752266c1ff0f31131e0ff884480d307fc03444c383fe1c62260c1ff133912d60ff87ea895b07fc318405b83fe016a004c1ff001112960ff8614891b07fc304447f83fe178a239c1ff0a71114e0ff85e0889b07fc2d8444983fe158a21dc1ff0a49109e0ff84f0873707fc1cd439983fe0e6217bc1ff05ed0bb60ff82ec84ff07fc13f413f83fe04fa129c1ff04a5091e0ff824683df07fc0f7413583fe04d20b9c1ff02e5103e19488da87bf0104a4843db83fe27da0c5d3fd03150f4e16180c2878f07fc2b94363aabe1a5c1b1411d83fe04721dec01901c10ee61de805107710ede15c8a1c87530d8414f835c80cb07fc03243a78d3a103a1d0c051254d0e4645e8982871f069c34243538b0e5a9a0aac24303ba05521a7c66b0bea14e21a5c32d0d7e367a1a4c05124950d1e03d807d16490cbe003802317110be617c81f703ea) (ReplayFast.packedGroup 6 0x456a0d5c3470b8a2e020c6c3c702b70bb435540d981b223ea06ec0cd05e22afa06acff1152247aa04dd0a7232247947f891eb047247b204ac4dd215100469b585650cda12e40058011012a1ef43e381ed0b1a12342bc8a14812b063433684b9001a0ab42b6968523f20cac2ab856b012a06ac0e8809b0cbe0e14b4e8e7d12a240ec43c83191ea20b84802409ba1560354097838302b6212c43a81f504f6037404d85ad2bf22aea13dcf6505c2417a0fac383284e2514186905e83a315ac156856d06565a140c68557012a06ac846812f03a240fc8d98fd703ea196c17087031d3d074619582ad00721cacb1d92050c660b1c2cd8599085506ae88390e523f206ac8378657066506ae73e86572209025610f84a10cda12e400682ad23f20ed40d5901321ce41b4887910d1c0e07cc097870f0cae211c03e8903247a15142d685772bf218cc87e90c1012a13b413d41ab8356254c4dc41aba3f206ac0e8903b236106ae0d590ab23ea41740978a8e835747e432f8299025e06ac6e6884b20b621d46b74299a3f21d1c85641aba4861d2417c418d8aae47942ab90510cda12e400682ad0ada5a1419585570ad6063428491e7035644048f48fef214a477432d82e103ea0e24b4486b909fe3a7c43b88750b5a5064096884d1242230c8b7838f231e0a6416a830d05750a661c6847c8357155c33684b9001a477435c84ff035653920c6c32b0aae479c2ab856b23d206342ab856d053201f40fa90a4853315b410f81eb0cae0d342b582ad0aae5a148fc82c50cda12e400687bd29ca57e485291dd07120a6474f8309025a454c70c916e869b155c1569100858b0b84171910b20d616dc23a90df240a4a0c1e090d306ea0b120c6c66d09720034b42832b0ada155c156856b1ef63e4c7fd81f50712196c03e821f0f7a5394afc8fed069a26440c6434d9d3e0a6409683091f7638647d94333805a41a473e90e484f709ec6a0432b8cce1a041a886ab00161664a25424986fe092216dc14d0d4610a2148c87b251a0e4c9d442878e0e0d6210cc243043106863e387bd09c207c41ee83290a71064e00c82da806f1c240314031806e00c401e8f52829300642df41278a3221cc4c284b481a319cc195404787d6011c00f8007119a0344093847f0ec20fb2093c3eb008e007c00388cd0291034623d870707c1007e00f804707d60ce413680d108f211ec0d083370186064c3fa812707da02ac91680fd0f0a0874199819708ba239c1b689690c6616ca0d0c47b008e1d0c1f580d9856e0fb2068c04707d6034400f888c81a31d0c4b58605094d007e9e886d30d961b44023874307d6006400f8891265204ec309401f803e011c1f58283050e036c570847b0839011e1f58965008e23ec303847b01b202b410e834d01a25852023c3bd0c0a0a44466896507d6030c19c80ad102a1b940b9814d03420b0c023917e815b02b42534207840e034c06682f10969065e287819702510a464b283eb02b20a441dec47b11f50a4630284a7042a0876005801510a612da10ac26d279a036c094821d043d06a640a87ab25ca02b40b9419f8dca2054237814c80fb067c1488bdb00fa30c43aa800716560e9c611419f85221dbc5ed8699186e067c03e8c310eaa294c4af88d11846067c24c81a9077a2caa0cfcc230df60a4203ec291184601f4208821516e101f6148807d186a55bc611407d8522308c2cf8b7100fa001c12f8b2a80fb167c1488c370d2e308c5b8841107a6304c3b5819f0ede2f6c356807d092e0aa46148a03151600843608fd487a70a441e98b7100462cac5ed84930b3e30d21e9c2910eae0ffc1e98c370d2e294c4af88d10352308a1e9c29107a6202c61143d38522001c59592330d3a2f6a1dec02316e10a461488b71077a308c2fe840d17b50ef661c85a3186908562d08c390b3e0fe42028c351826302c3b582150d824d321a7c6e90dda0c5404389ea8663008c187c42b08421d8429c42fd9a264d3467e42bb8576177a16bc38d0fad01fe32f807e85ab46b48d390e5007300e41c4903a84df0df4530425384ce1d7c6914233813e4f2a0b6c16d232108ae33282ed0d5107c611f927683a70c8c17e41af87ba1a2c1668017087506861e983e682b31edc3e080ad02e61f3406d88a9018502b605687cd0f9615bc10f40ad8ade06bc3fb80230cd605640d08df50f6e1f043a180ad0377184c04180c2815b1f340d7811f0f9602b4011866b02b206846fa87f70f6e1f043a185730186184c160920512ca27820d7c1590671068606b93d082b31f3406d87c10f6e1c542f2823f0cd61b1c2b5874f13ba1f3436880070f961d0c2b7821f11ae108c0334157862a021c329412b88420b0c30940ff8f6e1f0425985728027004c90e40b38f861ee40b940ab8662169c0954083810610a203bc86b0a95018e380806304e2018c0558007119a1ae43de857d09fa29f400a84e10541019625c806680c71b3400388cd0d7214e43ad87bd155a15f43e792050a4624242978063180a0a82031c7cf0f7a1b3400388cd0d7214e43ad8aad0afa148c484941905ad012e5a28023172900ee00388cd00761cdc3db834e80774dac3688707007601940258aaf0d46030a025c04b0e02030c023c7ef000e3c1407087bd050a0ae4b358101065a011c447404b8e0e00ec38084cc8077001c4eb87011032)) (q (ReplayFast.packedGroup 6 0x7fc19c89ef01b2019419c80232922011408f80612c7a0f7ca9480c3062a021c4f7805b023621ac054411b804616ac2ba95510b0e1bd2032c3390046524402280612c7a0f7c4f78e3900b652ac06c92b904f6162429c8064816b0ce4011805b003202d408f83df2b3a54a408d80c313de38e42c281f1056e16142d580eb154a239c19183be83e30f7c18a80871c72215c95c86350c8222440b28aa4816b0ce401189ef0c26260c2d580eb18524b3c02c40a5816a0cac0524175a10a43841c4919881f3120499487850a71027e35d92f714ae0daa032c35d077e25bc47d919280b7016c3e58aa32791016e03289ef0f821edc11581630f9a05643e5806500b619ac2b580f9018654a4046855f0e9e006408d86bf0e5e0cb41a5829d013e0d3c0ff9551283205d207cc48500cb016c38386d103e207243e580650ab237ec12c405b881e1f043db805b08e603e20f8c007011903e63db80610f8213840f8823f0f9a1f2c3358333000e008c2d78083265a03e2199c0610f6e1f04270823f0f9a036c335808d26ea23cc323871b14b509662b785670b165a143a1874f02b21f3412c808d054e58440e281b5037a15ec03e42598046047c4b38d3504b226aa195c58500060efc450832388b6163c4e540a5800e03ac08b892480cb1b340328d1b0c321ae4366806509fe1eac68d8bc10646019c2b2831a80cb001c00680a500c90c8e0f3836b02124f4c17884568637001c17dc7ab0dc6355413884f7102a05cc466873b0d125a9429b4271902a018c3e84249936a092413890168397285c5a540b5816a169465d40eb839602d465d932117ce205c18d8c9d08d6118417d8c8f0f5a03ac7b6431b88b6072e05c80b51976072c1b98ca88397327405c8cbd016a32ec9908be726aa233c42185a517164b2459d8a5514a102e605a8cbb01724c845f340b981723162075c0b50bee32ea05cc00703d603ac0708b3b017202d465d85a51716023452a8f5e81d703ac05acc590646186c18d8cbd016a2f9c12e832b0ba217640e58ca926b617ec656432b8c360c6c2318cbd016a2f9c12e832b12621882195c8d129e63272191c0b517ce323c62c8467269a327218dc0b517ce31643688ca90bb2266464e42ad864a0c0c3d48172816b327415680b505f63164234934c855b186c1f5859081d716c465d407380e603ac9a841ab97262ec40d58bc5055a4c8403e94f31196255c2d18597178e2efc85d8424855b2e4c5d88bc3055a01f418cc46d26990ab65e18bb103562f14023966e84f30d543d84261811258820d5c707000e06ac0468b8104c22f0c2d18bc70d3a3fca130cbb1080617f2119c7010e0e23a42464131837a087c2df8176814f087c053404f8cda51bc15681310e0e08cc27c92370972497c008856b0aae0ac407d81e123a200e40278095812a4272119c261046619b425c800b246e497ca3781310e0209e43f782850413087c104427981861c243838007091a238c15086bf048629fc27184570d8224d2130c2330cda12e4007800d055a497c09886f114ea1c2435d93e117821eb40cf89fd08461d3c2b28436846719b425c800d02621bc453a87090e021ef424682330d762f04428875b08ee108a119c66d0972002c09887bd091a238c22d83eb055a51bc383856527d2001c150848904764eca098c339136219b4ad2854f0c265a14119802329560394643856d090613e42b584cd10c604c429c4233867226c42bc83d90046321c6538c4d1922327c5c086d904c208cc9b581488467116c573418d836a0714191836b04f2268431b86c30319023e3a7817b08f60ee202ec03f04663a3402e808e860b036455142f9a25a293c8db42f3863620f2138c369201100d63a08738806300c401e80352085040e3ae86a10dc100c651e90ee805700c41798f8b0056403a054c813138e05ca013c103004e02a490f40378a3200dc28c94ab1bee09c46fb85192baa54b42968abf0a72573447742f18d7200dc36a40a98152086a104c1bd00f906064098180826b008c0038c5516f2316462b826306c5027e4a585570ada15ac28d878126d638e444d408f81b6023c04f820104121fcc0138643064604d216ac7310f0d08d6340952c829b19a4989404380860184044405b8736016a083c6830e0e58da078c7010299036630082d50f761f1416381070f9e1f2c01180d90a9a05842b28007003e00644b291470eba03d406180fd01be0cb411a82cd2b9a03c216ac2d5050a1eec3e282c70046001c13d876b06090b563dd87c5058e008c00381070f9e1f2c2e886d7130656940b0866f0ad20d7417d8a9d105617dc4fd42c7800e198cad2818c853318043e287bb05da198c35583c70dfe5692083c7c50f760a64083815b8cc6056a083c7c50f761594ac795c3094a536c3008106858b563ca6d95c2820f0b14a5582990f9e1f2c083866d0cde563cae1947f28fa15dc2b489af06ba0bec8ca919322fa463c86e8a3f0d3a12bc81d41078af252ac3e780db2b4a1b5414286b914be041a162c7cf01b61f143dd86cd0d8e0b143718aad0aca563cae184e7099651f2162c48d0ff60e642b2958e8577244c1908a2285330a6430087bb0f9e036c3e583c707221bfc2bc42998f9625ac2b295c31df6563a071c0e313a22ae213dc7610a7a0ada0fad0b107760bea0f6c51924dd07461b083711c26) (q (ReplayFast.packedGroup 6 0x1ee2e885d9035a028c03d8b6b000e2ca4281811701c2001c03c846480f72dac13187ab0a062f9404695651262234403d88130e8624bc22d82c701621e741f595ef17b102c61318be52aca01ec2cc8bdf030a24a448887530fee0c7ca8484bb2d322f72046c50316522dac03c808d01c2045c7af40a38bb2008c59482670b4e028c5f2956500f724ac49e807a8147008c28181170ba206b42ec8b290b4e03ac4048267081218940518231125214ec2a48911280a2f7a051cdfb05f6242203dc33d0dee2f92039c5eb02ee315412e85d118a601cc59680070046315c3008c4d0c4624c44688c4b0c5a303c1f580ab059603d42da8c4880e7042c0bb8c550c02045c0398811189501ce62a8601189a09742e88621124e24ac478819d02224e040768c4f1886144c29a4051814205ec10882130402506c10a84c3033600ca020c419083e0fac2d2802300a2287c0a1804100e62d145a38a7b167d01ce2fe8d1503ca3382020cb4119be010467f405180a201cc55593ce80e701440ed844880a310641f585a500460404028880b00e601ec46589570bfa2ce45a8869d04e501ee94e849108be2d52039c051020210641f58265293e232c4ab88af122217f440585a500e601ec3ab8273074e1a4c31f8a2d02a2028c26e938f0b3632c2051c75704ca527c4678843119622bc42a8919021e08c407480b7049e0f3203dc265293e231c45d88cf1086232c44085fd1ac2320c22f869d00f60e9c42a82e7021e1f6c1174051820210641f5802300a2028c63e807b169d028e01185a50eae028c5988b5b0d3a2024a9980c7044a25744aa892d115618741e685d1055205bc011847b0672205438083e3015a223c10f81910541028e3ab85a500f63264404940b2bf624a426e89110b360e2a028c101083201441f5816f0b4a09ac01180cb19322d6c6b3869d01460b94442887f1106210c455895b021e55e43bd80af06761ca423d93710dbd028e08085a50832032c6b38c990d3a35ec0118b5b07d605bc13582a90556349c051834302a2047415081530225028e05880a30d762684224411382265994372811482a70e342c1864704790456089870b031a3ee2089c1c91f7d02c62d280cb0832359c64c82ab1a4e0aa41f5802316b6040434e8153022a35ec0b786bf054202c40898d9482a702dc146810f0b520b9a08ec8b11086043c057847b14fd045634e828f05ce221444188c512b6563432e877a822703bc1a287a1022a04740878113015e089453f83cb08b622b208ec83f107a220445d82e708720c1c21e4115845a088c1e58e8524ad02c62d280cb1af602c40ea85f31b3902c62d280cb193210646b38d7b00460aa4150824302021a743ab8b5b00a20fac0b7826b02a602c452980c70ef63684402872908f6181c38082170a420ee4782835e816325744af8957118a210c44384e5021e0b9c058830d07e21e8c0aa40cb820210641f58023101204545988b53169e262c34e87570196031ca998b4912ba25544af8225125a2314455888707960f3450c958d09ca0544173834505520acc2e88661007a12ec3778b57097a2d640ca811d0542054e12183e2823b107c1b0826b03d6068c28f83030c5e59ec4238153023904564048253106a05c42498d21022a35920b8cc61022a324a080c419083e0fac0b785a5004603ac0b88da316ba35ac6bf810100f6060c0d7819d030e24ac154940b0c3e559440285d11b4a11ec1f180ad0e02223c0ec82ad065906be0758da316ba35fc0c1810124ae04546cc41878b4a368c0118b5d107e0674457892b28161f541e4833b011d060e69482d309aa03b417582f282e303ac1f5817100f617f45b4417181d60fac2fe8b691b0e099422f848f119e210c1e289191b7e04546974155907e22fc9af810e82a30d0c0c383ca8287287c34e8170823b05bc25581c91511046e1808002820309a41338b5c81cf253c426838e817320541db40b587460e942ba4035902600d2051c0a303a5007e003801e814b193c0a8407180e2134204fc7e31219021622d814280d701ac0db40658baa1ab2030c3611569016e08f8500807f09dc030858b018601140038701011a0714030803f010a01940df89ef00b6169c04f403f854e113c01f93cb0452277c080409f81721c2431380071c720a9c2c280e7077e0c8c1dd4085808a1c24003808d038a01943138061036a06fc15380c313de38e402d85a726f63cac3b2809e80cb01840228007011a06d40df82a70e121c0406189ef1c72016c2b285a50b4e166c03280851e56027e0c188d70b160292042c045000e02342d38061037e0a9c4f78e3900b602142e68547077e0eec0ff811d0b1e02e2042c05b1c7227bc06180450e021c24003808d037e01842b285a70b3601940e2844f010a0efc1dd831d013e0d7c22182470d7e28ea042c05b1c7227bc06180450e021c24003808d037e01842b285a50b4e166c032844f06b60dc40ff80e680cb0c5404386410c8e18e413f947d0d4a22849f7854705890186022806500c21c2404287bb09c102160618315010e01f616180f080cb0114003808d01860c9c1b5870113de0184384805b00ee4d9c25181c5037e113c71c85750c924fbc0c4859b02aa154c04285cf0b8616f42b881af00fa22840fa858503962492022c339008a2a8c19c89ef01b101164f78e39016a) (ReplayFast.packedGroup 6 0x4fa411f83db0bca002c0c484b901690286070811714ee000c829407b8742205436887070082070400484190e0214842f280c307d601ec193823f0f6e1eb41dc81c70ac501ee01180e100f616940de820927d22f64001862d17c501ee01180e10f7612949f4811703c1010601188cd0e02010436386cd0da20e8400483eb00462334061807b0f561eec3d685a504b646a4040853080f7067c4fe8422808301ec2be84228013002405080410e0e1c0406186c70d9a008c46680a309ae08cc3ad842281470c9c22440a180120e842d281c107d607640eb81db178220540ac80c30e021c1c0509485216201a446e936b0b7e289412840a188f610641dc852106bd023e38380688013030c38487010d9a1b1c0c58205011e09ac00484f109c61eec228408f82121122046c3c3052222d2044cb6f08aa2daa03dc6cd0d8e1d6c29c40458672326c02285a300f5011665c804504aa4d32022c02314624c840238cb90c5a000c6538445066e011203dc0eb0b2e028a034c03f1fb1018627c813b2c59016e011800710c6043201bc0d9094d007639f82df05ba3d8a00bc01d1a12016c01b8d130bb207ac00b405b99fa12141d88177264217f4689401d99fa016c2428b97003a21b4687405b9a2e016c01b8d1319fa121402385fc80b700dc6898cfd102200746878485172e06140bb95a119b214fc4b082fc802f33f400e8d0f25b6005c3164037890a2e5c00e8d0f19fa21b42d18d16803b00742cd8b96803b166400e8d172a4a24c4468965f19f900762cb8d12802f33f42948cd912c233f400b8241090a2e5c43683f71a2e0cfc671401799fa55cc67183f707f2345c2d38b96800717442818079006e030c0018023003e09b407e805b08f211ec046806100d20d5c00b801d00f64a9c1b8816b0492142c2b6897680f70c5404388a901650076136800d002a03340448124802f01a406180fd04da008c00b8015003a07644d4821a802f1fdc3f787e700d2001c00b84e1046d005e23d800b2426005c23c80c301fa09b403483570046007c281803700f61d0c1b881d1049257e42b6917a80f711ec005921308f2030c07e826d06ae008c00f800726421ab40d889c1130e080c17b406980464c840348761153101a623d80c301fa09b40118315010e08740cb8069001a269c13084ac80d3065c0b394df07ce06841f2406188f611e406180fd04da008c0038315010e140c2e8842108561d84409807b055a01a40308197264d01ee011802104da03340924069804610ac40987610042030c07e826d000e0c540438503055a0184094812480c3030c0cd82c10c2658cc122405b80f2030c001826d0046001c28185d1042a16bc9e6805b00c20b0411b406188421e2c214405b8ba2000c03c8215002a02b4011801f0186140c01b821d00b60aec9b584fb22fa14148c4405b8ba2000c03c8215015a08741368503006e087cb0a92a11c4e02340ac88f8800701e406185d10a0600dc19c88150dca000c02d8069015a087cb0a917f02e60ae471382270f4e023403d842102b2018203dc07b07d1023603c93211e1631d2034c0790186000c19c86e5102a11e423d806902b202345128452811b11ec0239321254e0fd44bc406980f211ec00180c306721b94187405b81860ce43728503006e3c14034847b0e960c3c106805b0dca4c849b5818100ce0c9c55f89c10a7101a60508f0501860ce437280ad0572205496380b900d2109c0239321271a223c150807b084205641d4897880f71b9418a808707ca0b0c16d406981860ce43728815015a05cc3d382b9011e05ec379835f111e0f3c150400380f2030c19c86e5102a140c2e8816f04d6057c2548003011e11ec1f1961504fe0d7c0ec924d0ca1000e2e8807904d605bc254850302be030c19c86e5102a109c00192a70235000e03c85d100d20a7c281815f01860ce4372826b02de12a440a842700060564858406980f21744061833902de4d8403485a7258a289421140698ba2030c18a808704320ce40348a29054101a62e889bb26c100de6b1807b00d200dc43440699ac601ec23c929f01864824046826d00d2193401b9529024901a613681dd0186001c18a80870f5617b4904861300d204a42ad8894811b1eac19c855904e101ee061920900f60ce437281a880f707742ad89bc80f3023403d80790ba229b40588b3901761eac51585031ad2038419c8815014a1f44497874f0186251c0cf8423205d029651588150f561b3436382f1014a4cbc0618701055e090c52b823f065902c60118b8704ae001c65c8c9918aa35a49aa80bf2c62232c46788c919562444457886111ea224c18882e9016e07340f381fb191a051c0a782eb18ea31943a781610d7e0aa406380eb016237ec2ba84e909561442063c7ab102616641898cb101a2502464140b7800e32e49aa88cb1222008c5c3922f0a76152465881850b021f7c9d240b18a761524a038cb080f3205c2e8932d00f1028e003832f070e326a03cc5d1011a175c19c80790a06028c5988a1b0b4a165c5bf8c9513020bec64940a380f2140c2d280a3163e16942d180eb10160c6c5c180ef0b722de2051c5970b4603ac051886d1669028e2d1825f01d501e659b85a5170a01e42d18597192e03ac6578a9508da314a046c07b17c6023496480eb165216945b5825f17b1023603d85a317c5)))) (q (q (ReplayFast.packedGroup 6 0x13409c405f9ba2425202dc029072a00248be81e30f9a470a02bc04f0671009e0278339053e0464090811f1fb649a48e0800922fa00a41d791c30046015c84a8239237a04fc52682e3007613748db838100920a041ca9169025a0234896806d24ce0afc97f806b004e2a0202bc3ad026d00a601492c7208500a68ce804f015e38e47ed80292d66425419c81c300e200641859148805300a44119094805300248e08057149a470c71c8fdb015e45f48ce8029009e051c0e1805b22920c2c038833880b738e47ed917d009e18ac30091bf01ce14aa02bc0af1c723f6c337919d076642540e187b709ba46dc0ac87c102ee1294185914903d2274a027c009258e410c8be804f0056058c73d8ba5076647047ed8067233a0e7484a82e30cea07cc8b49149085e0c2c624809702ed013e8be87070e021c249578e39238229340058fdb00ce0b8c03b80ea80530dec1bc91c30766425200ec01d2d0a4dac33684b90aae2a4a00ecc87005200742b680090aae4414883910121ba08e48344029803a15b4027936b0012155c2b28351049a00340149107220243748089069220616140d38509031e43ec2d695f8803b5a1433680090512017c00e870700c100762b6800900be0b74842805b05125a14008936b0cda3e0400e820b02ea466402b865f0aae465c0978dcd0e5619d4178844b093e463202fc557009e000c2b28009232247940bf91ec80b75a142b680090d22016c2ab85650135016e2b6801126d600242ab865b00b6017c13787510eea21dc43a884d127238dc26e909f071e412202fc2e1210a00e426e918480b74654855865b05c2017c26e91d8803b007424a4041acee1004196403b9fb6069c84a40338ade4252015c78f0e0e0af407f401ba38244b40dc8fda802b41a480190a91ae241da007c01500de05e406f400980360ce400780c3001214d440d802b0da2018a004c9ef00121c04061801b119a0b6c01d803313de0024380802b00362334081857d085100ee007802b103627bc0048033007613c42678041073100ee2cc82d70b3900ce007881b13de0024380802b0f7a0202015c707001e4c84015867507421b4400d80e10b7e1b4400d80e1001e206c0158701007e002404086b702ee2c843dd8f590ada01a4366818a8057003c2fc86d1003600fc007881b119a00ac019866d0ad6004404f4033801e4ecc11d80090da2006c07080692be21c0406182a10da2003c00d88cd02820b6c2f389cf180a15c4360402b807e0024007881b003623342b287bb00d2129438082db0185008601c9050801f00ac368870900421c0402d83a12a7e27bc9f480810cea00cc00d88cd00fa01ec2d5803b0f26030c9f4870900d219b42b684b901ca1ef4053800f058610da040c173099a020c164407d80b60e84a9f89ef27d2006c46692050d1a03c203dc0c300b60e84a9f89ef27d2008400d88cd0b3201f4214405b806654fc01f86d107d6016c001898e80b7035400882ce80a3087c0624041888e030a019c0210036233436386cd0f760664246402b80360ce2010c01b26ea002200dc01b00820a1400380190082008c3f387ef099a06ea00dc0510046008402080070032184c015842907ae01ec7cb80851b220f54356801b0066036c1d083eb039e1ae40918863024e0bbc2df805b010204d2042c275075501ee00380190082184c011802b085200841d0803300f60f5c0428863000e00640208613004600ac21483d5018603f413a821b0582006c01980db004205a404e82b4810b001c356853d122e24fa03dc0f70b564fb4431405b92c215441b18c20805701042668033000e006402086130036106c90283fd0fde036c3f2802b098219b4034402b800e0064020861307fa016c0118021074200cc00d841b240a16643b783610186036c08594ab020a140c03d8593298605a404880cf00561b74079877f13ea1a1c7e4813322d901ee28e856d0aae47e405091d101f61c84158405b8f6e134a00dc00700320104061803301b6008c215812b0a4a016c01983a1000e00640208613004610841e78051010a030c09596370856036c01084cd0d6e131c33685750c92006a02dc0070032030c0208023025658dc215805100660084266856d0b32037c00d87ad04b5014606180fd0046008417f826d018603f400380190082184ca55951d043607740eb815900660e840118021024a4dac028820f0302016a020c0c301fa00cc06d80230042001c020826d05fe16bc0b08125040e1082020c3a12652030c194802300424fa499486d700660e8401180210032001c1f580411b2201ec05080451292312a050c3350a3a16fa03dd3292c8a16bc19a807280831fc43f487f7018603f401980230042001c020853d1201010613a962b265900ce01980230032001c050866d0f8e1ef403d9495008102863e78033000e0064309833107460e941a085750c9201a2019c45b0742008c0108019265200cc0508a1101860ca415a88ff04f21f3c0ab86d30cda0b3c9f4800314ed0286019802300421432019c0070142035c06987330232037423d803281431fdc50880a101860ca422081610065028650887f10032008c22c816107a2108203dc0c3062a021c05481ba8083184c2a581ba806b1edc01a40098012008c46683a1102a1b4436686c70e0e010403d845b0f7a1f3c2d287010142) (ReplayFast.packedGroup 6 0xbe0348735007e570c01183050b5630a426482830126008c00390bb073e364401884eb005e00ca02bc59901bd011600c9634802f00240038045002e010e01f803d800e010c27c4017800e005c0048019254e4abc0b0861300160dbc2e58a010599005e02c8007002e008c02280c3073e03f400480190d5a00f413a805724ce5ac202cc007002e008c022839f00120064331866f00af58d408f84f8807b008c00386ad073e00f2029c009094e1f8c06d881303de1e743418612809b013419c403d809a0162018c08915060a92010c04d001f030c00480670ede018c0188f5f00420174808866100ae12ac81982dd007a415c1bf875110ea55f449c88b9046a1e143ca805f082e0d4c2c38649289a156c1e08109203e003c4f4900300c240b201ec76f00620084255802b2af900c602e901100ae008466d900313de40cc1be803100b615640ae905080630174808837d00421984255803100ae415c01e8a4520aa014c8284063a08e019c010806309b63d7c2d381de80cf01ac02e901100ae0084356905500da336c80189ef20660b7c1be80eb02ba019c492406d8d5a0084255957c80d71ab4031c021095601a202ec05d004212acabe806900c6008cb4b40678ab24142031c05d004212acabe848b00d10176a9f94f11ebe00ac82b805d20a2008433482a3001651344f34061870251aa02ed0332d66400c010865d137e1dbc031405780ae0184983805d00c2015c1d996b31249018e0a689e680c3400c0049033034e3d7c02b81a303be01841a4903280c3015c02e81632afd015e01f802100ba404400490330826102c0a5800320a63d7c0d3805680bb00fc02e403d8042415c01e837f14f20fca02ec02109563d7c02e80092066069c801957d202240cc01086610056415c1bf875110ea24e42ad805fa0ae38dc828405d80123d7c81981a71046400a010d0430ad6410c0108c872021008682b90430ada400c00d90430aae008202dc02b20aa2acc16f89ef2065015e2b49002809f475401380951ef10136026808f000e233400486cd0da220543638011009e1b8c01f806700da4ff41ed404f8da20044004804f007e019a027c6cd13b24ff4246404d8da20072021c0090cc6018201dd6250ded00ce2ec83fa805f1a5c34d80ea803b15ac00e40299fe61dd47e340278ada004a00dc01b00260024643962d020e13e200dc01300120304643876d03fd004e01f80090026452435d8019003625a40338338803700248be802900264524017802710de21ec06183150642006a013c0292382009c877800922fa0b7c009914900321054491829b1ade4254018805d1fb500be0099149004e43bc1bb8365233a10fc8b440298026064c8a4401380264674019802f25ba004c8ce8033005e00fc014402f8cfe19f429c40299fb600248be802721de00cc01591c30ea221d449c802f0ede00ec014837f0cbe198c3ca8785089a165471b8711237a56648b4403b806600ac8e1866300264674004917d004e43bc3e387bd05da00ec3b785a70ec21e34ad482af03be1c347ed802f05ba165201dc013233a1f1c01987bd02b500ce004917d004e43bc8e082df00661dbc02191c306fe013484a831710ea22e401d804f001245f48e0802721de013484a831710ea24e416f80330ede105402191c306fe0b548de8221287245a2027c00922fa009c87791c105be00cc3b784150086470c1bf804d212a0b548de83bb028a1c940b2800922fa470401390ef009a425418b88751172010c8e1837f00661dbc16f803b8782105c01f803a809b156c8de8009008601348be802721de47048e1837f07e621d449c870f1e91013601390ef005e00c42dd8fda8087004c3e6919c8067004c8ce87cd001245f401390ef23820b7c52680ea802700248be802721de0c1c1bb80332386004c8e08a4d05be29e43964013806600248be802721de0ddc0098707238600248be802721de092c7ed8a790ea1004e3838009002646fc06c83388027009c87783070066470c32f800922fa198c383876f259a44b4168829710ee20e443788891e06005c00991bb03da49bc82180310a060322009d28905ea10cc36d80128067009c87783070066410c021802721de00248be83770056470416f872d10ea230c3e5847103f246fa021c033004e10b4217916928c6116c1748567026100ce004917d008600cc2b7803a8067009c8778307001245f41bb802b23820b7c3968567237e21dc4268033004e43bc1bb87628087009c877800922fa0ddc01591c105be0c1c396886f1112047c1cb91bb28f24a248b4842d28c642540ac8177261a07dc8df4029804e43bc16e82d105be3f6c89693152381004e3b887730eea004a013c02900be01348b480570046042c014800922fa39ec8e18027225a0f0c33d88a7114620cc43e8f211fb653c4b4b91c105b20be2013c00922fa01348b48367004e051c02b804f00863f6cb10803b00b6018c0be808b25c1018e02b8027008658847ed80291cf60134004917d2382293417180eb09ba022c90291b680b7015c011800922fa48b45bd82e32381013602b80270052002403a8395245a4704026909500b6018c4728e7b056d018e0148395245a4704013805700ea013484a805b1fb624ecb10810b208600248be912d00aa3c844168533044250f424d91bd087e04bc13e9148809b)) (q (ReplayFast.packedGroup 5 0x34375874f0a4e0efa006c0c3062a021c409803510ba03e4029400b8016003400280010046001c201813d258e036435c8570801748b40008287001500369d180050002004c00885030002008c00f800f002a001401f801d002e0034af886eb006216ac4b2846d08ce56146444017801e00140098001007e374473d8a8914e6069c0148778802b005c01f84868023140c01f8023000e00acb59866900ca54d43b780250ef2580a007c001002e008c00f800f0036030c5bf869b00224e8c6c88bb9266e20343ee86d9176614d427a84e9093a2eda008c00500220004011801f002a006c0d5802f017e2594010859902420124071401b801e0004011801f16dd003e0118001003e00549648d91002e006c236803b0d36003a00dc01700462dd42588b6a802b4b24085804b0002008c00f8017101a05dc542892b127a4d94007400d801a1d145d2400d806e25aa005c0c301fa0a0401f802b242a5acc934922d0cd200dc005800d2c4205841dc8015102607bc02086830a65005601f92692c4219a4011800712ca4b345464011807e004427c8015001f008c5b58b79002e2dfc007880f274618a40d581fd170900560118047000100460008023008e1a44021801700462de45b58b7f08da1bf2007cb7916d62dfc18c8b86800b003c00886670ada12ac00d8001007e001c085802b0276321c0168797004e00147c890bd1e4220c442585571dc64402002c4ab003600ac00386670276321c3cb8027007e00b400a8c87000e199c09d802b0956006c0858005226e3c84417887100324dac0d28294800b042c32f8004804f00fc0858f7920d241cc855805500fd003e6438011000e223400380010ada004401f802720d200ac855936b001e3de43a888771072042c28180bd003241da013c02b0956006c01f81a71f2200567fa855700723fba008cc8700224dac2b684ab003600fc15a94f50292014449f8072802300fc643856d0956006c0008023000e4dac00780150022009c0d38b7901f60c2400c915709ba4532013c007001e12ac00d803f1fe6009c00185651fe1009e01f8f91021600ca008c007001e12ac00d803f021600442818027034e3fcc7c880339ae200647d8402788b6008c5bf803f00464d3449f8b86802b12ac00d810b004e004428180190029009e01f804e803b0b2c055883701e9000600e9193008a005c019869b0002437200ec019000e00ac35680f90cc60a640294001807e3f1c003810b2326570c26f865b26d6159400e8027001e05b42818000808b006489f803f000e00cc86e8045060e4dac8ba80f92b8500ce01f8007190e570c3589546805f0a2c017800704f5) (q (ReplayFast.packedGroup 3 0x34003801509b615a42b780170002000c53491ea80030044007803f001600140098001000e052c1bf840701f229ca00bc011001e002c0028013000200fc8e996050006052a00ac00509be004a008c00b002244140028013007e137c7c840118186002c0159107001a00140098001000e005485e8017046a1ab42ad876f0f2a1e142999101002206cc192809921a1005e005803f000a3ffa00ac32100230014005803f000e3ffc02b86ac801f00fc005803c801b002c0078005000200fc011801f001a004401e80d900f20a4a008c023005e10c2006c00b001e00049d180c3062a021c011800700321b2c06c86d30332) (ReplayFast.packedGroup 0 0x268009000a003c006803f0ad215bc7f88003000100160028013001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33562 : (runProg 6 (evenMask 217) (s33562,get4 s33562 0) p33562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h40 h84 h86 h88 h96 h104 h106 h108 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33562 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3262 127),Z6884,(R u1 Z4 1)⟩,⟨Z702,(R (R Z4192 u84 84) u86 86),Z702,Z702⟩,⟨Z1405,(R Z5091 u96 96),Z1405,Z1405⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6036,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩⟩,⟨⟨Z172,Z3510,Z7106,Z172⟩,⟨(R u113 (R u65 Z847 65) 113),Z4356,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5241 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6260,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3688,(R (R Z7272 u40 40) u104 104),(R u79 Z340 79)⟩,⟨(R Z1072 u86 86),Z4640,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1923,(R Z5382 u86 86),Z1923,Z1923⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6540,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z512,(R Z3988 u86 86),Z7651,Z512⟩,⟨Z1304,(R Z4928 u84 84),Z1304,Z1304⟩,⟨(R Z2212 u44 44),Z5675,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3100 108),Z6748,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3320,Z6929,(R u65 Z30 65)⟩,⟨Z723,(R Z4224 u84 84),Z723,Z723⟩,⟨(R (R Z1441 u84 84) u96 96),Z5136,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R Z2477 u44 44),(R (R Z6076 u40 40) u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u65 Z227 65),Z3553,Z7141,(R u65 Z227 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4414,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5279 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,Z6320,Z2678,Z2678⟩⟩,⟨⟨(R u88 Z393 88),Z3747,(R (R Z7336 u40 40) u104 104),(R u88 Z393 88)⟩,⟨(R u88 Z1156 88),(R Z4735 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1972 u104 104),(R Z5432 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2955 113),Z6590,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z562,Z4044,(R (R Z7698 u40 40) u104 104),Z562⟩,⟨Z1325,Z4975,Z1325,Z1325⟩,⟨(R u108 Z2278 108),(R Z5747 u96 96),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3137 63),Z6773,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,Z6992,(R u65 Z63 65)⟩,⟨(R u79 Z747 79),(R Z4259 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1479,Z5190,Z1479,Z1479⟩,⟨(R u113 Z2531 113),Z6128,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z268,Z3595,Z7184,Z268⟩,⟨Z960,Z4478,Z960,Z960⟩,⟨(R u36 Z1774 36),(R Z5314 u86 86),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2743 113),Z6428,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3828,Z7431,(R u65 Z449 65)⟩,⟨Z1242,(R (R Z4788 u86 86) u96 96),Z1242,Z1242⟩,⟨(R Z2104 u42 42),Z5530,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u126 Z3002 126),(R (R Z6644 u40 40) u104 104),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u108 Z607 108),Z4098,(R (R Z7751 u40 40) u104 104),(R u108 Z607 108)⟩,⟨Z1341,Z5024,Z1341,Z1341⟩,⟨Z2339,Z5855,Z2339,Z2339⟩,⟨(R u126 (R u118 Z3214 118) 126),Z6818,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,Z7037,(R u65 Z117 65)⟩,⟨(R u15 Z764 15),(R Z4298 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1503,(R (R Z5211 u84 84) u96 96),Z1503,Z1503⟩,⟨(R u49 Z2551 49),Z6188,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3654,Z7235,(R Z297 u86 86)⟩,⟨Z986,(R Z4540 u96 96),Z986,Z986⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R Z5348 u86 86),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u127 Z2837 127),Z6482,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z488,Z3866,Z7575,Z488⟩,⟨Z1288,Z4878,Z1288,Z1288⟩,⟨(R u106 Z2171 106),Z5594,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3051 127),Z6727,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4142,(R (R Z7800 u40 40) u104 104),(R u79 Z657 79)⟩,⟨Z1388,(R Z5068 u84 84),Z1388,Z1388⟩,⟨(R (R Z2373 u42 42) u62 62),Z5990,(R (R Z2373 u42 42) u62 62),(R (R Z2373 u42 42) u62 62)⟩,⟨(R u63 Z3244 63),(R (R Z6849 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3270 63),Z6904,(R u1 Z18 1)⟩,⟨Z708,(R Z4198 u84 84),Z708,Z708⟩,⟨Z1409,(R Z5104 u96 96),Z1409,Z1409⟩,⟨Z2401,Z6052,Z2401,Z2401⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3517,Z7115,(R (R Z190 u84 84) u100 100)⟩,⟨Z864,Z4376,Z864,Z864⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5247 u84 84) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6268 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3703,Z7279,(R u79 Z346 79)⟩,⟨Z1082,Z4676,Z1082,Z1082⟩,⟨Z1933,(R Z5387 u86 86),Z1933,Z1933⟩,⟨(R u118 (R u88 Z2900 88) 118),(R (R Z6544 u40 40) u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4006 u96 96),(R (R Z7660 u40 40) u104 104),(R u15 Z525 15)⟩,⟨Z1308,(R Z4934 u84 84),Z1308,Z1308⟩,⟨(R u108 Z2218 108),(R Z5717 u96 96),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3107 108),Z6753,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨Z35,Z3327,Z6959,Z35⟩,⟨(R u15 Z729 15),(R Z4236 u84 84),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5144 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2510 49),Z6090,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3566,(R (R Z7155 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z917,(R Z4426 u96 96),Z917,Z917⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5283 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6346,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z408 1),Z3760,Z7350,(R u1 Z408 1)⟩,⟨(R u88 Z1162 88),(R Z4751 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2001 u40 40),(R Z5462 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2965,Z6608,Z2965,Z2965⟩⟩,⟨⟨(R Z588 u44 44),(R Z4058 u86 86),(R (R Z7714 u40 40) u104 104),(R Z588 u44 44)⟩,⟨Z1329,Z4982,Z1329,Z1329⟩,⟨(R u108 Z2287 108),Z5792,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6782,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3413,Z7003,(R u65 Z67 65)⟩,⟨(R u79 Z751 79),(R Z4267 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1490,(R (R Z5196 u84 84) u86 86),Z1490,Z1490⟩,⟨(R u113 Z2535 113),Z6140,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z272,Z3615,(R (R Z7195 u40 40) u104 104),Z272⟩,⟨(R Z965 u84 84),Z4496,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1809,(R Z5323 u86 86),Z1809,Z1809⟩,⟨(R u118 Z2782 118),Z6450,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z460,Z3832,(R (R Z7446 u40 40) u104 104),Z460⟩,⟨Z1260,(R Z4802 u96 96),Z1260,Z1260⟩,⟨(R u106 Z2110 106),(R Z5540 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3007 106),Z6670,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u108 Z611 108),Z4108,Z7767,(R u108 Z611 108)⟩,⟨Z1363,Z5047,Z1363,Z1363⟩,⟨Z2343,Z5915,Z2343,Z2343⟩,⟨(R u126 Z3219 126),Z6825,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3464,(R (R Z7046 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R u15 Z768 15),(R Z4306 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1511,(R Z5223 u84 84),Z1511,Z1511⟩,⟨(R u113 Z2571 113),Z6200,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3665,Z7245,(R u15 Z302 15)⟩,⟨Z1023,Z4592,Z1023,Z1023⟩,⟨Z1871,(R Z5354 u86 86),Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6500,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u106 Z495 106),Z3881,(R (R Z7590 u40 40) u104 104),(R u106 Z495 106)⟩,⟨Z1292,Z4899,Z1292,Z1292⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5605 u96 96),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3062 127),Z6732,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z669,Z4154,(R (R Z7822 u40 40) u104 104),Z669⟩,⟨Z1393,(R Z5074 u86 86),Z1393,Z1393⟩,⟨Z2378,Z6000,Z2378,Z2378⟩,⟨(R u127 Z3250 127),Z6855,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3274 63),(R (R Z6910 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z714,(R Z4204 u84 84),Z714,Z714⟩,⟨Z1413,(R Z5116 u96 96),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6059,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z194,Z3527,Z7127,Z194⟩,⟨Z878,Z4390,Z878,Z878⟩,⟨(R Z1628 u24 24),(R (R Z5259 u84 84) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,Z6302,Z2647,Z2647⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3719,Z7291,(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4696,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R (R Z1947 u40 40) u54 54),(R Z5408 u86 86),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u49 Z2921 49),Z6558,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z543 79),Z4016,(R (R Z7669 u40 40) u104 104),(R u79 Z543 79)⟩,⟨Z1317,(R (R Z4941 u86 86) u96 96),Z1317,Z1317⟩,⟨(R u108 Z2225 108),(R Z5722 u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3112,(R (R Z6757 u40 40) u104 104),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3355,Z6973,(R u1 Z39 1)⟩,⟨(R u15 Z735 15),(R Z4242 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1455,Z5159,Z1455,Z1455⟩,⟨(R u49 Z2518 49),Z6104,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z250,Z3578,Z7171,Z250⟩,⟨Z925,Z4452,Z925,Z925⟩,⟨(R Z1737 u42 42),(R Z5299 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2700,Z6406,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z420 1),Z3764,Z7359,(R u1 Z420 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z4773 u84 84) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2024 u104 104),Z5509,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2989 u42 42),(R (R Z6630 u40 40) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u108 Z595 108),Z4070,Z7729,(R u108 Z595 108)⟩,⟨Z1333,(R Z5003 u96 96),Z1333,Z1333⟩,⟨Z2301,Z5808,Z2301,Z2301⟩,⟨(R u127 Z3163 127),(R (R Z6786 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,(R (R Z7016 u40 40) u104 104),(R u65 Z71 65)⟩,⟨(R u79 Z755 79),(R Z4278 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1494,(R (R Z5202 u84 84) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2539 113),Z6148,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z282,Z3619,(R (R Z7220 u40 40) u104 104),Z282⟩,⟨Z972,Z4506,Z972,Z972⟩,⟨(R Z1813 u100 100),(R Z5331 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 (R u118 Z2793 118) 126),Z6460,(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨Z473,Z3849,Z7465,Z473⟩,⟨Z1267,Z4834,Z1267,Z1267⟩,⟨Z2121,Z5555,Z2121,Z2121⟩,⟨(R u106 Z3011 106),Z6713,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4124 u84 84),(R (R Z7776 u40 40) u104 104),(R u15 Z622 15)⟩,⟨Z1370,Z5054,Z1370,Z1370⟩,⟨Z2348,Z5958,Z2348,Z2348⟩,⟨(R u126 Z3226 126),(R (R Z6832 u40 40) u104 104),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩⟩,⟨⟨⟨Z141,Z3489,Z7052,Z141⟩,⟨(R u79 Z789 79),Z4322,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1525 u62 62),(R Z5229 u84 84),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u113 Z2576 113),(R (R Z6208 u40 40) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3672,Z7253,(R u15 Z314 15)⟩,⟨Z1038,Z4607,Z1038,Z1038⟩,⟨Z1896,(R Z5361 u86 86),Z1896,Z1896⟩,⟨Z2859,Z6510,Z2859,Z2859⟩⟩,⟨⟨Z499,Z3915,(R (R Z7617 u40 40) u104 104),Z499⟩,⟨Z1296,Z4912,Z1296,Z1296⟩,⟨(R u106 Z2181 106),Z5640,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3075,Z6737,Z3075,Z3075⟩⟩,⟨⟨Z684,Z4170,Z7839,Z684⟩,⟨Z1397,(R Z5079 u86 86),Z1397,Z1397⟩,⟨Z2383,Z6006,Z2383,Z2383⟩,⟨(R u127 Z3254 127),(R (R Z6865 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3295 127),Z6917,(R u65 Z26 65)⟩,⟨Z719,(R (R Z4212 u84 84) u96 96),Z719,Z719⟩,⟨Z1423,Z5129,Z1423,Z1423⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6070,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3538,Z7134,(R u1 Z213 1)⟩,⟨Z887,Z4406,Z887,Z887⟩,⟨Z1659,(R (R Z5264 u84 84) u96 96),Z1659,Z1659⟩,⟨Z2665,Z6308,Z2665,Z2665⟩⟩,⟨⟨(R u88 Z382 88),Z3739,Z7321,(R u88 Z382 88)⟩,⟨Z1142,Z4712,Z1142,Z1142⟩,⟨(R u118 Z1960 118),Z5419,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2946 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4032,Z7686,(R u79 Z551 79)⟩,⟨Z1321,(R Z4950 u86 86),Z1321,Z1321⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5730 u96 96),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3116 108),Z6764,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3378,(R (R Z6985 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u79 Z743 79),(R Z4254 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1470,Z5163,Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z6118,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z261,Z3585,Z7177,Z261⟩,⟨Z935,Z4462,Z935,Z935⟩,⟨(R Z1761 u100 100),(R Z5307 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6416,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3774,Z7392,(R u65 Z440 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4780 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2029,Z5523,Z2029,Z2029⟩,⟨(R u106 Z2994 106),(R (R Z6639 u40 40) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z602,(R Z4080 u96 96),Z7740,Z602⟩,⟨Z1337,(R Z5008 u96 96),Z1337,Z1337⟩,⟨Z2319,Z5829,Z2319,Z2319⟩,⟨(R u126 Z3210 126),(R (R Z6811 u40 40) u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3437,Z7023,(R u1 Z101 1)⟩,⟨(R u15 Z760 15),(R Z4290 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1499,(R (R Z5206 u84 84) u86 86),Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6172,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z291,Z3637,Z7227,Z291⟩,⟨Z979,(R Z4524 u96 96),Z979,Z979⟩,⟨(R u36 Z1821 36),(R Z5337 u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2814 63),(R (R Z6468 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3861,(R (R Z7473 u40 40) u104 104),(R Z483 u42 42)⟩,⟨Z1283,(R Z4853 u96 96),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5575,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3037 63),Z6720,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4132,Z7786,(R u79 Z646 79)⟩,⟨Z1377,(R (R Z5062 u84 84) u96 96),Z1377,Z1377⟩,⟨Z2363,Z5972,Z2363,Z2363⟩,⟨(R u63 Z3235 63),Z6839,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3496,Z7095,(R u36 Z159 36)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4336,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u126 Z1536 126),(R Z5233 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2598 49),Z6244,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3682,Z7262,(R u79 Z328 79)⟩,⟨Z1063,Z4630,Z1063,Z1063⟩,⟨Z1918,(R (R Z5368 u86 86) u96 96),Z1918,Z1918⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6532,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u106 Z503 106),Z3980,Z7642,(R u106 Z503 106)⟩,⟨Z1300,(R (R Z4921 u84 84) u86 86),Z1300,Z1300⟩,⟨Z2203,(R Z5658 u96 96),Z2203,Z2203⟩,⟨(R Z3094 u44 44),(R (R Z6741 u40 40) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z691,Z4178,Z691,Z691⟩,⟨Z1401,(R Z5084 u86 86),Z1401,Z1401⟩,⟨(R u106 Z2387 106),Z6028,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3258 127),Z6871,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3263 127),(R (R Z6894 u40 40) u104 104),(R u1 Z5 1)⟩,⟨Z703,(R Z4194 u84 84),Z703,Z703⟩,⟨Z1406,Z5093,Z1406,Z1406⟩,⟨(R u106 Z2392 106),Z6040,(R u106 Z2392 106),(R u106 Z2392 106)⟩⟩,⟨⟨Z178,Z3512,Z7107,Z178⟩,⟨(R u113 (R u65 Z853 65) 113),Z4364,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5243 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6264,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3697,(R (R Z7274 u40 40) u104 104),(R u79 Z341 79)⟩,⟨(R Z1074 u86 86),Z4642,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1924,(R Z5384 u86 86),Z1924,Z1924⟩,⟨(R u88 Z2892 88),(R (R Z6541 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z518 15),Z3990,(R (R Z7653 u40 40) u104 104),(R u15 Z518 15)⟩,⟨Z1305,(R Z4929 u84 84),Z1305,Z1305⟩,⟨(R Z2214 u44 44),Z5676,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3101,Z6749,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3323,Z6935,(R u65 Z31 65)⟩,⟨(R u15 Z726 15),(R Z4230 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5139 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2478 u40 40),Z6078,(R Z2478 u40 40),(R Z2478 u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3555,Z7142,(R u65 Z232 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4416,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5280 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,(R (R Z6322 u40 40) u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u88 Z396 88),Z3756,Z7340,(R u88 Z396 88)⟩,⟨(R u88 Z1158 88),(R Z4740 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1990,Z5438,Z1990,Z1990⟩,⟨(R u113 Z2956 113),Z6600,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z565,Z4052,Z7702,Z565⟩,⟨Z1326,Z4976,Z1326,Z1326⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5748 u96 96),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3139 63),Z6775,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3397,(R (R Z6994 u40 40) u104 104),(R u65 Z64 65)⟩,⟨(R u79 Z748 79),(R Z4262 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1480,(R (R Z5193 u84 84) u86 86),Z1480,Z1480⟩,⟨(R u113 Z2532 113),Z6130,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z269,Z3602,Z7185,Z269⟩,⟨Z961,Z4482,Z961,Z961⟩,⟨Z1785,(R Z5315 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2744 113),Z6434,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3829,(R (R Z7437 u40 40) u104 104),(R u65 Z450 65)⟩,⟨Z1247,(R Z4790 u86 86),Z1247,Z1247⟩,⟨(R Z2105 u42 42),(R Z5533 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 (R u106 Z3003 106) 126),(R (R Z6650 u40 40) u104 104),(R u126 (R u106 Z3003 106) 126),(R u126 (R u106 Z3003 106) 126)⟩⟩,⟨⟨Z608,Z4100,(R (R Z7753 u40 40) u104 104),Z608⟩,⟨Z1343,Z5025,Z1343,Z1343⟩,⟨Z2340,Z5857,Z2340,Z2340⟩,⟨(R u126 Z3216 126),Z6819,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,Z7040,(R u65 Z118 65)⟩,⟨(R u15 Z765 15),(R Z4300 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1505,(R Z5213 u84 84),Z1505,Z1505⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6192,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R Z298 u86 86),Z3656,Z7237,(R Z298 u86 86)⟩,⟨Z990,(R Z4542 u96 96),Z990,Z990⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z5349 u86 86),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u127 Z2840 127),Z6490,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3868,Z7577,(R u106 Z489 106)⟩,⟨Z1289,Z4879,Z1289,Z1289⟩,⟨(R u106 Z2172 106),(R Z5599 u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3056 127),Z6728,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4144,Z7816,(R u79 Z658 79)⟩,⟨Z1389,(R Z5069 u84 84),Z1389,Z1389⟩,⟨(R (R Z2374 u42 42) u62 62),Z5992,(R (R Z2374 u42 42) u62 62),(R (R Z2374 u42 42) u62 62)⟩,⟨(R u63 Z3247 63),Z6850,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3271 63),Z6905,(R u65 Z19 65)⟩,⟨Z709,(R Z4199 u84 84),Z709,Z709⟩,⟨Z1410,Z5106,Z1410,Z1410⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6054,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3521,Z7117,(R (R Z191 u84 84) u100 100)⟩,⟨Z875,(R Z4378 u96 96),Z875,Z875⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5249 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6272,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z353,Z3704,Z7282,Z353⟩,⟨Z1084,Z4680,Z1084,Z1084⟩,⟨Z1942,(R Z5393 u86 86),Z1942,Z1942⟩,⟨(R u88 Z2903 88),Z6546,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4007 u96 96),Z7663,(R u15 Z530 15)⟩,⟨Z1314,(R Z4935 u84 84),Z1314,Z1314⟩,⟨(R u108 Z2219 108),(R Z5719 u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3109 108),Z6754,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3335,Z6960,(R u1 Z36 1)⟩,⟨(R u15 Z730 15),(R Z4238 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5145 u96 96),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u49 Z2511 49),Z6092,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3572,(R (R Z7157 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z922,(R Z4428 u96 96),Z922,Z922⟩,⟨Z1712,(R Z5288 u84 84),Z1712,Z1712⟩,⟨(R (R Z2697 u84 84) u100 100),Z6348,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z411 1),Z3761,Z7353,(R u1 Z411 1)⟩,⟨Z1174,Z4759,Z1174,Z1174⟩,⟨(R Z2002 u40 40),Z5476,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2986 u42 42) u62 62),Z6614,(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4060 u86 86),(R (R Z7715 u40 40) u104 104),(R Z590 u44 44)⟩,⟨Z1330,Z4987,Z1330,Z1330⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5802,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6783,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,Z7005,(R u65 Z68 65)⟩,⟨(R u79 Z752 79),(R Z4268 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1491,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2536 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z273,Z3616,Z7199,Z273⟩,⟨(R Z966 u84 84),Z4498,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1810,(R Z5327 u86 86),Z1810,Z1810⟩,⟨(R u126 (R u118 Z2787 118) 126),Z6452,(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨Z462,Z3842,Z7450,Z462⟩,⟨Z1262,Z4817,Z1262,Z1262⟩,⟨(R u106 Z2112 106),Z5551,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u126 (R u106 Z3008 106) 126),Z6672,(R u126 (R u106 Z3008 106) 126),(R u126 (R u106 Z3008 106) 126)⟩⟩,⟨⟨Z612,Z4112,(R (R Z7769 u40 40) u104 104),Z612⟩,⟨Z1364,Z5049,Z1364,Z1364⟩,⟨Z2344,Z5922,Z2344,Z2344⟩,⟨(R u126 (R u118 Z3220 118) 126),Z6826,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3465,Z7047,(R u65 Z129 65)⟩,⟨(R u79 Z785 79),(R Z4308 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1512,(R (R Z5224 u84 84) u96 96),Z1512,Z1512⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6204,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3666,Z7247,(R u15 Z305 15)⟩,⟨Z1025,Z4600,Z1025,Z1025⟩,⟨Z1873,(R Z5355 u86 86),Z1873,Z1873⟩,⟨(R u127 Z2849 127),Z6504,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z496,Z3883,Z7593,Z496⟩,⟨Z1293,(R Z4904 u84 84),Z1293,Z1293⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5606 u96 96),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3063 127),Z6733,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z671,Z4156,(R (R Z7827 u40 40) u104 104),Z671⟩,⟨Z1394,(R Z5075 u86 86),Z1394,Z1394⟩,⟨(R u126 (R u106 Z2380 106) 126),(R (R Z6002 u40 40) u104 104),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨(R u127 Z3251 127),(R (R Z6856 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u126 Z3291 126) 127),Z6913,(R u65 Z23 65)⟩,⟨Z715,(R Z4206 u84 84),Z715,Z715⟩,⟨Z1414,Z5118,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6062,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3528,Z7128,(R u1 Z200 1)⟩,⟨Z879,Z4392,Z879,Z879⟩,⟨Z1629,(R (R Z5260 u84 84) u96 96),Z1629,Z1629⟩,⟨(R u36 Z2655 36),Z6304,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3721,Z7295,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1102 u24 24) u54 54),Z4698,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z5412 u86 86),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u49 Z2932 49),Z6566,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z544 79),Z4018,(R (R Z7670 u40 40) u104 104),(R u79 Z544 79)⟩,⟨Z1318,(R Z4943 u86 86),Z1318,Z1318⟩,⟨Z2230,(R Z5723 u96 96),Z2230,Z2230⟩,⟨(R u108 Z3113 108),Z6758,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,(R (R Z6975 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u15 Z739 15),(R Z4244 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1456,Z5160,Z1456,Z1456⟩,⟨(R u49 Z2524 49),Z6108,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z251,Z3579,Z7173,Z251⟩,⟨Z926,Z4454,Z926,Z926⟩,⟨(R u106 Z1755 106),(R Z5300 u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2719 49),Z6408,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3765,Z7367,(R u1 Z426 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4775 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2025 u104 104),(R Z5510 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2990 u42 42) u62 62),(R (R Z6631 u40 40) u104 104),(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨Z599,Z4072,Z7731,Z599⟩,⟨Z1334,(R Z5004 u96 96),Z1334,Z1334⟩,⟨Z2302,Z5809,Z2302,Z2302⟩,⟨(R u127 Z3164 127),Z6787,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z88,Z3433,(R (R Z7018 u40 40) u104 104),Z88⟩,⟨(R u79 Z757 79),(R Z4280 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1495,(R (R Z5203 u84 84) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2540 113),Z6156,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z284,Z3620,Z7221,Z284⟩,⟨Z973,(R Z4518 u96 96),Z973,Z973⟩,⟨(R Z1814 u100 100),(R Z5332 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 (R u118 Z2796 118) 126),Z6464,(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨Z480,Z3854,(R (R Z7468 u40 40) u104 104),Z480⟩,⟨Z1268,(R Z4838 u96 96),Z1268,Z1268⟩,⟨Z2135,Z5556,Z2135,Z2135⟩,⟨Z3018,Z6714,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z633 15),(R Z4126 u86 86),(R (R Z7778 u40 40) u104 104),(R u15 Z633 15)⟩,⟨Z1371,(R (R Z5057 u84 84) u86 86),Z1371,Z1371⟩,⟨Z2350,Z5960,Z2350,Z2350⟩,⟨(R u63 Z3232 63),Z6835,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3491,(R (R Z7061 u40 40) u104 104),(R u36 Z148 36)⟩,⟨(R u79 Z791 79),(R Z4326 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1526 u62 62),(R Z5230 u84 84),(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R u113 Z2577 113),Z6212,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3675,Z7254,(R u15 Z315 15)⟩,⟨Z1045,Z4608,Z1045,Z1045⟩,⟨Z1897,(R (R Z5364 u86 86) u96 96),Z1897,Z1897⟩,⟨(R (R Z2880 u40 40) u54 54),Z6512,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u106 Z500 106),Z3918,Z7631,(R u106 Z500 106)⟩,⟨Z1297,Z4916,Z1297,Z1297⟩,⟨(R u106 Z2182 106),Z5648,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3084,Z6738,Z3084,Z3084⟩⟩,⟨⟨Z688,Z4172,Z7841,Z688⟩,⟨Z1398,(R Z5080 u86 86),Z1398,Z1398⟩,⟨(R u126 Z2384 126),Z6008,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3255 127),(R (R Z6866 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3298 127),Z6920,(R u65 Z27 65)⟩,⟨Z720,(R Z4218 u84 84),Z720,Z720⟩,⟨Z1424,Z5130,Z1424,Z1424⟩,⟨Z2454,Z6072,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z221 65),Z3539,Z7137,(R u65 Z221 65)⟩,⟨Z888,Z4408,Z888,Z888⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5265 u84 84) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2666 36),Z6310,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u88 Z385 88),Z3742,Z7332,(R u88 Z385 88)⟩,⟨(R Z1150 u24 24),Z4716,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u118 Z1967 118),(R Z5420 u96 96),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2947 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4036,Z7688,(R u79 Z555 79)⟩,⟨Z1322,Z4966,Z1322,Z1322⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5740 u96 96),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3117 108),Z6767,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3380,Z6988,(R u1 Z44 1)⟩,⟨(R u79 Z744 79),(R Z4255 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1471,Z5178,Z1471,Z1471⟩,⟨(R u113 Z2528 113),Z6120,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z262,Z3589,Z7180,Z262⟩,⟨Z938,Z4464,Z938,Z938⟩,⟨Z1765,(R Z5308 u84 84),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6420,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3794,Z7423,(R u65 Z441 65)⟩,⟨Z1235,(R Z4782 u84 84),Z1235,Z1235⟩,⟨Z2083,Z5524,Z2083,Z2083⟩,⟨(R u126 (R u106 Z2997 106) 126),(R (R Z6640 u40 40) u104 104),(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨Z603,Z4086,(R (R Z7741 u40 40) u104 104),Z603⟩,⟨Z1338,(R Z5009 u96 96),Z1338,Z1338⟩,⟨Z2321,Z5830,Z2321,Z2321⟩,⟨(R u126 (R u118 Z3211 118) 126),Z6812,(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,Z7031,(R u1 Z104 1)⟩,⟨(R u15 Z761 15),(R Z4292 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1500,(R Z5208 u84 84),Z1500,Z1500⟩,⟨(R u49 Z2545 49),Z6176,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3639,Z7228,(R Z294 u86 86)⟩,⟨Z980,(R Z4534 u96 96),Z980,Z980⟩,⟨(R u36 Z1822 36),(R Z5338 u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2815 63),Z6470,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z484 u42 42),Z3862,Z7567,(R Z484 u42 42)⟩,⟨Z1285,(R Z4855 u96 96),Z1285,Z1285⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5579,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3045 127),Z6721,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4134,Z7795,(R u79 Z647 79)⟩,⟨Z1381,(R Z5064 u84 84),Z1381,Z1381⟩,⟨(R (R Z2369 u42 42) u62 62),Z5980,(R (R Z2369 u42 42) u62 62),(R (R Z2369 u42 42) u62 62)⟩,⟨(R u63 Z3237 63),(R (R Z6841 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3498,Z7096,(R u36 Z160 36)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4350,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u126 Z1545 126),(R Z5235 u84 84),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u49 Z2610 49),Z6248,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3683,(R (R Z7265 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1064,Z4632,Z1064,Z1064⟩,⟨Z1919,(R (R Z5369 u86 86) u96 96),Z1919,Z1919⟩,⟨(R (R Z2884 u24 24) u40 40),Z6534,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z504 106),(R Z3982 u84 84),Z7644,(R u106 Z504 106)⟩,⟨Z1301,(R Z4923 u84 84),Z1301,Z1301⟩,⟨Z2204,(R Z5659 u96 96),Z2204,Z2204⟩,⟨(R Z3095 u44 44),Z6742,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z692,Z4184,Z692,Z692⟩,⟨Z1402,(R Z5085 u86 86),Z1402,Z1402⟩,⟨(R u126 Z2388 126),Z6030,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 Z3259 127),Z6873,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3264,Z6898,(R u1 Z9 1)⟩,⟨Z705,(R Z4196 u84 84),Z705,Z705⟩,⟨Z1407,Z5102,Z1407,Z1407⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6042,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩⟩,⟨⟨(R Z188 u84 84),Z3514,(R (R Z7111 u40 40) u104 104),(R Z188 u84 84)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4370,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5244 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6266 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3699,(R (R Z7275 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1075,Z4644,Z1075,Z1075⟩,⟨Z1929,(R Z5385 u86 86),Z1929,Z1929⟩,⟨(R u118 Z2896 118),(R (R Z6542 u40 40) u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u15 Z519 15),Z3996,Z7654,(R u15 Z519 15)⟩,⟨Z1306,(R Z4932 u84 84),Z1306,Z1306⟩,⟨Z2215,Z5702,Z2215,Z2215⟩,⟨(R u108 Z3105 108),Z6751,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,(R (R Z6939 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z727 15),(R Z4232 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1443 u96 96),(R Z5140 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6080,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩⟩,⟨⟨(R u65 Z233 65),Z3557,(R (R Z7152 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R Z914 u84 84),Z4422,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5281 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2694 u100 100),(R (R Z6323 u40 40) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z401 u104 104),Z3758,(R (R Z7346 u40 40) u104 104),(R Z401 u104 104)⟩,⟨(R u88 Z1159 88),Z4742,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1993,Z5439,Z1993,Z1993⟩,⟨(R u113 Z2958 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z567,(R Z4054 u84 84),(R (R Z7705 u40 40) u104 104),Z567⟩,⟨Z1327,Z4977,Z1327,Z1327⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5750 u96 96),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3140 63),Z6776,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,Z6998,(R u65 Z65 65)⟩,⟨(R u79 Z749 79),(R Z4263 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1481,(R (R Z5194 u84 84) u86 86),Z1481,Z1481⟩,⟨(R u113 Z2533 113),Z6132,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z270,Z3613,Z7187,Z270⟩,⟨Z962,Z4490,Z962,Z962⟩,⟨Z1791,(R (R Z5316 u86 86) u96 96),Z1791,Z1791⟩,⟨(R u113 Z2745 113),Z6446,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3830,Z7441,(R u65 Z452 65)⟩,⟨Z1248,(R Z4795 u86 86),Z1248,Z1248⟩,⟨(R Z2107 u42 42),(R Z5538 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u126 Z3004 126),(R (R Z6651 u40 40) u104 104),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u108 Z609 108),Z4104,Z7755,(R u108 Z609 108)⟩,⟨Z1344,Z5026,Z1344,Z1344⟩,⟨Z2341,Z5858,Z2341,Z2341⟩,⟨(R u126 (R u118 Z3217 118) 126),Z6820,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,Z7041,(R u65 Z126 65)⟩,⟨(R u15 Z766 15),(R Z4302 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1506,(R Z5218 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2569 113),Z6194,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3658,(R (R Z7241 u40 40) u104 104),(R Z299 u86 86)⟩,⟨(R Z995 u24 24),(R Z4544 u96 96),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z5350 u86 86),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u127 Z2841 127),Z6492,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z491,Z3875,(R (R Z7581 u40 40) u104 104),Z491⟩,⟨Z1290,Z4890,Z1290,Z1290⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5600 u96 96),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3057 127),Z6730,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4146 u96 96),(R (R Z7819 u40 40) u104 104),(R u79 Z659 79)⟩,⟨Z1390,(R Z5070 u84 84),Z1390,Z1390⟩,⟨(R u106 Z2375 106),Z5994,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3248 127),Z6852,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3272 63),Z6906,(R u65 Z20 65)⟩,⟨Z711,(R Z4200 u84 84),Z711,Z711⟩,⟨Z1411,Z5113,Z1411,Z1411⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6056,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3524,(R (R Z7121 u40 40) u104 104),(R (R Z192 u84 84) u100 100)⟩,⟨Z876,(R Z4380 u96 96),Z876,Z876⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5254 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6280,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3706,Z7287,(R Z375 u40 40)⟩,⟨Z1093,Z4684,Z1093,Z1093⟩,⟨(R (R Z1945 u40 40) u54 54),(R Z5404 u86 86),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨Z2912,Z6548,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),(R Z4008 u96 96),Z7664,(R u15 Z531 15)⟩,⟨Z1315,(R Z4938 u86 86),Z1315,Z1315⟩,⟨(R u108 Z2223 108),(R Z5720 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3110,Z6755,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R (R Z6964 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z731 15),(R Z4239 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1447,(R Z5146 u96 96),Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z6098,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z244,Z3574,Z7167,Z244⟩,⟨Z923,Z4436,Z923,Z923⟩,⟨(R u36 Z1724 36),(R Z5290 u84 84),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6402,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z414 1),Z3762,(R (R Z7355 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1181,(R (R Z4768 u84 84) u86 86),Z1181,Z1181⟩,⟨Z2015,Z5477,Z2015,Z2015⟩,⟨(R Z2987 u62 62),Z6626,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z593,Z4064,(R (R Z7717 u40 40) u104 104),Z593⟩,⟨Z1331,Z4989,Z1331,Z1331⟩,⟨Z2295,Z5803,Z2295,Z2295⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6784,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3418,Z7006,(R u65 Z69 65)⟩,⟨(R u79 Z753 79),(R (R Z4270 u86 86) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1492,(R (R Z5199 u84 84) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2537 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z275,Z3617,Z7215,Z275⟩,⟨(R Z967 u84 84),Z4500,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1811,(R Z5328 u86 86),Z1811,Z1811⟩,⟨(R u126 (R u118 Z2790 118) 126),Z6454,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨Z470,Z3847,(R (R Z7454 u40 40) u104 104),Z470⟩,⟨Z1264,Z4824,Z1264,Z1264⟩,⟨(R u106 Z2115 106),Z5553,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u126 Z3009 126),Z6698,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨Z618,Z4116,Z7770,Z618⟩,⟨Z1366,Z5051,Z1366,Z1366⟩,⟨Z2345,Z5951,Z2345,Z2345⟩,⟨(R u126 (R u118 Z3221 118) 126),Z6829,(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,Z7049,(R u65 Z130 65)⟩,⟨(R u79 Z786 79),Z4314,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1514,(R Z5226 u84 84),Z1514,Z1514⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z6206 u40 40) u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3670,Z7248,(R u15 Z308 15)⟩,⟨Z1026,Z4605,Z1026,Z1026⟩,⟨Z1879,(R Z5359 u86 86),Z1879,Z1879⟩,⟨(R u127 Z2850 127),(R (R Z6507 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z497,Z3886,Z7594,Z497⟩,⟨Z1294,(R Z4905 u86 86),Z1294,Z1294⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5621,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3068,Z6735,Z3068,Z3068⟩⟩,⟨⟨Z677,Z4158,(R (R Z7829 u40 40) u104 104),Z677⟩,⟨Z1395,(R Z5076 u86 86),Z1395,Z1395⟩,⟨(R u106 Z2381 106),(R (R Z6003 u40 40) u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3252 127),Z6857,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u126 Z3292 126) 127),Z6914,(R u65 Z24 65)⟩,⟨Z717,(R Z4208 u84 84),Z717,Z717⟩,⟨Z1415,Z5123,Z1415,Z1415⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6064,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3531,(R (R Z7130 u40 40) u104 104),(R u1 Z201 1)⟩,⟨Z885,Z4402,Z885,Z885⟩,⟨(R Z1630 u24 24),(R (R Z5262 u84 84) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u36 Z2661 36),Z6306,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3722,Z7296,(R (R Z379 u24 24) u40 40)⟩,⟨Z1129,Z4704,Z1129,Z1129⟩,⟨(R u118 Z1956 118),(R Z5413 u86 86),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2940 113),Z6568,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z545 79),Z4028,(R (R Z7672 u40 40) u104 104),(R u79 Z545 79)⟩,⟨Z1319,(R Z4948 u86 86),Z1319,Z1319⟩,⟨Z2241,(R Z5728 u96 96),Z2241,Z2241⟩,⟨(R u108 Z3114 108),Z6760,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,Z6979,(R u1 Z41 1)⟩,⟨(R u15 Z741 15),(R Z4246 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1464,Z5161,Z1464,Z1464⟩,⟨(R u113 Z2525 113),Z6110,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z255,Z3581,Z7175,Z255⟩,⟨Z927,Z4456,Z927,Z927⟩,⟨(R u106 Z1756 106),(R Z5303 u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6410,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3771,(R (R Z7380 u40 40) u104 104),(R u65 Z434 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4778 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2027 u104 104),Z5519,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2991 u42 42) u62 62),(R (R Z6632 u40 40) u104 104),(R (R Z2991 u42 42) u62 62),(R (R Z2991 u42 42) u62 62)⟩⟩,⟨⟨(R u108 Z600 108),Z4074,Z7733,(R u108 Z600 108)⟩,⟨Z1335,(R Z5006 u96 96),Z1335,Z1335⟩,⟨Z2312,Z5811,Z2312,Z2312⟩,⟨(R u127 Z3166 127),Z6789,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R (R Z7019 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z758,(R Z4282 u86 86),Z758,Z758⟩,⟨Z1496,(R (R Z5204 u84 84) u86 86),Z1496,Z1496⟩,⟨Z2541,Z6166,Z2541,Z2541⟩⟩,⟨⟨Z286,Z3632,Z7224,Z286⟩,⟨Z974,(R Z4520 u96 96),Z974,Z974⟩,⟨(R Z1815 u100 100),(R Z5335 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R Z2802 u86 86) 118),(R (R Z6466 u40 40) u104 104),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R Z481 u42 42),Z3858,(R (R Z7470 u40 40) u104 104),(R Z481 u42 42)⟩,⟨Z1274,Z4845,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5557,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3024 63),Z6715,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4128 u86 86),(R (R Z7779 u40 40) u104 104),(R u15 Z634 15)⟩,⟨Z1375,(R Z5059 u84 84),Z1375,Z1375⟩,⟨Z2352,Z5964,Z2352,Z2352⟩,⟨(R u63 Z3233 63),Z6836,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3493,Z7064,(R u36 Z154 36)⟩,⟨(R u79 Z793 79),(R Z4328 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1532,(R Z5231 u84 84),Z1532,Z1532⟩,⟨Z2594,Z6222,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z318 15),Z3677,(R (R Z7258 u40 40) u104 104),(R u15 Z318 15)⟩,⟨Z1046,Z4610,Z1046,Z1046⟩,⟨Z1899,(R (R Z5365 u86 86) u96 96),Z1899,Z1899⟩,⟨(R (R Z2881 u24 24) u54 54),Z6518,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u106 Z501 106),Z3976,(R (R Z7636 u40 40) u104 104),(R u106 Z501 106)⟩,⟨Z1298,Z4917,Z1298,Z1298⟩,⟨(R u106 Z2187 106),(R Z5654 u96 96),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3086,Z6739,Z3086,Z3086⟩⟩,⟨⟨Z689,Z4174,Z7850,Z689⟩,⟨Z1399,(R Z5082 u86 86),Z1399,Z1399⟩,⟨(R u106 Z2385 106),Z6018,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3256 127),(R (R Z6868 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3317,Z6921,(R u65 Z28 65)⟩,⟨Z721,(R Z4220 u84 84),Z721,Z721⟩,⟨Z1430,Z5134,Z1430,Z1430⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6074 u40 40) u104 104),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩⟩,⟨⟨(R u65 Z225 65),Z3542,(R (R Z7138 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z889,Z4410,Z889,Z889⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5266 u84 84) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2667 36),Z6312,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z390,Z3745,Z7333,Z390⟩,⟨(R Z1153 u24 24),Z4724,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u118 Z1969 118),Z5422,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2952 113),Z6580,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4040,(R (R Z7690 u40 40) u104 104),(R u79 Z556 79)⟩,⟨Z1323,(R Z4968 u96 96),Z1323,Z1323⟩,⟨(R u108 Z2274 108),(R Z5743 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3119,Z6768,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3392,Z6989,(R u1 Z45 1)⟩,⟨(R u79 Z745 79),(R Z4256 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1473,Z5179,Z1473,Z1473⟩,⟨(R u113 Z2529 113),Z6124,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z263,Z3591,(R (R Z7181 u40 40) u104 104),Z263⟩,⟨Z940,(R Z4470 u96 96),Z940,Z940⟩,⟨(R u36 Z1770 36),(R Z5310 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2738 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,Z7425,(R u65 Z446 65)⟩,⟨Z1236,(R Z4785 u86 86),Z1236,Z1236⟩,⟨Z2095,Z5527,Z2095,Z2095⟩,⟨(R u126 Z2998 126),(R (R Z6642 u40 40) u104 104),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z605,Z4088,(R (R Z7748 u40 40) u104 104),Z605⟩,⟨Z1339,(R Z5010 u96 96),Z1339,Z1339⟩,⟨Z2328,Z5832,Z2328,Z2328⟩,⟨(R u126 (R u118 Z3212 118) 126),Z6814,(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,Z7033,(R u65 Z115 65)⟩,⟨(R u15 Z762 15),(R Z4294 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1501,(R Z5209 u84 84),Z1501,Z1501⟩,⟨(R u49 Z2549 49),Z6184,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z295,Z3641,(R (R Z7231 u40 40) u104 104),Z295⟩,⟨Z984,(R Z4536 u96 96),Z984,Z984⟩,⟨(R u36 Z1828 36),(R Z5340 u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2826 63),Z6472,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z485 u42 42),Z3863,Z7568,(R Z485 u42 42)⟩,⟨Z1286,(R Z4857 u96 96),Z1286,Z1286⟩,⟨(R u106 Z2169 106),Z5582,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3049 127),Z6722,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4136,(R (R Z7797 u40 40) u104 104),(R u79 Z648 79)⟩,⟨Z1382,(R Z5065 u84 84),Z1382,Z1382⟩,⟨(R Z2370 u42 42),Z5982,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3238 63),Z6847,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3500,(R (R Z7100 u40 40) u104 104),(R u36 Z161 36)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4352,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5236 u84 84) u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2621 113),Z6252,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3684,Z7268,(R u79 Z334 79)⟩,⟨(R Z1070 u86 86),Z4634,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1920,(R (R Z5370 u86 86) u96 96),Z1920,Z1920⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6536,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u106 Z505 106),(R Z3984 u84 84),(R (R Z7645 u40 40) u104 104),(R u106 Z505 106)⟩,⟨Z1302,(R Z4924 u84 84),Z1302,Z1302⟩,⟨(R Z2210 u44 44),(R Z5660 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3096 u44 44),Z6744,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z693,(R (R Z4190 u84 84) u86 86),Z693,Z693⟩,⟨Z1403,(R Z5086 u86 86),Z1403,Z1403⟩,⟨Z2389,Z6032,Z2389,Z2389⟩,⟨(R u127 Z3260 127),Z6878,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3269 63),Z6901,(R u1 Z12 1)⟩,⟨Z706,(R Z4197 u84 84),Z706,Z706⟩,⟨Z1408,Z5103,Z1408,Z1408⟩,⟨(R u126 Z2394 126),Z6050,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R Z189 u100 100),Z3515,Z7114,(R Z189 u100 100)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4372,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5245 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6267 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3701,(R (R Z7277 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1081,Z4674,Z1081,Z1081⟩,⟨Z1931,(R Z5386 u86 86),Z1931,Z1931⟩,⟨(R u118 (R u88 Z2898 88) 118),(R (R Z6543 u40 40) u104 104),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u15 Z524 15),Z4002,Z7657,(R u15 Z524 15)⟩,⟨Z1307,(R Z4933 u84 84),Z1307,Z1307⟩,⟨(R u108 Z2217 108),Z5703,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3106,Z6752,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,Z6943,(R u65 Z34 65)⟩,⟨(R u15 Z728 15),(R Z4234 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1444 u84 84),(R Z5142 u96 96),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2504 u104 104),Z6086,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u65 Z237 65),Z3560,(R (R Z7154 u40 40) u104 104),(R u65 Z237 65)⟩,⟨(R Z915 u86 86),Z4424,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5282 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2695 u84 84),Z6328,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z406,Z3759,Z7349,Z406⟩,⟨(R u88 Z1161 88),Z4749,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1999 u40 40),(R Z5460 u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2961,(R (R Z6604 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨Z579,(R Z4056 u84 84),(R (R Z7712 u40 40) u104 104),Z579⟩,⟨Z1328,(R Z4980 u96 96),Z1328,Z1328⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5791,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6780,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,(R (R Z7002 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u79 Z750 79),(R Z4266 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1482,(R (R Z5195 u84 84) u86 86),Z1482,Z1482⟩,⟨(R u113 Z2534 113),Z6136,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z271,Z3614,Z7191,Z271⟩,⟨(R Z964 u84 84),Z4494,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1808,(R Z5318 u86 86),Z1808,Z1808⟩,⟨(R u126 (R u118 Z2781 118) 126),Z6448,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨Z459,Z3831,Z7444,Z459⟩,⟨Z1259,(R Z4797 u86 86),Z1259,Z1259⟩,⟨(R Z2108 u42 42),(R Z5539 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3005 106),(R (R Z6652 u40 40) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u108 Z610 108),Z4106,Z7765,(R u108 Z610 108)⟩,⟨Z1355,Z5027,Z1355,Z1355⟩,⟨Z2342,Z5869,Z2342,Z2342⟩,⟨(R u126 (R u118 Z3218 118) 126),(R (R Z6822 u40 40) u104 104),(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,Z7042,(R u65 Z127 65)⟩,⟨(R u15 Z767 15),(R Z4304 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1508,(R Z5222 u84 84),Z1508,Z1508⟩,⟨(R u113 Z2570 113),Z6196,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z300,Z3661,Z7244,Z300⟩,⟨(R Z996 u24 24),(R Z4548 u96 96),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R Z5352 u86 86) u96 96),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u127 Z2846 127),Z6494,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3880,Z7587,(R u106 Z492 106)⟩,⟨Z1291,Z4894,Z1291,Z1291⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5604 u96 96),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3061 127),Z6731,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4148 u96 96),(R (R Z7820 u40 40) u104 104),(R u79 Z660 79)⟩,⟨Z1392,(R Z5071 u84 84),Z1392,Z1392⟩,⟨(R u126 Z2377 126),Z5996,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3249 127),Z6853,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3273 63),Z6907,(R u65 Z21 65)⟩,⟨Z712,(R Z4202 u84 84),Z712,Z712⟩,⟨Z1412,Z5115,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6058,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3525,Z7124,(R (R Z193 u84 84) u100 100)⟩,⟨Z877,Z4388,Z877,Z877⟩,⟨(R Z1627 u24 24),(R Z5256 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,Z6292,Z2645,Z2645⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3716,Z7289,(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1098 u24 24) u54 54),Z4688,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R Z1946 u40 40),(R Z5405 u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2920 49),Z6554,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z539 79),Z4014,(R (R Z7667 u40 40) u104 104),(R u79 Z539 79)⟩,⟨Z1316,(R Z4939 u86 86),Z1316,Z1316⟩,⟨(R u108 Z2224 108),(R Z5721 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3111 108),Z6756,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,Z6971,(R u1 Z38 1)⟩,⟨(R u15 Z732 15),(R Z4240 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1452,Z5157,Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6100,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z247,Z3575,Z7169,Z247⟩,⟨Z924,Z4438,Z924,Z924⟩,⟨(R u36 Z1725 36),(R Z5298 u84 84),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6404,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z415 1),Z3763,Z7358,(R u1 Z415 1)⟩,⟨(R u88 Z1218 88),(R Z4770 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2016,Z5504,Z2016,Z2016⟩,⟨(R (R Z2988 u42 42) u62 62),Z6628,(R (R Z2988 u42 42) u62 62),(R (R Z2988 u42 42) u62 62)⟩⟩,⟨⟨Z594,Z4068,Z7727,Z594⟩,⟨Z1332,Z4998,Z1332,Z1332⟩,⟨Z2300,Z5807,Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z6785,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3420,(R (R Z7009 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u79 Z754 79),(R (R Z4272 u86 86) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1493,(R (R Z5200 u84 84) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2538 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z277,Z3618,Z7216,Z277⟩,⟨Z969,Z4502,Z969,Z969⟩,⟨(R Z1812 u100 100),(R (R Z5329 u86 86) u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 Z2791 118),Z6456,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z471,Z3848,Z7458,Z471⟩,⟨Z1265,(R Z4827 u96 96),Z1265,Z1265⟩,⟨(R u106 Z2116 106),Z5554,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u126 (R u106 Z3010 106) 126),Z6706,(R u126 (R u106 Z3010 106) 126),(R u126 (R u106 Z3010 106) 126)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4122 u84 84),Z7775,(R u15 Z621 15)⟩,⟨Z1369,Z5052,Z1369,Z1369⟩,⟨Z2347,Z5956,Z2347,Z2347⟩,⟨(R u126 (R u118 Z3223 118) 126),Z6830,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩⟩,⟨⟨⟨Z139,Z3488,Z7050,Z139⟩,⟨(R u79 Z788 79),Z4316,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1517,(R Z5227 u84 84),Z1517,Z1517⟩,⟨(R u118 (R u113 Z2574 113) 118),(R (R Z6207 u40 40) u104 104),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3671,(R (R Z7250 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1032,Z4606,Z1032,Z1032⟩,⟨Z1893,(R Z5360 u86 86),Z1893,Z1893⟩,⟨(R u127 Z2852 127),(R (R Z6508 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z3911 u86 86),(R (R Z7612 u40 40) u104 104),(R u106 Z498 106)⟩,⟨Z1295,(R Z4910 u96 96),Z1295,Z1295⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5623,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3071,Z6736,Z3071,Z3071⟩⟩,⟨⟨Z683,Z4160,(R (R Z7831 u40 40) u104 104),Z683⟩,⟨Z1396,(R (R Z5077 u86 86) u96 96),Z1396,Z1396⟩,⟨(R u126 Z2382 126),(R (R Z6004 u40 40) u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3253 127),(R (R Z6863 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u126 Z3293 126) 127),Z6916,(R u65 Z25 65)⟩,⟨Z718,(R (R Z4210 u84 84) u96 96),Z718,Z718⟩,⟨Z1418,(R Z5127 u96 96),Z1418,Z1418⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6068,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3536,Z7133,(R u1 Z207 1)⟩,⟨Z886,Z4404,Z886,Z886⟩,⟨(R Z1631 u24 24),(R (R Z5263 u84 84) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u36 Z2664 36),Z6307,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z380,Z3735,Z7304,Z380⟩,⟨Z1141,Z4710,Z1141,Z1141⟩,⟨(R u118 Z1958 118),(R Z5415 u86 86),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2943 113),Z6572,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4030,Z7675,(R u79 Z550 79)⟩,⟨Z1320,(R Z4949 u86 86),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5729 u96 96),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3115,Z6761,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,Z6981,(R u1 Z42 1)⟩,⟨(R u79 Z742 79),(R Z4248 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1465,Z5162,Z1465,Z1465⟩,⟨(R u113 Z2526 113),Z6112,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z259,Z3582,Z7176,Z259⟩,⟨Z934,Z4460,Z934,Z934⟩,⟨(R u106 Z1758 106),(R Z5305 u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6412,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3773,(R (R Z7382 u40 40) u104 104),(R u65 Z437 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4779 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2028 u104 104),(R Z5521 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u126 Z2992 126),(R (R Z6638 u40 40) u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u108 Z601 108),Z4076,(R (R Z7734 u40 40) u104 104),(R u108 Z601 108)⟩,⟨Z1336,(R Z5007 u96 96),Z1336,Z1336⟩,⟨Z2314,Z5812,Z2314,Z2314⟩,⟨(R u126 (R u118 Z3208 118) 126),Z6790,(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3436,(R (R Z7021 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u15 Z759 15),(R Z4284 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1497,(R (R Z5205 u84 84) u86 86),Z1497,Z1497⟩,⟨(R u49 Z2543 49),Z6168,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z288,Z3635,Z7226,Z288⟩,⟨Z978,(R Z4522 u96 96),Z978,Z978⟩,⟨Z1817,(R Z5336 u86 86),Z1817,Z1817⟩,⟨Z2806,(R (R Z6467 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z482 u42 42),Z3860,(R (R Z7471 u40 40) u104 104),(R Z482 u42 42)⟩,⟨Z1282,(R Z4851 u96 96),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5564,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3025 63),Z6719,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4130,(R (R Z7781 u40 40) u104 104),(R u79 Z645 79)⟩,⟨Z1376,(R Z5061 u84 84),Z1376,Z1376⟩,⟨Z2357,Z5968,Z2357,Z2357⟩,⟨(R u63 Z3234 63),Z6838,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z158,Z3495,(R (R Z7075 u40 40) u104 104),Z158⟩,⟨Z811,Z4334,Z811,Z811⟩,⟨(R u126 Z1533 126),(R Z5232 u84 84),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u49 Z2597 49),Z6232,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3680,Z7261,(R u15 Z320 15)⟩,⟨Z1048,Z4628,Z1048,Z1048⟩,⟨Z1911,(R (R Z5367 u86 86) u96 96),Z1911,Z1911⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z6530,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z502,Z3978,Z7640,Z502⟩,⟨Z1299,Z4919,Z1299,Z1299⟩,⟨Z2189,(R Z5655 u96 96),Z2189,Z2189⟩,⟨(R Z3092 u44 44),Z6740,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z690,Z4176,Z690,Z690⟩,⟨Z1400,(R Z5083 u86 86),Z1400,Z1400⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6026,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨(R u127 Z3257 127),Z6870,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3319,(R (R Z6925 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z722,(R Z4222 u84 84),Z722,Z722⟩,⟨Z1436,Z5135,Z1436,Z1436⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6075 u40 40) u104 104),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3543,Z7139,(R u65 Z226 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4412,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5277 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,Z6316,Z2669,Z2669⟩⟩,⟨⟨(R u88 Z391 88),Z3746,Z7334,(R u88 Z391 88)⟩,⟨(R Z1154 u24 24),(R Z4734 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u118 Z1970 118),Z5429,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2953 113),Z6588,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4042,Z7694,(R u79 Z557 79)⟩,⟨Z1324,Z4970,Z1324,Z1324⟩,⟨(R u108 Z2275 108),(R Z5744 u96 96),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3124,(R (R Z6772 u40 40) u104 104),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3394,Z6991,(R u65 Z62 65)⟩,⟨(R u79 Z746 79),(R Z4258 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1478,Z5187,Z1478,Z1478⟩,⟨(R u113 Z2530 113),Z6126,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z267,Z3593,Z7182,Z267⟩,⟨Z941,(R Z4472 u96 96),Z941,Z941⟩,⟨(R u36 Z1773 36),(R Z5313 u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2739 113),Z6426,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3826,(R (R Z7427 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1241,(R Z4786 u86 86),Z1241,Z1241⟩,⟨Z2096,Z5528,Z2096,Z2096⟩,⟨(R u106 Z3001 106),(R (R Z6643 u40 40) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u108 Z606 108),Z4092,(R (R Z7750 u40 40) u104 104),(R u108 Z606 108)⟩,⟨Z1340,Z5023,Z1340,Z1340⟩,⟨Z2329,Z5833,Z2329,Z2329⟩,⟨(R u126 Z3213 126),Z6815,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3455,Z7035,(R u65 Z116 65)⟩,⟨(R u15 Z763 15),(R Z4296 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1502,(R Z5210 u84 84),Z1502,Z1502⟩,⟨(R u49 Z2550 49),Z6186,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3644,Z7232,(R Z296 u86 86)⟩,⟨Z985,(R Z4538 u96 96),Z985,Z985⟩,⟨(R u36 Z1834 36),(R (R Z5341 u86 86) u96 96),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2834 127),Z6478,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z486,Z3864,(R (R Z7571 u40 40) u104 104),Z486⟩,⟨Z1287,Z4872,Z1287,Z1287⟩,⟨(R u106 Z2170 106),Z5584,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3050 127),(R (R Z6724 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4140,(R (R Z7799 u40 40) u104 104),(R u79 Z656 79)⟩,⟨Z1383,(R Z5067 u84 84),Z1383,Z1383⟩,⟨(R (R Z2371 u42 42) u62 62),Z5984,(R (R Z2371 u42 42) u62 62),(R (R Z2371 u42 42) u62 62)⟩,⟨(R u63 Z3241 63),Z6848,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z162,Z3508,Z7104,Z162⟩,⟨(R u49 (R u1 Z831 1) 49),Z4354,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1553,(R Z5238 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z6256,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3686,Z7269,(R u79 Z335 79)⟩,⟨(R Z1071 u86 86),Z4636,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1922,(R (R Z5371 u86 86) u96 96),Z1922,Z1922⟩,⟨(R u118 Z2886 118),Z6538,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z506,(R Z3986 u86 86),Z7648,Z506⟩,⟨Z1303,(R (R Z4926 u84 84) u96 96),Z1303,Z1303⟩,⟨(R Z2211 u44 44),(R Z5661 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3097 u44 44),Z6745,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z695,(R (R Z4191 u84 84) u86 86),Z695,Z695⟩,⟨Z1404,Z5089,Z1404,Z1404⟩,⟨(R u126 Z2390 126),Z6034,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3261 127),Z6882,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33562 ok33562)
