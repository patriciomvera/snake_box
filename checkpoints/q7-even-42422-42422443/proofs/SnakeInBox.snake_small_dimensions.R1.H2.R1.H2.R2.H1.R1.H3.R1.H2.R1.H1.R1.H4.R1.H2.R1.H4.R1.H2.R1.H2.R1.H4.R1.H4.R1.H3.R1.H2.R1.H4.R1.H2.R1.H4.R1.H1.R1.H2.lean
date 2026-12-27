import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s23831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 57349) (lf 57349)) (node (lf 8265006124671490523280) (lf 9150503900445091135552) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13758980237) (lf 97866467393556) (lf 13758980237) (lf 13758980237)) (lf 139104664461493)) (node (node (lf 11476885643) (lf 16644333688) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 6980100132) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761367) (lf 1099008059235991588) (lf 1761367) (lf 1761367)) (lf 141304224653501)) (node (node (lf 14161240211) (lf 112160655638556) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 882782497342062600) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876131) (lf 9002902928456405270596) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 15944730714125) (lf 123158187999296) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953832472922519257092) (lf 1098993765584617480) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 139104396091597) (lf 3506497))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 9298167931624653324364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339913230) (lf 9002902902068126203924) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16712130743)) (node (node (lf 702640716170477700) (lf 95667175669776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12148170901) (lf 11946156082) (lf 12148170901) (lf 12148170901)) (node (lf 12765696389844702937114) (lf 14093533222) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 2105595)) (node (node (lf 10537312389) (lf 8855301932278463594524) (lf 10537312389) (lf 10537312389)) (node (lf 68723570860061) (lf 1062930883167813640) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 1098987168515031110) (lf 7852564517) (lf 7852564517)) (lf 3326229)) (node (node (lf 103914654638229) (lf 136353133035596) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217785703672605851654) (lf 76972793561100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175194319) (lf 3391821))) (node (node (node (lf 107762072780933) (lf 10200834072) (lf 107762072780933) (lf 107762072780933)) (node (lf 61026049810471) (lf 1826824) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174915785) (lf 93465468026916) (lf 16174915785) (lf 16174915785)) (lf 140754200477940)) (node (node (lf 9731956871) (lf 85772107743256) (lf 9731956871) (lf 9731956871)) (node (lf 12282388631) (lf 107759119622212) (lf 12282388631) (lf 12282388631)) (node (lf 2072801) (lf 8707709977384637136946) (lf 2072801) (lf 2072801)) (lf 8658067521)) (node (node (lf 12282159251) (lf 102266661453876) (lf 12282159251) (lf 12282159251)) (node (lf 9298023808194401697948) (lf 134148203528200) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66528037642313) (lf 3522847)) (node (node (lf 86441664369572614215221262) (lf 136355548954736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259987013) (lf 107761535320076) (lf 57729259987013) (lf 57729259987013)) (lf 1974511) (lf 3359067))) (node (node (node (lf 9740205143287027277830) (lf 12483584058) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1974465) (lf 860285395295158292) (lf 1974465) (lf 1974465)) (node (lf 12470512451469747699730) (lf 13153894436) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 9298289549712696230074)) (node (node (lf 1187983) (lf 138548666662936) (lf 1187983) (lf 1187983)) (node (lf 1581209) (lf 852031) (lf 1581209) (lf 1581209)) (node (lf 1827023) (lf 7453367414664683094076) (lf 1827023) (lf 1827023)) (lf 3162371)) (node (node (lf 3959660571) (lf 123157516910646) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 1062952873400696840) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16846250155) (lf 3506479)) (node (node (lf 6509830173) (lf 7600923348458071916596) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478226456770) (lf 882786895388770324) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 2007157) (lf 3260771)))) (node (node (node (node (lf 1106053) (lf 3342709) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 9298167925027583557696) (lf 352291) (lf 352291)) (node (lf 130305886871693) (lf 7231970434992514236436) (lf 130305886871693) (lf 130305886871693)) (lf 2023543)) (node (node (lf 1155085) (lf 1080959575597277230) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 778278) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 11945787430) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980549821)) (node (node (lf 15944596496403) (lf 123155772080156) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260109979) (lf 76972793364488) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 115461874925636) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 33537050976269) (lf 112163608428616) (lf 33537050976269) (lf 33537050976269)) (node (lf 13758963909) (lf 134148204068872) (lf 13758963909) (lf 13758963909)) (lf 1135039063399416012) (lf 3195205))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 1564767) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893165199) (lf 129752305074196) (lf 13893165199) (lf 13893165199)) (lf 16577781943)) (node (node (lf 918820095354028164) (lf 109960827043856) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322573461) (lf 1004410481660166204) (lf 134702322573461) (lf 134702322573461)) (node (lf 16846119115) (lf 6936777505910978658346) (lf 16846119115) (lf 16846119115)) (lf 2056439)) (node (node (lf 1237015) (lf 98967723868206) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 97859890610184) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547845) (lf 134153975529546) (lf 16443547845) (lf 16443547845)) (lf 3490073)) (node (node (lf 103914386137229) (lf 136353267253326) (lf 103914386137229) (lf 103914386137229)) (node (lf 113812943986823) (lf 882782497342275596) (lf 113812943986823) (lf 113812943986823)) (lf 16040911055) (lf 3457359))) (node (node (node (lf 4765048839) (lf 1116982327987077144) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 666609717040283660) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16175079625) (lf 909824986230177828) (lf 16175079625) (lf 16175079625)) (lf 8389615707)) (node (node (lf 11745222791) (lf 98966247473176) (lf 11745222791) (lf 11745222791)) (node (lf 12953510069) (lf 13288333382) (lf 12953510069) (lf 12953510069)) (node (lf 2072781) (lf 8707746006181656166450) (lf 2072781) (lf 2072781)) (lf 8657969249)) (node (node (lf 14429905047) (lf 113261777895476) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 1062942977795899400) (lf 532543) (lf 532543)) (lf 7315742795) (lf 3260709)) (node (node (lf 1564833) (lf 8264952088618760306734) (lf 1564833) (lf 1564833)) (node (lf 13490512069) (lf 111060070252556) (lf 13490512069) (lf 13490512069)) (lf 7852679251) (lf 3539291))) (node (node (node (lf 2885787659) (lf 12885450816) (lf 2885787659) (lf 2885787659)) (node (lf 32439284441139) (lf 9932890132) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309248211) (lf 13288128548) (lf 16309248211) (lf 16309248211)) (lf 114852675792889672658419772)) (node (node (lf 1204243) (lf 8855247886883911794712) (lf 1204243) (lf 1204243)) (node (lf 1116998272919437464) (lf 15839256684) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1585337444088922144) (lf 9002893916859104002108) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3260675)) (node (node (lf 85232590957988797898440714) (lf 105565599039546) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1581217) (lf 1098986069003108360) (lf 1581217) (lf 1581217)) (lf 62129722712141) (lf 3359031)) (node (node (lf 4362346513) (lf 7527172400960118521908) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 1062930883167944724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 112434676557187077582389300) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 1315106070263537698) (lf 8043699260418551283784) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1941709) (lf 7305793440084505690132) (lf 1941709) (lf 1941709)) (lf 7986896983)) (node (node (lf 9887580933094851559428) (lf 5756068777307456864272) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 29140480991253) (lf 12819185706) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951430) (lf 1062952873400696870) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1056887)) (node (node (lf 10182836931262867980292) (lf 7600842270470639566876) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150619963546) (lf 765693303332175880) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 134153572876356) (lf 7315726437) (lf 7315726437)) (lf 3408145)) (node (node (lf 10478020865789331144716) (lf 131954818023496) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15369543813) (lf 7453151215494289850380) (lf 15369543813) (lf 15369543813)) (lf 7584211051) (lf 3342661))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 129205167022219) (lf 81368088477704) (lf 129205167022219) (lf 129205167022219)) (node (lf 16174932173) (lf 93461307244580) (lf 16174932173) (lf 16174932173)) (lf 66528440393833)) (node (node (lf 1140973575) (lf 123154966773776) (lf 1140973575) (lf 1140973575)) (node (lf 134702859460757) (lf 909834889686761540) (lf 134702859460757) (lf 134702859460757)) (node (lf 1843419) (lf 882798992432857130) (lf 1843419) (lf 1843419)) (lf 2023615)) (node (node (lf 5838675991) (lf 109962840309806) (lf 5838675991) (lf 5838675991)) (node (lf 103916399665309) (lf 111055640756232) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047274535) (lf 134154512400466) (lf 7047274535) (lf 7047274535)) (lf 3473693)) (node (node (lf 6936696433977169445004) (lf 136353804124246) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023109831) (lf 7231925394598193938444) (lf 127008023109831) (lf 127008023109831)) (lf 1974385) (lf 3227987))) (node (node (node (lf 108861718642823) (lf 1116982328255512604) (lf 108861718642823) (lf 108861718642823)) (node (lf 131403384971407) (lf 909804096918732812) (lf 131403384971407) (lf 131403384971407)) (node (lf 1080977173958426768) (lf 882808885621522468) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 8255135803)) (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (node (lf 1499289) (lf 13556768842) (lf 1499289) (lf 1499289)) (node (lf 1135030266031079580) (lf 111062620389426) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 17249050865)) (node (node (lf 10330320810210796666888) (lf 131953475846196) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581247) (lf 11945787400) (lf 1581247) (lf 1581247)) (lf 7181262891) (lf 3211559)) (node (node (lf 1826971) (lf 7527172397661583638574) (lf 1826971) (lf 1826971)) (node (lf 58829979623499) (lf 9396092940) (lf 58829979623499) (lf 58829979623499)) (lf 16577896691) (lf 3440993))) (node (node (node (lf 2885902347) (lf 13691543628) (lf 2885902347) (lf 2885902347)) (node (lf 63225878454323) (lf 93464864047140) (lf 63225878454323) (lf 63225878454323)) (node (lf 1728661) (lf 111057654333476) (lf 1728661) (lf 1728661)) (lf 16980599029)) (node (node (lf 5570256915) (lf 7527172385566955733016) (lf 5570256915) (lf 5570256915)) (node (lf 67624059232299) (lf 16375513183) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843361) (lf 8707773033276978577468) (lf 1843361) (lf 1843361)) (lf 3326211)) (node (node (lf 14698127515) (lf 123157785346106) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 1098987168514752520) (lf 614467) (lf 614467)) (lf 68727060930637) (lf 3391803)) (node (node (lf 10805813393) (lf 8855364995867386429492) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710733) (lf 9932423188) (lf 59928551710733) (lf 59928551710733)) (lf 16712114419) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 9298077857433082495048) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 8707745989688981749780) (lf 1695823) (lf 1695823)) (lf 7986667575)) (node (node (lf 9887797112474035109892) (lf 8264825971336519286800) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325524299813) (lf 1098983323848310826) (lf 64325524299813) (lf 64325524299813)) (node (lf 1794139) (lf 1098986069003108390) (lf 1794139) (lf 1794139)) (lf 1007727)) (node (node (lf 10537345173) (lf 8855247889082935050268) (lf 10537345173) (lf 10537345173)) (node (lf 35738222026781) (lf 909808493555515400) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 115462009143366) (lf 7852630117) (lf 7852630117)) (lf 3522833)) (node (node (lf 10537361557) (lf 117661435084876) (lf 10537361557) (lf 10537361557)) (node (lf 56630687899719) (lf 846753699786424332) (lf 56630687899719) (lf 56630687899719)) (lf 7449927727) (lf 3293511))) (node (node (node (lf 4630814725) (lf 918823943845543952) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578863022218) (lf 122609103093768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893181585) (lf 129749620146212) (lf 13893181585) (lf 13893181585)) (lf 1693423836756623464)) (node (node (lf 3154239495) (lf 8264952072126085890064) (lf 3154239495) (lf 3154239495)) (node (lf 65424633258023) (lf 13154902084) (lf 65424633258023) (lf 65424633258023)) (node (lf 2072795) (lf 7231970451485188653106) (lf 2072795) (lf 2072795)) (lf 2105473)) (node (node (lf 10268893331) (lf 131953073193006) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472861) (lf 134148203511816) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781959) (lf 1099008059235991656) (lf 16577781959) (lf 16577781959)) (lf 3408159)) (node (node (lf 221207) (lf 138553095848026) (lf 221207) (lf 221207)) (node (lf 8486430125394151096454) (lf 103363488743436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1657395039200723052) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 12080021539) (lf 40133852274697) (lf 40133852274697)) (node (lf 1974447) (lf 14966423564) (lf 1974447) (lf 1974447)) (node (lf 1728595) (lf 1062952873400696868) (lf 1728595) (lf 1728595)) (lf 16980598971)) (node (node (lf 1224996691971784716) (lf 119856968712216) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12953493657) (lf 14093639762) (lf 12953493657) (lf 12953493657)) (node (lf 778319) (lf 11946229810) (lf 778319) (lf 778319)) (lf 17249018081)) (node (node (lf 10805780629) (lf 105565330604086) (lf 10805780629) (lf 10805780629)) (node (lf 1581121) (lf 891816085010481160) (lf 1581121) (lf 1581121)) (lf 15906726059) (lf 3162411)) (node (node (lf 8191210140627507527822) (lf 9298167915131978907694) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385855918146) (lf 9003074034455920082956) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16577880243) (lf 3539297))) (node (node (node (lf 11476770955) (lf 15033720928) (lf 11476770955) (lf 11476770955)) (node (lf 133603213615283) (lf 516132) (lf 133603213615283) (lf 133603213615283)) (node (lf 1613973) (lf 15838576676) (lf 1613973) (lf 1613973)) (lf 16980598973)) (node (node (lf 12013707411) (lf 100066027552796) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 666609712007053320) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 134153036005436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408135)) (node (node (lf 14698111115) (lf 112163071557696) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 1062960569982205960) (lf 1663171) (lf 1663171)) (lf 13429788191944845590604) (lf 3375425)) (node (node (lf 12953329817) (lf 8855301948771138011194) (lf 12953329817) (lf 12953329817)) (node (lf 1495254455082844172) (lf 6936777493816350752788) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 16980582645) (lf 3441009))))) (node (node (node (node (node (lf 90117) (lf 3178869) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 9298077853035035983936) (lf 1335331) (lf 1335331)) (node (lf 13758980293) (lf 801722104512135188) (lf 13758980293) (lf 13758980293)) (lf 16980549813)) (node (node (lf 13624369291) (lf 16644595832) (lf 13624369291) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 129755190755364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003847) (lf 882798990016725030) (lf 65426781003847) (lf 65426781003847)) (lf 17249050813)) (node (node (lf 14161436819) (lf 113260167282716) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393243) (lf 909804095508938760) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925351) (lf 111063828348996) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 33537051025429) (lf 131954281152576) (lf 33537051025429) (lf 33537051025429)) (node (lf 97926681079912863791333380) (lf 851976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9298240007368016167116) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9150666036628746534988) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 909808495569223700) (lf 13893198023) (lf 13893198023)) (lf 16577880279)) (node (node (lf 7526974222789667537028) (lf 98965710602256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16443154611) (lf 14966734898) (lf 16443154611) (lf 16443154611)) (node (lf 14698569931) (lf 852006) (lf 14698569931) (lf 14698569931)) (lf 2105591)) (node (node (lf 12147990677) (lf 7527172387765978988572) (lf 12147990677) (lf 12147990677)) (node (lf 35738221977629) (lf 1098959680723648520) (lf 35738221977629) (lf 35738221977629)) (node (lf 6778560549) (lf 115462277578826) (lf 6778560549) (lf 6778560549)) (lf 3375385)) (node (node (lf 10805813397) (lf 138552156323916) (lf 10805813397) (lf 10805813397)) (node (lf 98531217821732469624815622) (lf 1062926485121433612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194287) (lf 3359055))) (node (node (node (lf 1105927) (lf 10939990040) (lf 1105927) (lf 1105927)) (node (lf 61026049810447) (lf 6980100104) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758963857) (lf 846774590507466788) (lf 13758963857) (lf 13758963857)) (lf 2056315)) (node (node (lf 13892722831) (lf 7084252369413516525592) (lf 13892722831) (lf 13892722831)) (node (lf 16577388723) (lf 1062957277017636932) (lf 16577388723) (lf 16577388723)) (node (lf 1843357) (lf 9002857882564526833714) (lf 1843357) (lf 1843357)) (lf 8658034801)) (node (node (lf 14429642899) (lf 105565196386356) (lf 14429642899) (lf 14429642899)) (node (lf 1135012671898730652) (lf 882798990016725000) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 13282160193960349040712) (lf 3178789)) (node (node (lf 1319067) (lf 138554572243056) (lf 1319067) (lf 1319067)) (node (lf 40136939708425) (lf 882782499758440460) (lf 40136939708425) (lf 40136939708425)) (lf 1974509) (lf 3391835))) (node (node (node (lf 9740205143287027277828) (lf 12482797626) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1974417) (lf 860290892853379092) (lf 1974417) (lf 1974417)) (node (lf 12470512453668770955282) (lf 107759119400996) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2072701)) (node (node (lf 10805715085) (lf 8264925054926368129048) (lf 10805715085) (lf 10805715085)) (node (lf 2040001) (lf 1564776) (lf 2040001) (lf 2040001)) (node (lf 1843297) (lf 107764756545596) (lf 1843297) (lf 1843297)) (lf 3187075)) (node (node (lf 6107144219) (lf 131953610063926) (lf 6107144219) (lf 6107144219)) (node (lf 1441222253865320480) (lf 909834881834975240) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 15772246187) (lf 3162419)) (node (node (lf 2214797329) (lf 8265006135112823734324) (lf 2214797329) (lf 2214797329)) (node (lf 8043708269824413548682) (lf 891794094777729044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 68727597867123) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 9150666030031676768320) (lf 417827) (lf 417827)) (node (lf 1679557) (lf 103364025614356) (lf 1679557) (lf 1679557)) (lf 8121147495)) (node (node (lf 15944059559947) (lf 918844280247222307) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538661834789) (lf 1826854) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 1062947375842476070) (lf 135804116164807) (lf 135804116164807)) (lf 16980484285)) (node (node (lf 15944596496389) (lf 131951865233436) (lf 15944596496389) (lf 15944596496389)) (node (lf 7010609527555859234970) (lf 1062926485121237000) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 9002956971651933814852) (lf 1925283) (lf 1925283)) (lf 3293453)) (node (node (lf 10477894764999764770828) (lf 113263120072776) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369576645) (lf 666609713080860684) (lf 15369576645) (lf 15369576645)) (lf 1135037413930598604) (lf 3227973))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 12818645087) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040714383) (lf 134150351650836) (lf 16040714383) (lf 16040714383)) (lf 16577650871)) (node (node (lf 918820095555379332) (lf 112159850332176) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12685058197) (lf 909830485197799484) (lf 12685058197) (lf 12685058197)) (node (lf 14698504347) (lf 7231970447087142141994) (lf 14698504347) (lf 14698504347)) (lf 2056431)) (node (node (lf 1677910035) (lf 100067235512366) (lf 1677910035) (lf 1677910035)) (node (lf 106115557187765) (lf 103358119837704) (lf 106115557187765) (lf 106115557187765)) (node (lf 134156258156740) (lf 1062960569982451786) (lf 134156258156740) (lf 134156258156740)) (lf 3522841)) (node (node (lf 10537312397) (lf 138552290541646) (lf 10537312397) (lf 10537312397)) (node (lf 127008023060679) (lf 9395552268) (lf 127008023060679) (lf 127008023060679)) (lf 16040911023) (lf 3490127))) (node (node (node (lf 79187223900077411688054791) (lf 10469269532) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11745452175) (lf 860285394758287372) (lf 11745452175) (lf 11745452175)) (node (lf 15101141137) (lf 11945787428) (lf 15101141137) (lf 15101141137)) (lf 8389615675)) (node (node (lf 13892706439) (lf 100065759117336) (lf 13892706439) (lf 13892706439)) (node (lf 1499317) (lf 14966898758) (lf 1499317) (lf 1499317)) (node (lf 1679517) (lf 9002893911361545863218) (lf 1679517) (lf 1679517)) (lf 8657969217)) (node (node (lf 7896026202252887867526) (lf 117659824472116) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516155) (lf 846774590507466760) (lf 516155) (lf 516155)) (lf 7315742763) (lf 3309861)) (node (node (lf 1269911) (lf 8264961095818015064110) (lf 1269911) (lf 1269911)) (node (lf 13490503876) (lf 909804097522712588) (lf 13490503876) (lf 13490503876)) (lf 7852679219) (lf 3318163))) (node (node (node (lf 5033271307) (lf 13423108168) (lf 5033271307) (lf 5033271307)) (node (lf 30240126951443) (lf 14966489108) (lf 30240126951443) (lf 30240126951443)) (node (lf 8929206034056095482002) (lf 108858631045156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 14020102025499227619388)) (node (node (lf 1812111379) (lf 7527136356769936703512) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 15838576735) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922144) (lf 108864268189756) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3285391)) (node (node (lf 10537361555) (lf 109963645616186) (lf 10537361555) (lf 10537361555)) (node (lf 2105537) (lf 909835981346619400) (lf 2105537) (lf 2105537)) (lf 68726792478797) (lf 3424567)) (node (node (lf 6509830161) (lf 8265060178308352278580) (lf 6509830161) (lf 6509830161)) (node (lf 1679437) (lf 1098959680723779604) (lf 1679437) (lf 1679437)) (lf 13724918087124272316468) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 1315106069256880132) (lf 8265060189303468556360) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1679501) (lf 7453367392674450538516) (lf 1679501) (lf 1679501)) (lf 7986896951)) (node (node (lf 81000833945388945089052676) (lf 83572547584016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64324987412517) (lf 11409285162) (lf 64324987412517) (lf 64324987412517)) (node (lf 999917328870719638) (lf 909834881834975270) (lf 999917328870719638) (lf 999917328870719638)) (lf 1056879)) (node (node (lf 10268876947) (lf 7084360458003596869660) (lf 10268876947) (lf 10268876947)) (node (lf 9224227823600260169882) (lf 801722100888010760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 1062957271447568452) (lf 7852597349) (lf 7852597349)) (lf 3440913)) (node (node (lf 10478020867438799912972) (lf 136352864600136) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8412634141899923931268) (lf 81373255860236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584211047) (lf 3162439))) (node (node (node (lf 4630618117) (lf 1335363) (lf 4630618117) (lf 4630618117)) (node (lf 837765199679471754) (lf 81370235961352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893214353) (lf 97859890626596) (lf 13893214353) (lf 13893214353)) (lf 13872528070710259515496)) (node (node (lf 3154255887) (lf 131951059927056) (lf 3154255887) (lf 3154255887)) (node (lf 1098981675319574676) (lf 1004413780731969604) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16980386011) (lf 9002893906963499352106) (lf 16980386011) (lf 16980386011)) (lf 1958111)) (node (node (lf 3691175955) (lf 112161863598126) (lf 3691175955) (lf 3691175955)) (node (lf 139100906021045) (lf 294920) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449927719) (lf 15838576744) (lf 7449927719) (lf 7449927719)) (lf 3490077)) (node (node (lf 270363) (lf 123159932829786) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 97865930522636) (lf 118211393151111) (lf 118211393151111)) (lf 62129856946281) (lf 3277139))) (node (node (node (lf 13745036271623) (lf 11677319203) (lf 13745036271623) (lf 13745036271623)) (node (lf 1071961176664260750) (lf 945832893937762316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1080987069697327248) (lf 909830483788398628) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 16980599027)) (node (node (lf 9346855575561) (lf 112160387203096) (lf 9346855575561) (lf 9346855575561)) (node (lf 2039991) (lf 111057654505546) (lf 2039991) (lf 2039991)) (node (lf 794719) (lf 9002920932959310135346) (lf 794719) (lf 794719)) (lf 17249050849)) (node (node (lf 1261025489527685140) (lf 136351522422836) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1564859) (lf 1062947375842476040) (lf 1564859) (lf 1564859)) (lf 16040960235) (lf 3227943)) (node (node (lf 1237135) (lf 7600959373956556062766) (lf 1237135) (lf 1237135)) (node (lf 50032947060747) (lf 129751768203276) (lf 50032947060747) (lf 50032947060747)) (lf 16846332147) (lf 3473761))) (node (node (node (lf 5033517067) (lf 13825761358) (lf 5033517067) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 105015977410596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443400389) (lf 1062960569982205988) (lf 16443400389) (lf 16443400389)) (lf 139105067245757)) (node (node (lf 5570453523) (lf 8265060162915189489688) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949035) (lf 16376389748) (lf 67623924949035) (lf 67623924949035)) (node (lf 17248821409) (lf 9002920938456868274236) (lf 17248821409) (lf 17248821409)) (lf 3350935)) (node (node (lf 12550627475) (lf 136351925076026) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 945866977925742600) (lf 680003) (lf 680003)) (lf 13429788193594314408036) (lf 3506491)) (node (node (lf 12953329821) (lf 8855419039062914973748) (lf 12953329821) (lf 12953329821)) (node (lf 59928551661581) (lf 81370840088596) (lf 59928551661581) (lf 59928551661581)) (lf 16980549875) (lf 3342701)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 56628003266567) (lf 8265123241897275113548) (lf 56628003266567) (lf 56628003266567)) (node (lf 61028197556295) (lf 9002893894868871446548) (lf 61028197556295) (lf 61028197556295)) (lf 16712130803)) (node (node (lf 9887797112474236461060) (lf 85771570872336) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 64325524299797) (lf 882810542271004722) (lf 64325524299797) (lf 64325524299797)) (node (lf 12765696389844703002698) (lf 13288128550) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 974959)) (node (node (lf 10268876933) (lf 8855274910680699322396) (lf 10268876933) (lf 10268876933)) (node (lf 68723839311931) (lf 945837291111350280) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 13288407110) (lf 7315693637) (lf 7315693637)) (lf 3178773)) (node (node (lf 10537361549) (lf 119860458373196) (lf 10537361549) (lf 10537361549)) (node (lf 56630687883271) (lf 882782497342259212) (lf 56630687883271) (lf 56630687883271)) (lf 7449731119) (lf 3162443))) (node (node (node (lf 10000375941) (lf 927831143100301328) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 115455096930312) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16175079631) (lf 134148203528228) (lf 16175079631) (lf 16175079631)) (lf 1693423836756607080)) (node (node (lf 5301723143) (lf 8265006115321614434320) (lf 5301723143) (lf 5301723143)) (node (lf 65424633159703) (lf 13154115652) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794205) (lf 7453331380370105925682) (lf 1794205) (lf 1794205)) (lf 8658067577)) (node (node (lf 10268893319) (lf 136351119769646) (lf 10268893319) (lf 10268893319)) (node (lf 139100905971869) (lf 103358119854088) (lf 139100905971869) (lf 139100905971869)) (lf 135255904018630) (lf 3440927)) (node (node (lf 221199) (lf 131956428636256) (lf 221199) (lf 221199)) (node (lf 8486466154191170060422) (lf 846753702739410956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1657395039200723048) (lf 3408215))) (node (node (node (lf 9739988966106397196292) (lf 12080930868) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953444497) (lf 1062926485121916940) (lf 12953444497) (lf 12953444497)) (node (lf 63228026216531) (lf 1098981670956531748) (lf 63228026216531) (lf 63228026216531)) (lf 16846315707)) (node (node (lf 1224996691971784712) (lf 123155503644696) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16711688373) (lf 14966997074) (lf 16711688373) (lf 16711688373)) (node (lf 1843423) (lf 134152364916786) (lf 1843423) (lf 1843423)) (lf 17248952545)) (node (node (lf 87971199107220) (lf 109963377180726) (lf 87971199107220) (lf 87971199107220)) (node (lf 1441187619047702560) (lf 909830483788398600) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 16040943819) (lf 3244331)) (node (node (lf 2214830105) (lf 7084387492795500675124) (lf 2214830105) (lf 2214830105)) (node (lf 99739700883462732043010058) (lf 81366410887188) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16846315731) (lf 3162467))) (node (node (node (lf 13624254603) (lf 16107044899) (lf 13624254603) (lf 13624254603)) (node (lf 102816619585683) (lf 1564708) (lf 102816619585683) (lf 102816619585683)) (node (lf 2007189) (lf 16375513124) (lf 2007189) (lf 2007189)) (lf 141304224719085)) (node (node (lf 12013723795) (lf 102265050841116) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 76968229961736) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 1062952873401057340) (lf 1892581) (lf 1892581)) (lf 3457287)) (node (node (lf 14698373275) (lf 113262583201856) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 1098989367538040840) (lf 1728707) (lf 1728707)) (lf 13429788193594314358860) (lf 3408193)) (node (node (lf 15100813465) (lf 7527172404258653405242) (lf 15100813465) (lf 15100813465)) (node (lf 13758980293) (lf 7231925398996240449556) (lf 13758980293) (lf 13758980293)) (lf 16712114405) (lf 3457393))))) (node (node (node (node (node (lf 155659) (lf 3277173) (lf 155659) (lf 155659)) (node (lf 303139) (lf 8855446067257749012544) (lf 303139) (lf 303139)) (node (lf 15906480331) (lf 8707664924895688933396) (lf 15906480331) (lf 15906480331)) (lf 16443547829)) (node (node (lf 13624500363) (lf 16912769148) (lf 13624500363) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 122608700391462) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 47834326425623) (lf 846774590507466790) (lf 47834326425623) (lf 47834326425623)) (lf 16980549869)) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 945832893064773640) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 909834883848290372) (lf 1990887) (lf 1990887)) (lf 3178765)) (node (node (lf 33537051025421) (lf 136352327729216) (lf 33537051025421) (lf 33537051025421)) (node (lf 11953940559313576148996) (lf 15838576648) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1135039063399416036) (lf 3547567))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 8855446081551400173658) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893197967) (lf 8707773011286746021908) (lf 13893197967) (lf 13893197967)) (lf 16577880247)) (node (node (lf 918813498284261508) (lf 102264245534736) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996995733) (lf 1098983324385181746) (lf 103915996995733) (lf 103915996995733)) (node (lf 16846119123) (lf 15838576678) (lf 16846119123) (lf 16846119123)) (lf 2105583)) (node (node (lf 12147925125) (lf 8265060165114212745244) (lf 12147925125) (lf 12147925125)) (node (lf 68723839311925) (lf 2550431752) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443613413) (lf 13556842570) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 10805813389) (lf 123159127523406) (lf 10805813389) (lf 10805813389)) (node (lf 118211393167559) (lf 801717702841647116) (lf 118211393167559) (lf 118211393167559)) (lf 16040943823) (lf 3408207))) (node (node (node (lf 2617319431) (lf 10201096216) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 134153237331976) (lf 61026049777679) (lf 61026049777679)) (node (lf 16175079629) (lf 882803388063301668) (lf 16175079629) (lf 16175079629)) (lf 8389615731)) (node (node (lf 11745222795) (lf 8264843990133075312664) (lf 11745222795) (lf 11745222795)) (node (lf 16577388695) (lf 1098986074036666436) (lf 16577388695) (lf 16577388695)) (node (lf 16980385997) (lf 7748515314347014651954) (lf 16980385997) (lf 16980385997)) (lf 8658034785)) (node (node (lf 12282159239) (lf 109963242962996) (lf 12282159239) (lf 12282159239)) (node (lf 1135012671898681500) (lf 909820588183601160) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 13282196222757368004680) (lf 3195173)) (node (node (lf 1319063) (lf 138555109113976) (lf 1319063) (lf 1319063)) (node (lf 57729259986953) (lf 9002893890470824935436) (lf 57729259986953) (lf 57729259986953)) (lf 2105585) (lf 3473755))) (node (node (node (lf 1138699) (lf 12885426211) (lf 1138699) (lf 1138699)) (node (lf 131954281660560) (lf 882810540257738772) (lf 131954281660560) (lf 131954281660560)) (node (lf 14698602707) (lf 1062957271447273508) (lf 14698602707) (lf 14698602707)) (lf 68727329366077)) (node (node (lf 1187981) (lf 7084360455804573614104) (lf 1187981) (lf 1187981)) (node (lf 16711688345) (lf 852063) (lf 16711688345) (lf 16711688345)) (node (lf 193522637217886) (lf 882808888037507132) (lf 193522637217886) (lf 193522637217886)) (lf 3195139)) (node (node (lf 3959644179) (lf 136351656640566) (lf 3959644179) (lf 3959644179)) (node (lf 1581245) (lf 13153894408) (lf 1581245) (lf 1581245)) (lf 9224444023324234301610) (lf 3277107)) (node (node (lf 4362346521) (lf 8855301945472603127860) (lf 4362346521) (lf 4362346521)) (node (lf 8634004080183119200394) (lf 9932406804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727597867109) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 7600977402648716738632) (lf 1400995) (lf 1400995)) (node (lf 15906480325) (lf 846758100785922068) (lf 15906480325) (lf 15906480325)) (lf 8121147479)) (node (node (lf 42333143932939) (lf 918844280247222339) (lf 42333143932939) (lf 42333143932939)) (node (lf 33538661834773) (lf 882810541734133802) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 882808885621522470) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345131196)) (node (node (lf 29139004497941) (lf 136349911810076) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 1098955282677071880) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 13154189380) (lf 1990819) (lf 1990819)) (lf 3326221)) (node (node (lf 10478020867438799962132) (lf 119860189937736) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13490495621) (lf 666609713215078412) (lf 13490495621) (lf 13490495621)) (lf 1135039063399366860) (lf 3260741))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 134153237332063) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 1062930883168501780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9150697582724241866934)) (node (node (lf 1171471) (lf 113259361976336) (lf 1171471) (lf 1171471)) (node (lf 16443220149) (lf 12819333180) (lf 16443220149) (lf 16443220149)) (node (lf 16846119067) (lf 7453331375972059414570) (lf 16846119067) (lf 16846119067)) (lf 2056383)) (node (node (lf 1677910023) (lf 102266258800686) (lf 1677910023) (lf 1677910023)) (node (lf 106115557187741) (lf 107756703219720) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 9003074068540780544074) (lf 1892455) (lf 1892455)) (lf 3162395)) (node (node (lf 12684861589) (lf 123159664394326) (lf 12684861589) (lf 12684861589)) (node (lf 118210990497927) (lf 765688909446594572) (lf 118210990497927) (lf 118210990497927)) (lf 16040714415) (lf 3539279))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 13355835527) (lf 13355835527)) (node (lf 16040452267) (lf 882810539720867852) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069697327304) (lf 97863514603556) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 8255332443)) (node (node (lf 13892968591) (lf 102264782405656) (lf 13892968591) (lf 13892968591)) (node (lf 1581239) (lf 1004418179181199434) (lf 1581239) (lf 1581239)) (node (lf 2072733) (lf 108863597101106) (lf 2072733) (lf 2072733)) (lf 8657838145)) (node (node (lf 1253401) (lf 119858847760436) (lf 1253401) (lf 1253401)) (node (lf 516151) (lf 909824986230177800) (lf 516151) (lf 516151)) (lf 7449960491) (lf 3326245)) (node (node (lf 1269903) (lf 8264979110216524578862) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 9002920912068589207564) (lf 1663051) (lf 1663051)) (lf 8255332403) (lf 3375457))) (node (node (node (lf 2885804043) (lf 13422362691) (lf 2885804043) (lf 2885804043)) (node (lf 63225610018867) (lf 81370840555540) (lf 63225610018867) (lf 63225610018867)) (node (lf 1728709) (lf 1098987168514752548) (lf 1728709) (lf 1728709)) (lf 14020102025499227553852)) (node (node (lf 3422724115) (lf 8265006119719660945432) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 15839518828) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585337444088922144) (lf 891816087292264508) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3293443)) (node (node (lf 10537361547) (lf 112162668904506) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 13288128520) (lf 565315) (lf 565315)) (lf 68727060930661) (lf 3522871)) (node (node (lf 6510092321) (lf 8855355988668131672116) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 801722100888158228) (lf 59928551710789) (lf 59928551710789)) (lf 13724936101522781798452) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 8855355999663247949896) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906480269) (lf 107762072190996) (lf 15906480269) (lf 15906480269)) (lf 7986798679)) (node (node (lf 9887797105876965343236) (lf 7084234350616960499728) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987412501) (lf 14966669354) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951382) (lf 13153894438) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1056863)) (node (node (lf 10537312403) (lf 7527082315773431414812) (lf 10537312403) (lf 10537312403)) (node (lf 1548349) (lf 882786895388639240) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 1098986069003403332) (lf 7047258181) (lf 7047258181)) (lf 3457297)) (node (node (lf 86322065875085) (lf 138551887888456) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 666609717644263436) (lf 1630279) (lf 1630279)) (lf 7584211023) (lf 3227975))) (node (node (node (lf 2483200005) (lf 734172510832263184) (lf 2483200005) (lf 2483200005)) (node (lf 1053944579064422562) (lf 105014769303560) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15101190345) (lf 103358119854116) (lf 15101190345) (lf 15101190345)) (lf 1693423836756623476)) (node (node (lf 5301739535) (lf 136349106503696) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 945863686705791044) (lf 1499191) (lf 1499191)) (node (lf 15101288605) (lf 11409358890) (lf 15101288605) (lf 15101288605)) (lf 1958079)) (node (node (lf 5838659591) (lf 113261375242286) (lf 5838659591) (lf 5838659591)) (node (lf 106115557138589) (lf 6979616776) (lf 106115557138589) (lf 106115557138589)) (node (lf 6912794663) (lf 16375513192) (lf 6912794663) (lf 6912794663)) (lf 3522845)) (node (node (lf 270351) (lf 131956025983066) (lf 270351) (lf 270351)) (node (lf 8486466157489772093634) (lf 7231970430594467725324) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13577380161132323242088) (lf 3293523))) (node (node (node (lf 13745036271621) (lf 11678277678) (lf 13745036271621) (lf 13745036271621)) (node (lf 1581231) (lf 12818939916) (lf 1581231) (lf 1581231)) (node (lf 1080987069697294480) (lf 12616957988) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 16980599019)) (node (node (lf 18143082815497) (lf 113259898847256) (lf 18143082815497) (lf 18143082815497)) (node (lf 16711606425) (lf 1098989372571549770) (lf 16711606425) (lf 16711606425)) (node (lf 778331) (lf 115460666966066) (lf 778331) (lf 778331)) (lf 17249050817)) (node (node (lf 1261025489527685128) (lf 138550545711156) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1564855) (lf 1098976173398310920) (lf 1564855) (lf 1564855)) (lf 16846266603) (lf 3309863)) (node (node (lf 1564823) (lf 8265069182209072152622) (lf 1564823) (lf 1564823)) (node (lf 58829040082955) (lf 134149814779916) (lf 58829040082955) (lf 58829040082955)) (lf 16443662515) (lf 3490145))) (node (node (node (lf 9597722763) (lf 14362632278) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319405306755432466) (lf 103360468844580) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443400341) (lf 14093533220) (lf 16443400341) (lf 16443400341)) (lf 16980599021)) (node (node (lf 10134659219) (lf 95667980976156) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 134153237332072) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 12617318460) (lf 876645) (lf 876645)) (lf 3482023)) (node (node (lf 14698111123) (lf 138550948364346) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 13556596744) (lf 1614019) (lf 1614019)) (lf 13429734148749317144652) (lf 3522875)) (node (node (lf 15100813469) (lf 8855446060660679245876) (lf 15100813469) (lf 15100813469)) (node (lf 1495237412451287052) (lf 93468420816916) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 139104664576181) (lf 3285391)))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 8855446073854818779212) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43435743043599) (lf 108861583835156) (lf 43435743043599) (lf 43435743043599)) (lf 16712130791)) (node (node (lf 112710479093899) (lf 7084252365015470014480) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 1004410480989077554) (lf 64324987297813) (lf 64324987297813)) (node (lf 12765570287405265141786) (lf 1062958370958917670) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 909407)) (node (node (lf 12147957909) (lf 7527136358968959959068) (lf 12147957909) (lf 12147957909)) (node (lf 33539064504349) (lf 9932275720) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693605) (lf 129755660517446) (lf 7315693605) (lf 7315693605)) (lf 3277077)) (node (node (lf 12684861595) (lf 123158993305676) (lf 12684861595) (lf 12684861595)) (node (lf 98531217821735768226848834) (lf 909804095509135372) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16175194347) (lf 3244363))) (node (node (node (lf 13221601413) (lf 981874338628845584) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1564680) (lf 1433647) (lf 1433647)) (node (lf 15101190289) (lf 882798990016725028) (lf 15101190289) (lf 15101190289)) (lf 16712130805)) (node (node (lf 5301985295) (lf 9150503874056812068880) (lf 5301985295) (lf 5301985295)) (node (lf 11437512784544503578646) (lf 14966882372) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16980336797) (lf 103366038880306) (lf 16980336797) (lf 16980336797)) (lf 8658067569)) (node (node (lf 12282175639) (lf 138550143057966) (lf 12282175639) (lf 12282175639)) (node (lf 864795044787683484) (lf 311304) (lf 864795044787683484) (lf 864795044787683484)) (lf 66528037642343) (lf 3473695)) (node (node (lf 188431) (lf 136354475212896) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 8707709956493916209164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1657395039200706664) (lf 3424599))) (node (node (node (lf 9740205138888510980100) (lf 12080144436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174817455) (lf 1098983321835044876) (lf 16174817455) (lf 16174817455)) (node (lf 12470512453668972421186) (lf 891820483057057828) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16846250171)) (node (node (lf 1224996691971768328) (lf 131951596797976) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1482905) (lf 115461539561554) (lf 1482905) (lf 1482905)) (node (lf 1827035) (lf 1098976173398753330) (lf 1827035) (lf 1827035)) (lf 17248821441)) (node (node (lf 1269787) (lf 112162400469046) (lf 1269787) (lf 1269787)) (node (lf 1441222253865320508) (lf 945859281344233480) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 16040943787) (lf 3309867)) (node (node (lf 2214830097) (lf 8855274923874838855732) (lf 2214830097) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 801722100888141844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16846315699) (lf 3195235))) (node (node (node (lf 11476787339) (lf 16107462768) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 778276) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443285653) (lf 129749620686884) (lf 16443285653) (lf 16443285653)) (lf 17249050869)) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 801717702841434120) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 108864805060676) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 8043618171440365453450) (lf 117660629778496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 14093533192) (lf 1613893) (lf 1613893)) (lf 139104396091627) (lf 3440961)) (node (node (lf 15100813457) (lf 7527172407557188288576) (lf 15100813457) (lf 15100813457)) (node (lf 1679563) (lf 7305712375291212873748) (lf 1679563) (lf 1679563)) (lf 16712114357) (lf 3482023))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 9150593972437638709312) (lf 319523) (lf 319523)) (node (lf 13758980237) (lf 9002812830075578630164) (lf 13758980237) (lf 13758980237)) (lf 9298276040563618513076)) (node (node (lf 7453250302387237781643) (lf 1080959575597105187) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 1564710) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248672278) (lf 882803388063301670) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139104664527037)) (node (node (lf 1220629) (lf 119857237147676) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 9395339272) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 9002920942854914785348) (lf 1892515) (lf 1892515)) (lf 3195149)) (node (node (lf 18143888187405) (lf 138551351017536) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940561512599404548) (lf 16375513096) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1080994218402152652) (lf 3178821))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 10994520702000933650442) (lf 9150666047623862812768) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040714439) (lf 9932963860) (lf 16040714439) (lf 16040714439)) (lf 16577781975)) (node (node (lf 918820095555379338) (lf 105562780467216) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702859460787) (lf 882810542942093372) (lf 134702859460787) (lf 134702859460787)) (node (lf 14698569883) (lf 16375513126) (lf 14698569883) (lf 14698569883)) (lf 2105535)) (node (node (lf 6641530511650192507012) (lf 9298077833243826683932) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723839311901) (lf 93461307228168) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 129755928952906) (lf 15906676933) (lf 15906676933)) (lf 3473689)) (node (node (lf 12684894365) (lf 131955220676686) (lf 12684894365) (lf 12684894365)) (node (lf 127007486189767) (lf 846753699786440716) (lf 127007486189767) (lf 127007486189767)) (lf 16040943791) (lf 3440975))) (node (node (node (lf 4764803079) (lf 13087473688) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 860268902083624972) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101173905) (lf 891810587452260388) (lf 15101173905) (lf 15101173905)) (lf 8389615723)) (node (node (lf 13892706443) (lf 95667712540696) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974220161174) (lf 1099000917779185732) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980385949) (lf 107764085456946) (lf 16980385949) (lf 16980385949)) (lf 8658034753)) (node (node (lf 14429642887) (lf 112162266251316) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 11408850952) (lf 1564735) (lf 1564735)) (lf 1925227) (lf 3227941)) (node (node (lf 1319055) (lf 7084360467899201519662) (lf 1319055) (lf 1319055)) (node (lf 57729259970569) (lf 108861046964236) (lf 57729259970569) (lf 57729259970569)) (lf 1990771) (lf 3490139))) (node (node (node (lf 1812045835) (lf 12886237248) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 12819005460) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 1098986069003108388) (lf 16309215443) (lf 16309215443)) (lf 14020102025499227619436)) (node (node (lf 1319057) (lf 8264952076524132401176) (lf 1319057) (lf 1319057)) (node (lf 2039961) (lf 1826920) (lf 2039961) (lf 2039961)) (node (lf 193520556818464) (lf 8707746011679214305340) (lf 193520556818464) (lf 193520556818464)) (lf 3219847)) (node (node (lf 6107389979) (lf 138550679928886) (lf 6107389979) (lf 6107389979)) (node (lf 17248559293) (lf 1062957271447273480) (lf 17248559293) (lf 17248559293)) (lf 1941613) (lf 3309875)) (node (node (lf 6509830169) (lf 9298023803242437673012) (lf 6509830169) (lf 6509830169)) (node (lf 8634058123378647646346) (lf 81370840072212) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 68727597867061) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 7896125307828606435400) (lf 1466531) (lf 1466531)) (node (lf 13758931085) (lf 9002857866071852417044) (lf 13758931085) (lf 13758931085)) (lf 8121147447)) (node (node (lf 42333143965709) (lf 1117004865827602499) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524299827) (lf 1004410480452206634) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116066455) (lf 12616957990) (lf 135804116066455) (lf 135804116066455)) (lf 1056891)) (node (node (lf 10182836929063844724740) (lf 138548935098396) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029082) (lf 81366276538376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 129755526299716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375377)) (node (node (lf 10478020867438799962124) (lf 123158724870216) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13758931077) (lf 7231790286609372577804) (lf 13758931077) (lf 13758931077)) (lf 1957999) (lf 3293509))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 129205167055019) (lf 105012755791880) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101190349) (lf 1098959680724336660) (lf 15101190349) (lf 15101190349)) (lf 2039929)) (node (node (lf 1140973579) (lf 119856431841296) (lf 1140973579) (lf 1140973579)) (node (lf 16443154581) (lf 14966816828) (lf 16443154581) (lf 16443154581)) (node (lf 9224371956382669815962) (lf 107763548586026) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023663)) (node (node (lf 3691192343) (lf 105564793733166) (lf 3691192343) (lf 3691192343)) (node (lf 139101174472891) (lf 108856349065224) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274567) (lf 14093713490) (lf 7047274567) (lf 7047274567)) (lf 3391773)) (node (node (lf 12684861581) (lf 131955757547606) (lf 12684861581) (lf 12684861581)) (node (lf 127007083520135) (lf 6936777489418304241676) (lf 127007083520135) (lf 127007083520135)) (lf 8855513644349823500462) (lf 3162451))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 13355901063) (lf 13355901063)) (node (lf 16040452239) (lf 882782499154460684) (lf 16040452239) (lf 16040452239)) (node (lf 1008919579920498832) (lf 1098976173398310948) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 8255266907)) (node (node (lf 7600842263877932630150) (lf 105563317338136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953510041) (lf 13557555274) (lf 12953510041) (lf 12953510041)) (node (lf 16980222109) (lf 9002902918560800620594) (lf 16980222109) (lf 16980222109)) (lf 17249050873)) (node (node (lf 13745439023113) (lf 123157382692916) (lf 13745439023113) (lf 13745439023113)) (node (lf 516143) (lf 945853783786012680) (lf 516143) (lf 516143)) (lf 8255266859) (lf 3162407)) (node (node (lf 1564827) (lf 8855274920576303972398) (lf 1564827) (lf 1564827)) (node (lf 50033081294923) (lf 115458116829196) (lf 50033081294923) (lf 50033081294923)) (lf 7718199347) (lf 3408225))) (node (node (node (lf 5033287691) (lf 13423370312) (lf 5033287691) (lf 5033287691)) (node (lf 32439150206995) (lf 1098983322371915796) (lf 32439150206995) (lf 32439150206995)) (node (lf 2007251) (lf 13556596772) (lf 2007251) (lf 2007251)) (lf 14020102025498824900668)) (node (node (lf 5570207763) (lf 9150449835259330035736) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487963) (lf 16376127604) (lf 33539064487963) (lf 33539064487963)) (node (lf 2105569) (lf 111063291478076) (lf 2105569) (lf 2105569)) (lf 3318163)) (node (node (lf 12550643867) (lf 113262180548666) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 1062958370958917640) (lf 581699) (lf 581699)) (lf 62129722662989) (lf 3359035)) (node (node (lf 10805813401) (lf 9298077846437966217268) (lf 10805813401) (lf 10805813401)) (node (lf 42336231399437) (lf 882786895388786708) (lf 42336231399437) (lf 42336231399437)) (lf 139104933028083) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 10773348927598900822020) (lf 9150503904843137646664) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758931085) (lf 882786897804951572) (lf 13758931085) (lf 13758931085)) (lf 7986798647)) (node (node (lf 9887797112474236461066) (lf 7526956208386795044880) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 33538661720085) (lf 93465468461098) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553853078) (lf 1062957271447273510) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1007735)) (node (node (lf 12147925139) (lf 8264952078723155656732) (lf 12147925139) (lf 12147925139)) (node (lf 35738222026805) (lf 891794094777597960) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258149) (lf 9003074065242245660740) (lf 7047258149) (lf 7047258149)) (lf 3490065)) (node (node (lf 103914386186389) (lf 113263388508236) (lf 103914386186389) (lf 103914386186389)) (node (lf 47834058006599) (lf 8707529812508821061644) (lf 47834058006599) (lf 47834058006599)) (lf 7584210991) (lf 3260743))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981793255562) (lf 122608700391432) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174932169) (lf 311332) (lf 16174932169) (lf 16174932169)) (lf 1693419988264583272)) (node (node (lf 5301723147) (lf 138548129792016) (lf 5301723147) (lf 5301723147)) (node (lf 30239992635415) (lf 1004418178778546244) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794253) (lf 134151828045866) (lf 1794253) (lf 1794253)) (lf 9445859000902036996286)) (node (node (lf 5838921751) (lf 123156980039726) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472885) (lf 129749620129800) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040911047) (lf 134156257230956) (lf 16040911047) (lf 16040911047)) (lf 3359007)) (node (node (lf 778273) (lf 136354072559706) (lf 778273) (lf 778273)) (node (lf 7896134315035445444742) (lf 7453331359479384997900) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1657386792662171752) (lf 3342675))) (node (node (node (lf 40133852209157) (lf 11677491246) (lf 40133852209157) (lf 40133852209157)) (node (lf 1433745) (lf 9396019212) (lf 1433745) (lf 1433745)) (node (lf 1080987069563076752) (lf 103361072824356) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 16980599003)) (node (node (lf 1224988445433233416) (lf 117657945423896) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1581237) (lf 14094426194) (lf 1581237) (lf 1581237)) (node (lf 778327) (lf 945853785262669874) (lf 778327) (lf 778327)) (lf 17249018097)) (node (node (lf 10268893333) (lf 102266795671606) (lf 10268893333) (lf 10268893333)) (node (lf 1564847) (lf 882808885621522440) (lf 1564847) (lf 1564847)) (lf 15906726091) (lf 3326247)) (node (node (lf 1564815) (lf 9150593962542034059310) (lf 1564815) (lf 1564815)) (node (lf 58829979639883) (lf 1062926485121990668) (lf 58829979639883) (lf 58829979639883)) (lf 16577880275) (lf 3514795))) (node (node (node (lf 10403029131) (lf 14631067738) (lf 10403029131) (lf 10403029131)) (node (lf 102816485367955) (lf 111057050353700) (lf 102816485367955) (lf 102816485367955)) (node (lf 2007237) (lf 852004) (lf 2007237) (lf 2007237)) (lf 139105067180221)) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 1099008064269221996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 129754989428796) (lf 942187) (lf 942187)) (lf 3383707)) (node (node (lf 12550627467) (lf 109964048269376) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 111057654333448) (lf 1630403) (lf 1630403)) (lf 13429788193594314408012) (lf 3350935)) (node (node (lf 10805780625) (lf 7527172402059630149686) (lf 10805780625) (lf 10805780625)) (node (lf 1495254455082893324) (lf 765693307493105684) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 16443662517) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 9150593979034708475980) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339945998) (lf 891794097059708948) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16712130775)) (node (node (lf 112710479093893) (lf 8264843985735028801552) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685058227) (lf 12819251250) (lf 12685058227) (lf 12685058227)) (node (lf 12765696389844703002650) (lf 13556596774) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 115457138689183988937637950)) (node (node (lf 99516339626117) (lf 8265006121918684200988) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570860085) (lf 81370839941128) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 134153707094086) (lf 7852564549) (lf 7852564549)) (lf 3293461)) (node (node (lf 88521223348365) (lf 131955086458956) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 9395535884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175194343) (lf 3260747))) (node (node (node (lf 13221666949) (lf 1134996725959720976) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 778248) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101173961) (lf 11408850980) (lf 15101173961) (lf 15101173961)) (lf 17249018101)) (node (node (lf 9731956875) (lf 8265123208911926280208) (lf 9731956875) (lf 9731956875)) (node (lf 11437512784544503480342) (lf 107764958167108) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843405) (lf 846774593460338738) (lf 1843405) (lf 1843405)) (lf 8658067553)) (node (node (lf 14429659287) (lf 100067638165556) (lf 14429659287) (lf 14429659287)) (node (lf 1135012671898730676) (lf 6979633160) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 66528037642341) (lf 3490079)) (node (node (lf 778255) (lf 138553498501216) (lf 778255) (lf 778255)) (node (lf 1646665) (lf 9002857861673805905932) (lf 1646665) (lf 1646665)) (lf 16175194349) (lf 3490135))) (node (node (node (lf 9740205143286557491204) (lf 12215148598) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1581201) (lf 81370236092436) (lf 1581201) (lf 1581201)) (node (lf 12470404365078690807826) (lf 909834881834975268) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16846119099)) (node (node (lf 9731956877) (lf 136349643374616) (lf 9731956877) (lf 9731956877)) (node (lf 2039989) (lf 1098993770618060882) (lf 2039989) (lf 2039989)) (node (lf 1827031) (lf 7305793462074738245692) (lf 1827031) (lf 1827031)) (lf 9482761497348356702400)) (node (node (lf 1946378251) (lf 117659958689846) (lf 1946378251) (lf 1946378251)) (node (lf 11806492703664705601568) (lf 12616957960) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16846250187) (lf 3359023)) (node (node (lf 4362346525) (lf 7527136372163099492404) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385788735498) (lf 846758097832935444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16309182643) (lf 3228003))) (node (node (node (lf 13624270987) (lf 16107044931) (lf 13624270987) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 1826852) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134154513055892) (lf 134148204068900) (lf 134154513055892) (lf 134154513055892)) (lf 17249050861)) (node (node (lf 12013756563) (lf 109961632350236) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 846753699786227720) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 891820485338775620) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 1286173) (lf 119859653066816) (lf 1286173) (lf 1286173)) (node (lf 11953940561512800755778) (lf 1062964968028782600) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 139104396091621) (lf 3473729)) (node (node (lf 15101075617) (lf 8265060184905422045248) (lf 15101075617) (lf 15101075617)) (node (lf 15906480331) (lf 7453286327881157722132) (lf 15906480331) (lf 15906480331)) (lf 16980549861) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p23831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a640a81688dc3205437047af902a1eba34fc82d0d3d1f8e418869e8fc320a434f47dd905e1a7a3edc82b0d3d1d06412869e89f31f8427c473f8fba13e239ec7db09f11cee3f284f88e6f1f8c27c41c18e7e0702397c73d03811cb63a081c08df71cec0e046f98e6e07020b4c72d02d1012e37c804a8de31bec02540078de2001a376c6ed000d1ba637480068dcb1b9400346e18dc2001a275c1e109a613ac3e7881d0e5e05840c6881b0c9619ac3e688270ede0a5417ac34b05e90bde1a582f6893f135424f448789ae121a244c4d70911108626c842087b70dc41ed43d986e20f62231c37308c5139626984e489cf134c273457f841a15fa702c1ed09d137be1a98dee9b9b137c6e64de1841a37826eec3531bb9380e0f58dc49b3f1b346cf47df8aa21f7a6dac3791b6936de1bc8db69b7b177c6de4da586f236926bac36d1ae9380628e8d809b3b0d2c6ce4dab86f236aa6c7c36f1b1d36561ba8d949acb0dd46b24d5b86a6356a129c35704a510b6270842c846708341194237841a08da11ac20d04690e4e1ba839287d30de41f443e386f20f8a1f0c37907c135161078d44858f0d54163431386a60c4a186c35306190c2e1a9830a8473083411c427f841e09fa141c20f050511ae1bd846a87770ddc1dd449789be125a24ac4df09290a1e10782868503083c1404285841e0a1211dc20d04750ef61bb83bc87730ddc1dc43b586ee0ed21dbc377076d0f961bc83e487cf0de41f3449189be1242249c4df092512be26e84ae9a830de46a04dd5841a37526b7c4df1add364e1078d929bff054c6fec7d10e4b203c3924dfb8232056a39cc739038137e601b83848eb703bc3ad47bf8a0a181a3b5c7d70f7d194e407876a8aff092c03e82368afb15f42bf850e8193083c32c8653050d031606480c500450e161b6838489d3134c36684e89bef05840c64df582f202fc0ec4df383c21f640c687358f0a1cd26f8c1ed1bc537be32c830c9bdb08bc18644ed89a613b26f5cbf1191e06245d54de98b3e16742874de78fa22036407880c979b0fb41f98bcc8eb70db401b810f0eb60e126efcddf121937961e584230779378e26986cd09d236841b04de186f2158c2874ddf930a0c644b9430f86a60c3a139c20b04e5377632c830e9b331b446cc4ddb8fd61c063e587009bb302cc124431186a60c426ebc3530cb20c426eac563010a08e22d5c6bb0bce19aa113c20900d2089a2d3c5ab0b4e143a6e9c20900d208aa6e8c3cb084e0ef267ecdd11a1a0f1467e4dd1878e0f0c68d4dcf878e14541c24dcd827e12526e5c033070d37260e181cb02b51f7e104807304550e1e28d83868f1f1f2c3c7475f81de00d414e8d711ace043a38fc7cb0e3d1d6e3c887218eee1c8238ac5030a0a1982309c4fd09fe19820aec1eb0d92134c2cb834f01660bac3e687d3104e1ff439b875f104a1c543fd8dc70492036406d85b90b76088c298804500d2009c2a5851104561d743ad87cb10161bb43ef8753000e13e411081330c26070434f815d0c860c426e3c597069e02cc123435f8d820d7a6e2c4d30d9213aa6c1c5191b05370e28e854b041201a46c082290eb21d0a6e0c0ab0d9e1ada6abc5cb01da17b46ab82748ec720543b14dbf933a15c44df4dbd820611aa15ec34d057936ee37f87889b3f0d246cf4db9805a0e0a6dbc07b07c536d60b8816d07c536ce413875e9b63134c275818b1b5f1f3c6d6c81d0e5d354e6a987a281571954329850e814f029c00580aa9b5701ec1f24da9837603626d3c1630941369603d83e69b47134c0f68d9f09d636863c087d58fae1f526cfc1ed06c53676328816705e9366e1a9865d1b33167435b4d9789ba0d4c32f86b69b2b00fc1c94d938bbe040c1414d91852a03b408842158a2e08526c7c53500920e8a6c6c2131b17017440bc7450dff205c37f4d8981ca02926c3c6590d6d36163f8874686ff0db41bf4d838cca15e26c0c2050062085a6bfc2050532085a6bec36d070d13d633284f48f171e2c3f8c80b0fe135ee14c8d798cca17b2377c78f0dde35de3a582128dd71bac40285ec8f371e6c40a87869aeb147c01b83869ae703bc0884d718a420a7410b4d6f8c56052424a4d6d83c207042748737104e1f326b5c3730b9203bc2314d698222359e3a4871d8fea1c726b2c03d0725358e098860d02aa357631c857b8e521f5c408457786f2357227ac57b09ea15da6b0cd5f02b2049a6afc0f503b2055c0934d5d8ac602141f24d5b8cba0c3207bc127003203d407180a081eb03dc07a81d89ab313342c44d578ec620544014d4389c216b42164757841e0aa46a146f38de61d5a6aac7550f331f2c3cc4d53904e1fda3c9c8150f351b8e37187928eb320543ac4d51827e07623d9c6eb0f651fa629783a08dcf1b9c3f447658dd61d926a7c6bd0b751d4640b87508e9f20543a74d4d90161d6a6a5c7d31a931ff438a458d8286051c01145898b1a13f42c44145828a05040114d47827604e401146f78166036a1b0c34906c11bd62cb86c909aa02cc0f584eb0f9a1f4c37b86f50f821c543fd84a101b20fc42dc4d45854203e41414d4381f217541414d4182da05c41f34d3f87e6338269ec3c1078e2db2109c205042534ee5d78b9905262efa1c0c36d07012e2e69d8d3d004e00ac5c54d3d9a762c3c0188af89a7700a4017803515f5) (q (ReplayFast.packedGroup 6 0x18bc17443a3878a14bc02383a29e13359c10b4f078b9e03cc2304f05842e3c0e2f58f018fca1d2277fc5970b713bf63b487789c671b2c0f48e328fc71e0c3f14efb80721bbc1bf4e6b8bba39aa77cc64b0cd93bde2948d649cdb02f47364ef5827e056a753c1eb016a3a9c2764ef3808a00b402f8dbb07013bc609886c51ddf079c776c1530e4a1f4427640bf817e03040114e1d9c3a0d8a0afc08d02be063a775c1610c960bd2774c629058d3b9e3668e789dcb07ac7414ee38c3204dc15f4ee1826218342434edf882a162276ec74d0e753b6e13385e105653b6629183849c5f0c84717476d8eda1f6276bc5950b713b566df89ba9c2707840b18e129da704bc30782be9bcb19246f24ed183ce05520b5c60d0c6904060b581b081fb040407e81d89a4f349c5e983ef1a1d3b3e2b889c49d9b23842b888dc9d97048c0d84ec98d8a37f60f38dfc9d8f05bc19881b09d8b07941afc32506bd394636086491ca13b0e1a9816f03b13b060b783109cf7016473d4e9b826e3a6a75fc0791d7b156411b4e1b83da386a75dc1e91b8e1b2c6d98eb98ef20d8a2bfc1cd0afe0c4273fc1dd0d7a023c73f47f78e821fda6d4c1dd0e2e1ccc6d44eb79a96036275ac1130236008a397c72f01b138fe0f58e3f01b53ace23284949d6301141104eaf80b20552756c56104713aae08681db03193aa60f08d7a9d4f107c752c7a90fa53a8e3ff85b89d4303e413f4e9f8292125a74ec13f092d379635f8de49d37186415e4e4d802a049a3d3ce4d0f4d3a6639687ac9c5f05843258e2f031d3a5e39286fa9b7301142988db89d2b00ec0504d99827e366217bc2f709421ddc3b94e938dce1cfa748c70d0f213a3e376875c9d1b14e41dd4e8b8f7a1f42744c7c30f9d3a1e1b0818f1d0b1ccc3c04e83816a0362740ce41070939fe2b88e648ecb1ee43e684ec8dd304b409582730eca1ba272bc1611cad39f60b5816d0045395e1908e569cf704bc0aa472f9a921cba3d2c7c30f491fde3fb85b89c8f391c06d4e7983d613b273bc1ef023237240d846f582ce194437a4e75813215e4739c70d0fe539c631186b69cdf0f3c736c59b083d39ae2ec86b6848f166c1234e698dce1d12733c65d0621399605985971b4d398e0b08319031d3986193835e8c2f0c8430b4e5f8166036272ec3271c71396e05980d91a921f4c7014e5982c2395e32582f69cab156411a4d5189be3542729c6c11ca30d843368e4f8fea1dea726c7bd0911392e02c80da8e0f1b9c3834e0d9c1a16e2724c1eb00b237f62768dfd02a938862cb86cb1c41391e39287129c8b06ec7194e43842e39063a687909c7f352c2764e3d8ca20f3c2504e3b817a108271cc1df1bc512be32f84ae9adb186409b84888c2f192c0b0834b0d7e078426987cd0f9e1dbc6d687f505ee0bd40c6818f0cda19ac6b680690a96172c076808f0aea1fbc3ac87630e7a08a413986170b321d0271bc0b508420f142dd4e35816638ce1b08e1d01b138867108e319c2216e2712c5710d7a058c32483cf0cda389425047399b5a1ce2717c66d0e6b1cd44114731831e1cc406c4e2d838e074c0ad4e2b82620552714c595083d389e32484a09c4b1ddc41047c98a3a1cae7008d850af116f639587c88b6f16f434985b69c4707842764e2183be387e36583609c3b1c5c3c04e1b8d9a0d8270ccd4901b5385e3fd85ba9c2b01ec0544e13831e36bc2764e118f062002707c7290f0138362768e0b8faa1ffa6d1cda301b538263d1870e8493166c1244e07831e0374398cd490e6137d63d9878c9bdb104c0534de589da19b43fa87ce9bb3380c6e7cd4b01b5372e1b283449b731bb439b4da99b52063a6d8c1c10fb9369e06c85b91b471c644004d99874a125a6c8c6491009363605a80da9aff05243158d6f08ce0b1c08182849af71afc27647758eea1f626b8c1030bbe0a126b6c66b0a3219b20aec35302b903de01d80f686f30de46f24d5789a635b2418c20b1aad20be0f08db0905b00ac6c6482b8a4235ea414c3491b45209e26e8df4904b0d5c6f6481d87e6372a40dc02d1b9d205632a8d98901f0d3c6ec435f86920d7a3afc2050ebd0e1e1b6838690170db46dc480589aa369a3f4c36f0fd11ff601a8d708faf14846bf4215840a08523e5c0371b211f1e30e864086c70d241b14247869e091a115c209045508a6104822887bf0dc41ef478583d21bda1cec36f07390e8e1b783a2857f0d3415f4221840e088210fc207043d0876103821c84930d3c12443dd86e20f72108c2050421085e102821684eb082c13a435d86920d721adc34906b50e0e1b6838288c30dcc230439f86de0e7a1d0c36f074111761b9845c88bf0dcc22f449d89aa1272250c4d50941107e26c841e8937135424d472d8f0a1cb23c1c7850f051dd63c287748edb1e143b6472b8f0a1caa38cc7850e3107063eb81c08e671f5c39947ab8fae1eaa3bbc7d70f8d1c5e3eb87168e531f5c39440078eee001a3a6c7770e991c363bb870c8e071ddc38146ed8f961bb2385c7cb0e151ed63e587b48de31ff437847fb8ffa1fea3d4c7fd0f511ef640787bc8feb207440d47c3903a1f0a3d0c81d0f411dc640e87708e83209c3a046f9904e1be23e0c8270f811ee641387b88f47209c3d1476f904e1dba3b4c8270ed11f963fa88048f3b202c3ce470990161c2239ec8150e79) (ReplayFast.packedGroup 6 0x12a078c69f04ce00240068025007e0e343ae85630aae151c2e48373040a148430a821701de03c43a18749146628c45908b110eb21cf43f2882b1b86374c2f685eb0b32192c35d860b0fc21dc417a469f807e2ccc30a80f301de2c4a30ac52100120034012803f071a1d742e485570ac6085c3a487e50bd617b435d82050a8e0dcc3a1873d0f5e140c231846109aa120432483bb164a2d1c30a820500d2370c370834f0b3204d405c821b07361bc434f4b2596922dbc034839b0dc11d763ae87b58f6a0a4c14a8b0e8f6b2c4c14e8b288ebb0a242b185570a12140c2e48373050a0bac7bb8b0f166e2c9c077820900d23c4c3ae87b50dda2c94230804909020eec5974f778ac6155c14e852116422c4478987591eeb1d0c10944518fe211426bbc70b1aed3dce28482389ee30be46ea4d699ad238027b7c3bb162d1d9e3da87669edb0d9419f4f698d163da27b5c29b031235ca7b4c5590b153d9e2ac85869ecb145c1094f638b86161a7adc29703123d666b482169e67158c1f345759cd2084a228c54907e20f7479984510ae93cce03583f101293cb61b980f100ce1b82795c531008a087a1eec06b0a920f72517c52f078a011c1d04807853628bc0c488070e3e35ca784c3c51a3935e632c868c954b14c47584a998a5e0f142a246e58ea21b921eec3f107b929be1f983828c0318043464a63810602141884a6189fa13ec21183b914bb004c1f24a4b806200ac5804a4781e60a2c13a8f2d042d29163a8874480db29ec0378ab900da2a7c522828b0522298a522c52300720db410b874b0f1e2b8c40d8a3c945b148c01c821680db29ec55c8523007201bc0368a4b148e03b41488a2d14ba3c247ac4a2d8b960a440768d7880db29ec55c806f00d91ce6409863482bf0d4c1a88f2a80db299c7ad8a611e1a0c54291803906da2a1c1038347153e03b45378a99145a085c3a1874b0e3e1e3c088810f1afa076c5228045029e1b8403680710e72057a537c0ed1e6529865378a61053a2a927adc2ad15bd3d66156835306aa0d44088810f02fe05341a085f905d13cce2e58d789e5b1d8c3a14d79806a14846bc82169e3f077c7434da581ca029a6bcc35306a22bde3a587490e3e1f940888f1f0bd929be149829114dd2bd63778d7c95bf0d4c1a881af0d120d0256ec3ed0a9215e2002c00504e92b562ab858a958b0c6c4a148138f06204a203c4071e592b0e363863510262afe3c18362956b1b1c1b14ab1864e25d251ac17f067928ae158834090231bcc3c8471b8dc21c6a054c07b035602a211dc74f043d01be53d806f0a462ae2037c811081208ec7918a6715ba28d4515803900dd28d651a8af4954f003400c80a49537004c0524a8d801a0064051478b9afa1e2c2ba4a65835e029a526c0e91eb501be14e806e946b0d4c1aa85d505460a02408c23b157d01be10b85c901de0dcc5438207068e1d0c3a587490f5e1c7c3f2846108c635cc08785eb0bda1834098864902c6076c35d86391ac62044022877703821b8403784a0945f17246bc440986a60d5420445c78ae2369a2dec04500bd08ee1a98355047610261508ea08477299c204803906da2a1c2988f23040e08ec10a87430e961d2438f878f0fca171c6ba881b15ae1ebc07785c91ae6043c39e846108c617b40ed813107a2192440285bd02a9171e01c82150e961e3c1b685c7103628ba2e3c039042a1d2c3c785c71e1a0db440d8a348b8f00e410a874b0f1e1c7c2e38f5901d204446be817f07d629322e3c74b0f1e1c7c543853106a60d5407781111afa05fc1f585c7050e2936006801901ca028a2e3c5c70baa293211dc40900722a1c2988f2306a60d541ab8289053a09fc14080e90032171c28485d50476297454c8adf042629361b68a87040e1d0c3a587af0e7a1e3c231854b0aa235f424c8af715aa0fac6d2440984ce0d4c1aa840905123a8454d829d14c910267918ab506e629345438531040e0d4c1aa8357154e09fc750828101d2006453285c70a1200d411d8215151a1d0c3d7873d08c6152c2a8849915862ac42048da4954f08445268aa71e662b0a553c7490fca2a9c1518ac4954f3c8c55a85c9053e20ac5534f618e9a08426c2cd850ae93d7e29785429ebb142411d4f5b81de3d661a983551e460a1c2ea8ade8f2f00b41c28dbb00b91cde3cc87368dd71bac3cb4f57811a1b8237dc6530df53d5627d85030b0d3d4e07986e08af704c40b5857b02a53d462d885429e9f14243034f0b829a3c2a7a6c56b0e793d2e2b4873c95370d4c1aa8ac51e322a6a7a4c06901293d1e01c8e8104253d161a983571e87158c042823a9d273a4c2a24f418a961cf279fc00907253cf628183e49d731da475c4f3b8f661e5a79cc02b0429205e40b82129e6f0bd43ef4d6781da0a446b34451883203442d884509b4b155c6d24f358026028a799c35706a2170c07282649c87390c6be4f318e9a085a797c4230aed0e76297839c9e5b128c6d24f2b8d1606bc1a14f1f82fe3c7a794c7490fca17a2793c33b11f93c9619089689e470d4c1aa8f218206177c1434f1f8cc60d0a78ec2170dd61d22384c70901293c361a983571e193c6e1a983571ca906a60d4833c9e3317541404f1780d2026278ac2ed1e27152c6e947098e121d1a788c35306a20cfa787c68b06813c3603c82329acf043c6b382149e17))) (q (ReplayFast.packedGroup 6 0xff453045b58c1e16d431c8c5f901a1fe24bacc5f064a0c5c4ba4c5f92d20c7c4c34bb7976e0fb45da4b9d973a317c1f88b9a973b0fcc1f68b9c9f030c8c4c14d2d87de2ef268bc07901492f6668b8d2d07de2f627bfc0fb05053df60228f2b15b601727bdc1f1036109d62e580ed04e9379e0768de680b700ac02d4a478b9e291a6b4c0311ad111461f684509acf00d46b34e7b83c639ea71ac1e91c6913ae18f84ea90630a544184e5b83d6396a7bcc03104252d162928b4493f700cc4fd404b86a6012a7b5c02f1ed52b7628d8adc9e4f0cdc7934e6f817a39ba71ec1671c79397e0f48e5e9eef148c7bb4a4b8072292a775c3211dd539860ef8e60904b1974412481d86da207240dc36d10351ff610287fc9eef00e41c14f75867e0d140b78312946f145451b4e438a46390a7b7c0690a9608a274fc62b1d3d3d9630782bc9eb713b475284209bf707bc6fd4f59809e0eda7a0c53707713cfe02681d899bb3374600828b17c9337614b828d18953086298821e97fb2ff4149829118412ff65fe829d199d30be6178cdd053a300a617c293052230ba02dc81700b53cde73582848187138406181d89e6307940a94ee383be07a40f288909c6f165405a87810efe1c5c3d587fb1c6e036a74cc5a50a1d3a1e05a85950841398e2d884549cb30ff404184ab07cd390e01c8e429c8b1b3c3204e1782c607840c74e1383be398a705c6c502d5379e2e582728ecb1b140f387651dc1374e15182829b7b17543034d9d806a3d626c3c6c51c25360623986409afb132c226400d803200340504d63871202925bbc02b1ec92dbe1e4845496db00d47ad4b458d0e1612590c46b08fd2b6e3a786fc959b01e411b4ac780f2362255bc2090a223d0254ac283062513760a98e0f06c112161318588883b137420e8a6b15ce2bb426e847908e2121456d85c908f62bca242cabd090a2a541b685110412152c40e87870e7a2ace2988a8a955300640934a9d808a20b2547c25304c92a1607c812681e703cc13a4a3988f629aa51bc3c71015201e1b282ab0689137653584dd14fd1bbe2ac823889bb11c423d803115ce145c23c84dd0dde2b1a26ec03115ce145c23c84dd0ddf1bbc40344dd80622b9c10284dd08f22acc55b8a9d06e201ac079829316421d0c3708a85008a28da403cae713f628e226eca7f08f611e457385170062084c3a5878f100e0a8426e8a39959a2acc51c83731035137628b803104261d2c3c787430e9e081440384dd09c20dc44fd8ac7156e2d1451b8a850b921cf45528551056a2a3c75082f915520a644a683d712912dae0f686cd06c636847024b5b89be138479f83b6969b3a6420f4b49816a38fa5a2c53115092cc62ac8584964b382c2dc4b218a2e3602154c5d501f20aa41424b13809214d41d04b1183ce2bd63628a3389da379c31c4a318262079c35f8eec93f70fbc6be469386ca0d0a30ac47b0d19121626e84e1010a158c1f444838baa0a1220ec3ff0c29106e2428483083a106c6d840bb88421a4c27640b7816e02ec370482b85f20cfa403c4df09ba19b23f0c2f906791e2e01c8af4848f02f412347738356029a3b8c6cb0b2a07a4378c6f106c51d763648e030e77382c2dd47238d960d72378ce170efd1a7e727866a8cdb0dec6de461589ba13842ab83e08c17023c0ee86bd064e17ae7228e868b33183409886c706c61df439287bd101a055424483c50c7114ce32f817b062111462a4838f8a361e2a09ac6350173379c276404b8da2361a012cb3300962e1c2e48025040a148405c8135053a3d6c2998267071e16643fe87430e961d243ac87af0e3e1f942318d730bda17ac0c086bb0c9219b441088190eee1dbc79b84a0871f0a742e4838f071a00940058e010e861ebc231849907ce0a7470087430f2608142288b748b3314cc01280b9170e148409a8f5b0096002c5a3823905f22d7a299c0b9170e04d401285211eb60a7410285c90ffa1d7c3a1874b0e921d3c3b187af0e3e1f9423184611ae617b42f584d50262061c0c086490d7618345a8827504e60d2c0aa87230ed21dbc3dc86f90e823b8c72c8489047e14cc1ccc049043d04d601f8b1c817300fc05c404b807e012c05cc0ef1639012e5c380b90b920e3401f80250012012c5878b19040a14840358f750a06151c1b987af0e7a1b84230848107363dba025cb33170e148402582950416151c2e4802506e61ff43af87430e961d243d7873d0e3e1f942308d730bda17ac1cc81870d7614bc6b140f18b861622025c1351666148414e804b01e202e42a385c9004a0dcc3db873b08c20e64297839b042e1d0c370806b16ed0e661c680090a0612041dd8b6c826b00945998521053a3cc2078c20504122cdc2ac8b268097012c1028b32809714642a385c906e603c439e804b004a146440380b90a0617241c7838d00120dcc3c987af08c6118424083bb026a0e64370839b165e2dac228c5190ffa1d2c3a3870b08a10e660358b31169a2d6c5a28b6b053a35a417c8399011a27ea09ac4d50f260d2c6ce865102ce1dcc3bb81350dc201ac2504135826a0e6c5978b6b053a35a41ee818701760702025c0250a32201c2a385c906e608242cc804b0e79166610480f18e861ff4599404b80d208243ac8dd3009608a205cc0f11665012e1b987af0dc2118c23081350172086c1cd8d9d0ee2) (q (ReplayFast.packedGroup 6 0x1f4c3e087fb1e4e25e44b4897f0ca2361c40285b8940f098c12f84b9140e1dfc3fd87810eee1ccc2c78df1121226ec816899d136625c43288e13100b0fc440244e989d240027fec1e51235374680a8dd09c1b0c644b6460188961304131825f09d238344bb844d0c020c547f1cdf1131d18062d485a50d561a9434686010bea3ff2706c4c104c6097c2668e0d1fc5400635586a520013f8e266858f130a260480a86c513061cee6e285410e753836274825f04c6130435586a50c061a3418a8df1140e26f41658df11c193bee2a085ba9c1b1df44068fe294171abc29b85df1ff5281e81290192055246e365836291df148c77d405780ae0552274c41105ba095c13185530b0e246c21e82df09d2097c2b384cd0b1e23bc4c090150d8a38344c148ef91de282c503903383ce40a63648e0c89d31334814826304be0b7c16e90250ace163c27486c706c61e043bf87d50ff616e427689ba89d340942c784e9205540be8178908a063384470f502f863225c27f9cdef1fe63772815d025205513a63c0877f0faa1fec2748a27205b1b2c2dc502b86c61b2c4e04fe38d8e25844c78fe3137540a613182570aa6111c2c3843d1235409e1bb83750795409680a81e503be2312081c10308fd395e3248163093d1dd675487751cad3ace75984d0a03f1abc80f4e0b8d8a02e605c8e0a9f33072c0e980871a8d3d967b281b905e934a65ea83f11a5108864098f98809301241104a098d8e282239ac3290e69064e0868192a047179c35d81e906be204c0b5489d83ca076c44e4a338d8a18345194fa58c1e3e92810c3b300a1407e2138e9c902f205c02f4b21896e2c8280ec3a900a13cd60048f34978f2f1c1e28bd081e7172c0794a098d76282280dc039006a305280cc6c706c133be5dc8cef07de338a60cc3ef183127e63a78aa4924317541414317862e27944fc831d1241281636286c714093e963638fa4818303040285017802a0ef239cc60d0e713e9e3638fa6a02b07b40f081e711853e7e7cf8c76a02734441498cc6a02333d467183c716bd3fee29b83b4923713ec48d4dd191da076c48f437b8baa0dea4eecdd10a6e0f2a0c9c3231ff63a140c9491b89fa16ba18bc31712320c644ee431786460c5c48d500f80ee01d40ec500d81fe0bec13f4d3d8c1a0e5c69e8488a017157411b5009810207626abc1371aad0dee1bd847ea00f0f1c58350058d7613b2801c129058d1cd632481630e693f5e2f386c51fad355e0b18d568c6f317c31b48098aba08d2379c6f310111dae3b58780a003180c3464fff841e0b1a7fec86f10d6143a7eec1fb0892167c2d086af1fba3a727fdc1df06460d827fcc0b312693fde28285090b5d31ce086832303b60d843be87810e4a1ccc6394735831a1cd42d548fb91f623dc18c894091f70c8c18b88fa9fe705dc11b4fed8d7e04347f64ec59fe60b1a39ccec50bce1ce27fac46709293fae35d81e11fd53fce0e583129fe300ec0934fef8aba2b327f5c3291fd53fb60ed84ed0fa21f3c3928dad18e731cc0a94feb8bce3f5e7eb84ec903320643354fe98aa6161a74cc5a91d313f9e13c830e9a5b242c19389c299e333c46968ce69fcb0ca447e4eed825e079c7764fe38a82025a2efc4950922051c1dc437b841e0dec2ef850e908f210c423850e91072204441850e9fc30a6c63d4c6b852a312a3d3cc6b0786318a348c0b50f4d18ee2338dcc8c6f18ec34886369fbf119c6b74fdd8d5e0ed46e684711de9139635f84e4819f033c0ec4fd98bce1b147ec4fdb83c222727ecc4e51faf1f443e7880d0fea18d434b85aa9fab01f411b4e3d9c7a1e963d28e6e9fa7079c0978dfe9fa302f43d3c1370f4d3f3e32481630cd61cd40c647a7872e18643d34fcd864e2422337c5e70cdd3f2e36284ec9f93023c47f4fc7803200540674dff9bfe139a7e2c149058d3f0e5fe8be3078a06ca7d4c43f0b1137ce35286af0c8130be6f984ec97fb30bc5fe8fc318fd06ce0d98fa88b6b15042da4fc3852a0a7462647a78f4e10827e0c1311f793efe0978f649f7b0e5c7ddc60d09113ee636484e497fb30bc5f34be397fa2f8a69ec1bd084133f667e8d3c98bb0f1c1e28c5c9f6f03d40a546b38d6a1acc35782c7060a07627dac38b0c0a14aa74bce9702a53ece1918df09f630fb41c34faf80562ddc1e280471b151ca63948154847708ec3a143998a6a0e62695cd2b17ae0fbc6894fad97e20a446444f9f984e0a4466c4d7781fe3e7a3dacd3317a20fcc6864003806235dc00141b38f6a2c8c1488b54832306440d981928c031aac352860098e706e40c644eb8d7e13aa636c1af06892f8e6368be3052a311a5d1cc6517460fbc6394de583ce37927d5c17b062535763078d5d1cf53ea63da8b389dfb1b1c0f28efc9f4f07947d2c361102618e27d1c5e702d534f65c18d3d16c93e865b88b8907822da27cfc2fb05093e760f3860f025e1b1427687d10e4a194c4068f6502a60a5431a4f9b8dfa01727ccc6bb0bce18d27cbc6c503ce13b27cac759044d363e1f6880a8f331d543cc8d8e9f270fc420f4797808e1e5a77eced31dfa0d822dac6c30b693e460148b2c9bc707946f14f8f92aa15c44a34eed821a3bb27c6c9790ae2261a7c5c39709113e2607c82829f0f03d40934f859bb6017204dc0fd08d5025e30786388007026c00180969f07) (ReplayFast.packedGroup 6 0x148c3eb82ed0e86291c3ac8ad70fbe2b3c2ab840684e329ec0378a9f0526086c574835306ae09c41548a551d7e2a440d48aad05da25020d4c35306a206a2154c06f153e0a4c01c852305522ab472183ef159e3d1454882ed148e11c456b42a984362ba41a98351035a3c3a138ca7b00de2a7c291821b15d20df4533806d01da2db4556826f8d163c42037cf2300de0df41a9835504de3a8423f426f85423c8c037837d08fd01be1be806f0a460d4c1aa85e1055217545338281149a0a9c5b68aac84370df41a9835520f62bbc10d8a9f00de175453d83f305020a24721421b94f6086c044837d00da06ac83e8a910a3600e413782170e8e1fc410d808906fa01b401d907b15de09c42bc8add07d6385456742718cc609c455682ed210109c61a98351145509be10d907b15de0a241458adf1559086e83e8a910a96146c1b68a8714aa0fcc019806914f609bc0bf8f170e0a1c2c3ac874b1e263dbc10d821684df41f45488a5514f63c54556806900660fcc2a5907b15de146c1b68a8706a60d443f787591e263dbc10d872b0cc60ab41a0421b840e09c4137873d04361b823f7c35306a21d0c3f782170af20a2433183409e2b3c5414587590e86380283fc663067d41f683e80331e1a295283ed07d155a0d5c1a98f43159e0fb483d8aef0a3641fc7868a5514f601ac2a4828b1c021cac3a5870b01320c84840c475148e2b5a83fd07d155a0d5c1a98f43159e299c0768f0d07da0db4543820714aa01ac0c480990e0a1b840228a3ca0fb41ec577868906a60d44156833ea0f741f483d83eb07e60fb452a8acf015300ec054507da0fa0fcc83d507d86fa01b283dca7b06a60d547218289053a0a4c5338ea1153d39c626f8e708b8f39ac14345838d7a171a0dac4ff0b05037624783bc81af035c0da80dc80c71b0c3be877f101a1fec0318638839307240ea815a9e3f1b040b18f1e9c6702d47194e89879e12862768e890941355e3628d569fcf196c7f34769863e1da2804cd531cdd3ede119807d20111d762cb875c9d233edc0ec40939d22024a7bbcb2f19960a4460d45158a2a3dda767cecf138139f610682528db70d5c36d85a30d6d1b9673e81b0843f1b9410f5079805e062404c50778a3a36148224fd188460f9244cc1e503d222627b2c59b1fa115e62a585789cd3172423148198a2e2ddc7348a98847708ec10947698bce192c35d826910321da43b78f649b43380c6d0891aa0eb02cc39747c38c3e12423ddc7c30f7505e62fd85f10a1d05d60bc8174a0e704fc0f7815aa03319ac727901895ab05ec32f830e9047208c3c18360880b101456a4813902618ca0bac175004512be0bd84ae9beb147c6fa45518e9a41b21efc03307b61e6c1c1407389b21354039855107bd41c636b8fbaa0df1b647dd506d853a3ce21edc4d909aa0f6a529c47114a53cce2388ad89beb0e146fa845d8b92135426b845c870f135426b85c9070e37d422e43d989b213542a483d8873b136426b839c87b701ac1ed445f9bea135426b80ef08bd0e8e37183a282cb1d64038822b02ca1b82745c527081a0e4a244cdc51d16122262ec0851e652cbe836829d05262fea3d3cb2f18ba1e9a597cb35165a0f045974ead86023ab2836cbe1052a3112835ce6b05013c162908f04a0d3176c2eb86b6912f0a746ce45d383b6077444b45d18ba6174435b50678cb20c4a832c11502420312124c0bd0491418e6d6877b06b520a63658828a0c3187430d850ea0bf0d8c0de877d0e4a391270ec1e91c39417630686389f77187c3204e1d9c3a036a757c1311f7539160f18eae9c1f383c48d45ef8d52412a031c69b0b7501862f78e448003018c0008060a0b70ed47fd90598a721ada6eacdd504a518de2a086371df5415e02683b6a0ab07a41b04efb8d863bea69ec5950d8615042dd87f90ffe1ef469e50539c3a036269ec7ab1a7941462a08638a09f25144bb8325132921be2ca8e3090d721ac4378022958b25045628954a09b157c1f0473b8d861cea825c5f91c8941263638828a08f1eac3b04e318d9638c41ae41bb8376107a68fcd35078a347a662c0ef01da3312740c5bf1d014096291902494131b14504489d83c622727fac6231fe928163618a049c77166c71d50458a3a3de231dc6230c75106e26c841a969b13645a641358d7604d2374c12f0dd1277681389dc9e83109c7a05043894e05f2820c55b07c138364bc8e0d120140fe040830501fe05f281ec1551c1e0d6a629cc5317313ee60ef8e10964b1b245928fb89c23384448d4abf8d96079455f8800a07725dc5b5898ea073145c1e280471b15370e6e18b46a06f14dc21385ae9bff079c6ff502fa05e260281ace111c3d34861e383c31a4116660f285989d0310347404e119c2240b2629cc5107de314a740c5271fd128b6516852300723a027bbc51f18fd39065168e411eed40ae28b8d38a04b146c28a8c7ca02b145c28e85231a252d3e2e485cb169d40062e585ec9e4f17242f6405b808a016a709c0451b15374628e851118ed362e0158d8b042d13a626484e899f7147410b4a3796c233ec62c8ce7005a28dc72082149b0f37c446746018c0225da503d0251ba113a616f84e8900b3a94736460191fe0c644b544e985ba1804274833b06660c54131825f0b1e281c25c831506660cec6e88981130a260c36184ed0f9a)))) (q (q (ReplayFast.packedGroup 6 0x1b247774beb8dae19025eece4500b2391a5ecc597201240b23c2ce3b1c121e1239fcd4b0f09191e19782648c8b191c322873e979b15046824bc98c1e18d25d1cbd9179a341c1f88bc4973b1b0c2a08d5c96db1a6420f47e98d8a388a375c5130dd61fa2597c32d15212bde0f3900495df0b3414141bb8f561ddc1e781bb1c4d2ba61908df695c70c9c78f4adf8d82387256ec6cb0b752b5e1f78cf2959f02d470c4aad879e36420c6c1df02c6063254fc6490d8219aa0e8c1d10d6d27ee3c9878713f52a460b7830a950f0f0467a4a7b840a14742a48edd042d1e2e291878a94cf0a6414b8c2a8043349c0108d0307e22f02010c3ed004121ae1f78bd086ef00ac28e8d8504250dd663783ef173d00861f98bc880230dd41bb8cfd00210076344847e802f130c1a24011a04e008400b801d002221aa530c4c10689295628d8d8e949b2d945ba83ed1709012629a8048947b07ac06c4a3583d63adc2764a2b8b2e40a2514c4af09a11e961e787a51b21276e0c3818292e704fc2494957811e01c2431c3211df11fbe0f58dd88fbb03346a147cb8532312a395c57120511ca65ce8ba2851b0a3414c8182851b0a345f5828f17b90a36146829b189d1c7e33f86750d6d1c760f08c2e831f0fec0c74391965e0e422a9c5530aaa1ada382c12f1da1033e80780ce8df7148c7a3468798562f941498c008cdf13f47a74529828614a2327d015204a31942888c628c771b546bc4237846e08cc2b0830e8c6314e430f83bc8af32f9c1468c4c8ae70ddc1d58fdf0a1d153e1bb83ab0c76143a115c0370705001617680050455153609f85298c3e125224cc4c9068902ee05a80ba889f05e47dd440783d63f2a202c62b1f890e467bb8c6686db197418943479f9222a2158c4231eb10aa66ed854484e3108c137c44f04c6113210dc0850ac608da03fc07f084a0f8a0d4c4a9209903a61f98cc701d211e4600418f94c2108c1c9800900163cf41dc40e9831e06a41f583f101d2002c0c7839319a23e0c666418f9896086c236836f040a0a743fe87430e921ebc3f2827119ae03bc2e4818f04de0e6c230427186de14bc66a826f8a3217247a68f26843711dc66d40e988da33545a880e9008e312c23b818f19b503a666680e907d60fc41378b5104e2086a137c4fd0a0609bc1e4839300120ee42118cd084df11dc667421b89fa140c1e483931892002421183b881d3086c5a880e9077e11dc07783f107d609bc0238cdb19a233641f383e50a5e126420c83a11e7639a2137c0e903530f2466640e988ee0fac0748393004a06a41f8826f04e2334c7e88cce84e3063c0228c8884df31247e88c468353011c0d48cda81d314a466d80e9043711b466a40e986ea0e4428080e90046010c0d4cc4b031f03bc1b9802f040a0a743fe8d691eae1d0a074c52907e211b466880e907d60f9c24c8c4b19b61ff43a187af1cd233520c3c29305320a745fc418383060a4414b8cc28307303c1458c0682d31834828415f825e1bec7df410f83ba023c7324091865219ba038c1610642063a037c07114aa01bc55681af021d01c61a88357030e2a440348a7b0062060c574816903521d2c385809101a20d4c038806f155a057c28e87470fe209942d8907f0ae506a653d8183208a2ba20c3c18315d229ec018851d02be05a40378aad00e20d4c1ab83511e862b3c19f806b07e2198c73a418380de2ab4038826e82d301bc556807106a60d4451a415f86a60d5c2a5854915223d0c567410f80e20d441a9806f067a2ab2037c06f157211dc0878a6715de0a6c53d80350a42057c10b874b0e3e01c40378ab906a60d440b4846d15ae35cc193832113b505a6038895482bf29ec0878a6715de0a6c0378ab90cc6057c2368ad6821f01bc23c8ab880e301c454f810f053e2ab2087c10f15de01c454f8f2315ae0a240378ab902d22ba4332847914ce29ec0afc5c902bd05a6087818302d201bc55c841700de2ae42938071153e0d4c1aa858b0b1214241438263154d060e0878aef00e22a7c7918ad700de2ae452a847914ce00bc7b5871d0e921f5c53d416995de01c454f8f2315ae01bc55c847914ce1724331828914f6057e29080351e3901c60388a7a821f01bc23b8ab880e3043c556828900de2ae41a9835700e22a4478d8f43046a3c345748acf0a8e295428e83f10e56199423b8aee80e3043c5568289150e081c5148353068e0d541ab835105da218c4b4892d12ae08fc12082b70572086416e82df147a233457189730056079410a86c70e860d8c3be87810ef21c940e0874102a601c40b2818301d6193c0b4410f8556299c0768a7b006a0a241a98351055a2bbc2e587fd0a422bda037c37d021e01bc0af8a5500da0ac40d4415f84362ba4037810f0d0e057c1448f1082bf29ec10d8ae900de148c01c82170e961e3c08789fb0d0e14942028ace80df043c53d806f153e00e4291821b15d22ab40c382ed148e11bc56b410f94f62bbc138815f021e2ab401c87d70e961e3c571881b1479061e78d8a90821f086c574852315de01bc54f829300723c6c54882170e961e3c3a487e50e3e1d0c03485cb06da2a1c1038a29068e3c142f686bb15c614c440d863105561cf4533854d0a9e03b43e5810f0fba061c374872882bf29ec10d8ae914aa0aa40af8aac8553086c57483571d7e2a440378a9f0072) (q (ReplayFast.packedGroup 6 0x1b9c55282b50c8d061e41a8261040610ec0c348358036200411e87ef86ca09923a0c5711c211cc60ee89568d271ccc0c642038406219c1b2801a898b02cc3f742038e8221e410184c31099080e41b84c5040605fc349801a898b080c430887902c21cc404784c510e11cc60ee88010166006c18a87308c8f1514785805e8407200410188350b62006c11e8647110920d61018801106e39fc43884bf10f1080e101826110f9080e101818790f2006c18a81868e8333cc00d420390fa130426182610406006c1a18c47088a20d2101c4c31072098400d8343188e20041a78877109a2214439886709aa19240b18e610b361b043bc874104060b2c42f4839803609841a24835900220e441a883b107e1e9441e48518bb6056a424c04f1e7d211e0478da88cd31af42f386691c9e1c8a421cc5b052a310a419c0cb004512860b181e10941188e2488e9f0c460a0a39bc7370741118e07784628fb73184599802d18f2114463747d785960b447c346578cae1a320ddc59503751e6632487410f9a35ea29bc1e300b2368c77d40498f320122227c53720b10d7e6aa8398844308841af40118022113a0bcc01102f105d600881748dcb004437247d5802241923b0c01120c11ce60088f988dd3004474c40bf802202fa36dc0111d69169e00885a68afb00442be46cd802237a2333c0111b8102ae00880aa828b00440a245db8022351a2c6c0110b19008e00880228a1f004428745ab8b2a15c435e86490376208433345818bb61294235451587e20fcc649450d83ca40f2283c1cb0d520c4a1c0c033070107460e781d0857713fc15d450183d20d8a1efc327153d0dee2cb8adc851b0c5414641698d8605a217ac3ef07bd037629c80dc85e700c43eb42f18a461452176c1ed11310b6626d86da80c3186c030418f8792063a062c011047a200406242bb8a0a0dea09ac1e702690ade10586e8832707940c9424386523fb2120c0cb203908fe3638096844b33240748bb0803f14042858f628037006c266801e81433e5c31a87d08037006c260801e80370aec43c801b09a621340f0820f041a007c6f7886102c220041a78d5d199e0bb4178886705b20b6c42188810d8a0b2442f860f0c6a057c12187da803721e4269884d03c2083c106801f1bde21840b082bb10020d3c00d8c351886090411f822510fa1b2415b885f059a0282112c20f041a007c6f7886118860bcc4008c35047e0904112885f0e72134c400834f041e1b3470d87810ef207044248740844b200411f824109a60d3c3b0401b90f2006c12f81879be2219a050c20f080a21d42698801069e1434280850b0a0e219c70d8781038204c41688846803721e442681e1041e083400f8def10c2058415d8801044a006c007883701420bd42d885ab030e2ebc04788710b0241dc66041879002090441b80b309a60d3c179818710be1d8615b86cd0e730984433418789a620041a7820f080a21d413088670d9a386c1698779030e22022d5c5b1001e006c0508837109a007c5d3808f10e2160483b8c9085eb200441b887903c2083c106801f1bde21840b0823d10fa0994166885f100202cc1a7850d0a02142c28382f5025e0b8442342f589a61be43e68e0285770aec400825f04c220dc43c887d1b8e1d843ea8e02857721e4107820d003e37bc4338ccf1be1086631a877c84071de46d98781069e02cc0f4880f0576070200fc01f10ce22144288219109a39843bd87f50ef21dbc3be81df0d82143410785010a16141c10682f510b6080c4308c47061a21dc35486430d422a7c2d585e10c82220a17ac2cb05ba0b7c42f88430c6a220210cc01f110a214443386c110aa21841ae877d0ef21dbc101885b05960b7416f885f108622040f286348407192c3608833041e080c42f840505a60b4443a88810e72210a101c801041e080c10682691952310c6428cbf05ea2d2c112821916ee00ac0b2874290ab083c1068a9090a3219c107820d10a20c9c185816f1099214666988669093182480141878c1a1d020c1c7810f5639b200fc01f059a217a00fc2d710b60b8416b82e30a021434303820f003e08340078183051a049c5978d268307221417082d705c614042868607041e08340c18b2f11021da44304183841e007c00781270306179c0c38851109204345ef4801900221e442a825719a1357642d8861063a2132693c85b110a0c7c4304cd19a4e334441b8d4b83da36826a1c3890795334666888549a4f215412c887c99e70c546f842b785e60adc15c8db099af419c19e4cd5816a3872669c31b10c1303e0f486cb181d333e426831910c1330e0f4891a900312fc42a887104b22002632c5951f71200612b84c110fa330c632883710e6221405a86bd1dae1ffc40087ab0f0638a41e78877188e21846678cd184aa219a667c31b20a9330e2b8888498cb03342d68e7c8307083c0c18c5a988f05ec62347b98d8e38721cbc3970f461ee4210869b1f151cfe39f8ee68c6b183c09787250ca620340a98fbf0c6a313e0838eda959b0c3c185856115992bbe0b78b2f062217745774b4f8a62145c2a2469f8d821a7c1ae4927864a249a2e7cb4f16aa173c5c04c4983c2077c0ee88ba988f083c106865f062530be771835a8de31b2c3784a87950e2d5c1e28ce4981f38dc48d4abf957e2b72603c51f070930060f08dc497f3) (ReplayFast.packedGroup 6 0x372a75bc32711ed3ad632c8dca9d332dac4de4e9196d6236a746cfcd137d39fe18d89709cfb1b1c36089c49ceb238419388c09ce3265419388fe9cd70c94191890e86bb1b1c1ae4e699be2250a66bccd7068939964c28df11379398e4a78b6b1285393e7f189769c9b25844d68f65134929ee2278d788abf0dc453d44a98c2229fc254855e8b3b167c2ce4e49933a0e066f88978812700cc04983809c8f0c2407f828682e70c440b98c43061939061aa81450046076407f82c6968b05d45a24e3785663b1c143450d825e143271ac1790c81129e23f819d094e1342714c4d108da12ba29dc6270a75389e2878c1f8c4e307a475cdf111d6280a711c35303b13856027813f0779380607a80fd08fd37e628183bc9b7b0a9c6de4df78916125a2afc55f0cc137a62b082349a7f27ac5b589de976f34fc5db4dd98dae190435886d70c8241c46ec4de79b6a3dea69fc3f11a7d37663548a40984b2e146998c792072347227ec235046613f461245818b0211fa6e5c6d10d1937062e8885f0565284e4fe8b6b142536ee245861086270d1418983429b6311a42684da99aee076231cc6c30c712d3605e8b4c9b4701ec216479797c60e440d9879717c60e441e181b29b43174453f847e984b002c1c9449786a618443848c2483ab1ac40ea84968ecf045c01140f381e61d9c7834d9b8d52366a551c4930c591a063408aa286270a7c18943018ac20c026cdc5650c49363e32f8faa9b17149433785848b3b16740bc8df29a2f004c68b4d8580120292500c41d07791cd6086873486030c0411a48eb93be23ac50081e71fad35e620e83ba972319e45c84d738c4a18426b4c6db02b5357620e83b698d72e1468783c71a65050e6c98142984b196c2874baf9ce2189c28746878d0e2ebc6358c7a983f0eac29d4adb95b6017a5e3cbc7160d30660f3889498230ff42294b978a0635725c8c6830c212c5e60c8c248c532e3c5cb83ed17210ee622783b887830f0460b8b1f0786307a1e0c629078e0f0458b4629962a0f1460846258c5218942874d65847a20041ab822d05fe176c0ec4d63807a358a6b0c55f0c21357e15683449abb14243164d558c7a18fc3084d47966631dc1e38c609a4f0e440d983c717f9345e00c814a99bf1a2c1a24bbb90be3512340c2ff03b119de33b86810c212bfe5dd8aff17692d2e0278b4a96b307bc0d84b47878e2d1a543ca8716b2337a679cbd1200e2f022c5c5530e3e162a676c6cf0d19334e0d2819b03b1334601e840f1a2d225e077889696b333b41e38b5895ff0f1c57f4ccf885a114a664c527081a161a465c8cb118e234446a8f6511ad33060438022995303ec0a54c858b923c0a62dc54920ed311e14e8cf89887217c1414bdf8abe0fa226fc06b09bd2ebe3438ba7853a0a4466d4b5b82ee05cc0114b4b891e3a325a2c08307cd20164028ea88e0b0d5409e81d8812f1c141e28096965f07c442a484393b6210c5ef4af38c2210747a04aed8b4e0316062825282833ba40a0846a95cf147c6fc4add852a379a565c1f302de0cb40d84849932226242b88994883b107442447d7883a1f5a227c41d089d2af620e906a956f10747c340cf883a033a2a9c41d0aa51c7e20e871e956710747484aa3883a3eda2e3c41d0b8d2a6e20e8f36951710748074a7f883a41a22e8c41d0ba1290620e905a80971074025485f883a39aa42ac41d1d8503f620e80fc902b107440a4667883a199a384c41d1b351b9e20e8d608d6f10746af40f5883a03d207bc41d01ed184620e86b683b310740ec409b883a41a404d45358d161382243c41d10920ee21fdc563010a0fec1f2411181d60604088445b88b6184424344e18822162226fce0100621c2226dc5350e79107642f84df148229fc545885515ce148c20e84db09c22acc79c8e410e8a0fac3738f5108a5215620e84db09c22af442a840b15ce114c79c85170b622a463a286e71ebd2a2e42f8a4114fe10740688a8b10aa40e45734a8b81a2137c5208a7f083a148c7098a8a90bf137c5208a7f15ce107426d84e11566217c79c85171b161d1406886e71cc6150a26fca4109be13841df8ae7078a0f1c5658abd08160ed427d8b5a94d7105c6b24a598b922ada51cc8dd1f3a258a439c4c91b95107653f8a3914d610740a68a4108f22af454585bd078e2b9a2dec02b0b7a3b6220ec873154628e453580f9152206b41448ff1083a296251cca3915e60a7453f4a3994fe2b9c23b8a39157a0f1c5204a39957a2a6c5488a3915ce2a2c56e8517156600d43448289070a1e243738b4f0a8618bc2d8866f16892b7655e8add14b116f66dd85bc95bb2bb4557c3f311dd2a6e54881af0d120a246e54a91952211ec5578a7f052e29aa548caf315222aba2dec02b0b792a4614c8a7e913300cc1c24239803208e2439c87314d6226453f49578012393244cc47b05262bca442c4c9100d220e1e38a2c8c8f145c022864691030fac721487d8a420a4c8004877853208443a487470fca1fc42f684f71b0521d60988eee90e70a4453f487181ca2a9a430c50909fe161a42fc0451515215656583c9157920fe0048a9a907b1afc72441938d82023c0c946238fce2a620a1c6230286124a41dc17b0cbe14cc187821b1b2612ba41cc5970e5520de35e85711dfd20d60478e348c8f2ddc01587430e961d143a787010407))) (q (ReplayFast.packedGroup 6 0x248e50a89fd124638844e8453b8e72056a1d8c3b10a752d165a2849495af2b5c5df4c1b852e0a6460d4a7395721bec5394cc1875210a42118cc0a08714c411d503d98a232e41498ce8a0673a846a289e38bba3b02473c9e31392239c10489f4861307641848f3e828b0514163502d80c63ff258bc2f10a42145c68a4aed8d562c5a215c27f157a0a0407d842b1fed1dae3b58eae93631a8c4d8427784ee2bb2813d027079526c635486af1361409e1d3845296733514141813902b52ca659c828f16513e861a790749c47023c06b45838b2a160a0b9c17305023fdc55e4173862205cc0e68ff71f6d0dd61ba8c6091330bc444c47f78c921fda6e0cff71b8134862088456995b01ac6564cf988fe364c1464cbd997a1f2e67c828f0f9533e666d828b18f532f667c8cbd052631525a2c6a90d5e1ac44d8496f9c460a0a212c557084a2d122e3cdf318860a3218dc9ab12f60c6c4b740cf834a066c06745619f42348468083c51a2908e62b083070472171a812c7dd09723172810c92f1c7625ea4f3c8b1011e24224f0ce5d12f1244e1318dec900b278c4f3891313c220144e3501d8cca261a055c0ab0d19176e20e81d9090e031c011423f883a076403e8022813f08fc47c409d813e02742ed4e9595163a5254dc0f9153512be6c7821b095d0d1e1a3898894bb0ed41db850314b93f461318fd09b9f04bc41e44e583c601640598dcf09c940664c38b6b137d3fe65b58a209b4736347fc80da8197051c0654b1380ea368a1c7c3f3071d032e065902086bf0d7c5895015914e2dac458438f80660e3a807c97b125e39bc4bf46579b96195c826500991fa023c45350079d8214cc82650059bae14cc7684891947a3b947fc41e183d60784448500383563f927f6c4cd06793f965468ff09d6711fc2468eb2968f32d45a38cae9fc70f1c37d4fdf9b1e134239fc0590e7d3f5e34284e09fa3130c0534fcd80fe3b441f1801315653f2634285889f8b03940d58dec9f7313042c44fb781f60a0a7ccc9dd1f313eae2d684529f333d5c1e54b4b969610b27c5c28906893e1e15287e09bab16b43ee80cd1ba9185e30b8ea89f073d9c7f482529eef086c0104f5f8b5a3d7a6c2c3bb00263612784cd331e122e127b1cb33078a31a27afc0cd04a5361613183b5077610c46c24eb388fe122c7594f5d882629927abc611089e18b27a8c013002a410c20e4f4d9e9a0f2a668c0e519a13b5e0d7841588263692071c4151b49037e06f80e301e9354e0728a648ecf3b5c6a98e86824b04943b34d71892e35c207bc0df01ed3d3e1d284529e9b10e41de4f47849a402a7a1c3251be13d0607f83109e7f03ec1424f3d8506364c2944f3b894611fa513c91b06c628145134e0b9c1625f279cc0211ddd31166228c149e6f0a4465c4c4598c20a4466345d18c7e17446224f2396d6260a2c2c5090b0934e68098c60999705d476849ef921205844b8491d8a4234e2488c5970b2a244248ac91d13be245419389ee988b19846aa4a0385820bec0ec48439086249e14c828b1995210e633828f18890a361468842923b249c50183291239249e19189269e3f300c62b449d82c6127266ec1cb19b93c760d3819d03b120e60f388388d4f1ac435386409b371abc6cd47bf89f61efa675c2851fee2a6a609c02301f703ec6754b17983e02aa2aec6210c8105e62ae81788c5318a458b83f107e6304a78dc55b07c13c5e49085d51c4703fc07d8e23050135862ad83e6969f3fdc2e8455b8ab63582008c3ab002115d65a785170ae9199e33386770035040e07c81029b6336c423f455d8ac215746aa4d8b8d0a362a33dc5890d9e19ec3204c8b88da124a5d2cba501d2322a28acc970a2a2ea2729c6991ca53c4673889769e1f1b643204d7386aa35ca786c6c3021d3c2e1828f5d050d3a4674888ce8d431aa435086409e0f11342168f0598ba2b547a14cbf8b2e40ca2c2c4ff0b0919ee292867b0aa6161a0dac5090369303623f84b108d5300e60682970516300a606ccbf05223032435cd2510d634321baca2d06e93c0e63b8a2d1a1925b64d1899d128e2404275896c99bb07140d8420983ca0822372c01b0dc90446017811097931b1c5e442bb8a120aea32dc65b19b93b662ee8ed89ba717546e94e478bba391a06ec04f01b9087e103821e82bf0d340af42098b2e38420b2c20902c913760f284dc95df0cb457740bb83d602ea6abc34d1aad024635d80909ddf2674558cb6b12f128665588984942311fc25d846a91e327a450c8a17124623c4508873583b61cd2755c1611d553b0e5048c729a6f34a469b4e858bce1aec80c4b45968a0762675c0ff03b1337613c830c952b00640bb8a9483233a140c84b7999ba302c62a82911979276667a8c5516be40e467549cd973e0fc463749cb93b2272c4eb89c90ed22732585c4ad09a1137e1f884de96072de458183ed16152de61f983ef16f1393e3808000975f25dc7618e4e93632ebc308496592ca264c49d89a91eca26c275bc9551d6e250a562c97515893afe19986591d7d39ae7358fe5130d3b9e468899312b6263c7ce89449dbb1d848254e8d9d1a260276dc7a707820a5c5434ed985fa0a02768c08307c539d673a88ce965f0d14597833e9d8723fc19189449d7f180c6e54ab1921a0c9c4e2431986322ac22bec0610bf2412c354861d0afa) (q (ReplayFast.packedGroup 6 0x11fc16b8437051216c41df81870b820f2c336848b08ce151c777802109522ae40368a2d071e2a0a336c6cd0d5a1c5450042118b8a02ac09184bb1832061c2e082108caf0f2c80b8a10842311fc7da83cb05663c8433683ab1bed02ae165844118321acc36880a7086e0a242d883bf030e19e4155852b05e2195c055852d042119e616f8449088230643598ebf08fe3c8436882d705120efc15986790b820f2c366848b17222ae40368a2d1dde0fcc54146cd80de29fa359c2d71832061c35982ab06860b2c22084490a5636c436683530b8a0b7c6d889cb07951ace16582d705be1124359459f945a33146ce454396ce2d8c1f88b0086ff167c60f41439d3e050a1bac979064a268a108cf030a861fac3f6878f0e9a0844630837506fd310e65e8d451619306660c86851832310c2e18ef31d020b4c3678df31dfe3c2c3458cbc9e1713047314eff82062532740c5c31d023062421c84320793bce171836503ad35a67cc8f5700a119de7aa88611fd218b433b4c439832180c60c85c305be3a0260cc5c309c128260f58c188d671acc5b58959119e261450480a08d6726041768981137a39f44c083630d661df24a6cd691885229645288a1115a22bc71e88aa928325244a38929129a38f44a04ef192a623244a58ef1129d3b8e2248fa89d6702cc05e88ac9d031a2c0eb4a7f94fe3d5a70ac3cb02b6113c2138e14976706b423889571ade0ef24e5ceb31d0211fa461cee31185245e7ef834091732e1c5a88293166520d65ea8bb305262e7a402cac512a628244028df1122e272c45c883513d53a0626884a51ead33be5af8ce3191e33bc7794e5599de277e4ef8df113d521de33288769c6f15dc8034e278aee401260ec0811e15189e3138c1c876316a41d8463b865e18ea3ccc4d50f311cde1b78736812f1b1404b48778a3221da3ebc3550fad19a619286688afb006c2be4dd78b22164c39e446788ce389a632c95518ca23824eac59513a909de13c82769a973c8c4dd4ccf925e2dac49b4c65938a259c7ce89be95533d7c13249c980162aa2090cf470c2104560908115004500360068ff091f70a0c7a0828091332424191898083af104407f41178392094207fc0ff05ba045a092c8fd1212242c6a5889a822f045c16b80fe822f162426081d701fe049401f8cc91d02045c2ab8cce8ab315647f98e54824b23ec44c845303ae03fc1e589f9074a0ea4100818704ca0d5c5598f5f0102049247dc2cb01fd22660eb812301fd1bbe4ac8b6b12c1123e24781d88dab040471b41d79f721b5407f82cb0566149c2c385571ece3fa47aa88610b1219fc0eb46d588a603fc15982d705963d542c4886104ca0d5c7af85ad07960e94316867f047308e430846b391b618d44b041e19286254447b8c65129103fe35985670b12356407f84c112a609544e486c503c22542359c5890982398c07fc6b305c2162426086b301fe099436a8527007e3fa47b3811301891b561ab80ff02ae05640c3845313f209047af81d901021b6a359c589098203fc43085890d660b3423c86d506a2095444c46b381fe11e46ac80ff04ca0ba41aa82010b12114c4fc8f5f156e156400586ef197a0b0435942519b920f2c77a8a0081ff03fc71682e104a2149c7c1826484a303fc0e482d10b121304430867f0cea0f2c2298427074a3d5a0f0c8a3128e24a408788f681ff162426080ff04a235642b3825512a6272436281e109da1f4c4a889290ff63bfa44cc675113107860f381e081ff09442c48861051a0b3414182811b2603fc6eb8f670a4e11fa128c2510a4e161c2ab8fe90b1213041328453019a2c5a38fc8fb128509462c484c11cc6356412882e88d670d5435942518b12130414682c305820d54430858904023d242ac82510e3d1ace32c83050afe0762128c35504a21acc79f425184a23f527a4c28d05860d5405388610b121c7c7a48f3f049e09927a4c28d0582061c6eb827b02ee0104011824108a5226644c83cb204e3d3c3164f2983d63f6a68fc0fb04fd2c365868a671fc22f9260ec3ab09211a6634c8e3095472f946138b1d103230722a9c40d08a5021e0b6808683af15541e48b17039a074c0eb83110aa63c845514c4786aa0b0c2a94b0d9816311c62a4af995f62be414e8b0c945328a41a04b17962e115a650cbf1194e1d7c6504ccf830e0f2481b845298cf347c5c34b178792333a178cb1705e2319c2898c629e1b01ac10f42fd85860bf43084c0998120a746744d6986a609fa6aec5cb05263ca410840c3818635721b3c3670dbd0f0614e83c0997709fc2ee8310995b179c2d541f383e61b92050c1e70141317e6538aa5170d315e6268c57051e31fa4e4c9531392245c4fa89eb1e1a22e2629c1fb1ad130d65168ce2828314143368140961f00b401b8b0e81bf3fc406f8fe49023204455241c7839a071c0d849f988520f2a163c1cb05f60b1a44ccf01079518e662f863883a30b04161830903a20762386cb990e1a315c61a8c5116562a9440888988e1b292c58b89f8812b34ec81e80331a7640f444c87910e1a02547a48cac95af314c69d903d07de2b5c1498cbaa06f031c2164833878e2dd210cc21906c5031e06388329e03154c81b861093f3084c37d874319ca32344fc8b56924f1bec493903c977f292c29082171e0221f2493c6fb124d2e665cc86fb1769) (ReplayFast.packedGroup 6 0x108c2b9858910c235142ac8def062f151c7068ddf062e18042a0886a8ae7151c0a0889900422ac22a3d01119dd14ee00e825705a20474235c43304210ac600e815701c204740008263165e132422684230a6a0c54128c0211c91026e5db8cf0803b0b74170801c80b7056c09e82bb1671007600e846b03ee056c09e8dc90392000412b809b00b610e422582510a06141411a8b3910763774268405b813607dc0ad825705ce0074235813d0272372471681c91dea00040a6826300b613041769011109212140b6cc5919ce2d842de8c9080b7016c26886df1076347c6f4880902d9016e226821b0036016c6e985f30bfe19c433e86e902db29ec783405b88fe160467c8e551b26016a04dc1f702b6095c17380010082007400d846b027a04ec09c8dc91dea098c0b6853b0616026c21c83790a060f8479d84b90f7d026e15881411db625dc4ad8991126223fc300898912d638845cc826901d1007616e81f702b60d9418a846b027a372471681c91dea000413180d1068a0cf4260801d0cb2364c66b825704361a2429a868309720bc404d8e1514f61e5c01089de88d70b74170800103ee01040ad88730036214423580850992110c77a84331eb2053413182e704ae0bb45438cee88d70ff429d41cf839e073407d8dd284232ebc3778ccf04222dac4bd8f6512f906d64a4894b127e3d94494400181ca000408c847703ee098c25d846b0a8e083c0e48e2d1dea37240ad8e7701f61c1426184cd062a0a7c1b28b3904fe06d4282850909fe0be42b9838d08720f8439c457383ee098c068844d1af20e4c00583e7085a37cc2538e4920320c3c7678fd91da9151e00081191cee130c23b84a98d0e0d94253c2dd1cc511ae265800088d3119463e851918fd119628b85130a2232021f4c9e516d627d2187cd33170a31e47d78d1c85f70d4c10782fb017e1b9a17fc29319b1000623c800085db39ac0a0423f98860502031c54100c508467268cce82e7391c0b9420d8cb6143a0b6ccbb16710006000847705ba0b840b6844b034f2c34731416d84ae0b8417382dd000211dc1318b0d0283254447b8945128624a44a985970a82077c378405b851a0c3c38f400185ba0d9402d838d07160e241df81f71c5a37243828ef5039211dc0a6826301a20b9c12b8345067a198c260867705d6050410687e10436214403c8b8b0d0e05b45c180010dfe1d140d18c7f18fa2f9c62685191061068e10b8cfb123905b65c5846d1a7e05b44e68c7882db08540b6874b1c9e173a0b6c517042a1d2c3a487010fca00042f68b551ace2c8a0a0c05b1c5a07dc13181c91b921c141a2825719ae2ce42ec8b9108723fda063cb89163e0a7459a405b85c207dc6e48ef5039211dc0a680d108da0d1419e865909821a0c53d80c71cc62ebc7b18c670a2e328414e805b163904160ec80fb1839031e6978d35184e1d7c63b40ab85da2822036c2ed034e078c45d406182da35045cb8d60809b074c08280c6809701b403081a30da201342e0804a809b01840558113023605640ab81190892098460c81a30da212e40368187088210dc1e585c105ce0b4412c852b02820cf41a98659089e11c40268b450422159417f823e809b0cf41a980a71832013479c41419b96196465e89408157068c368806100da170426680ab0097102454d8eff0586012a055cc1900da09842e084490796068c368843700c2041c0c3820102820cf41a986590096113c0558bb305d105062958dcb0afa2bb40a041a388ca01841f48409034601b42e285c1067e0bf477f446586ca068a1f4c1a300c201b41b28449086e110423881ad122e15dc514421180fe3b446a8404d877a004c02683e917be14246b441a380c201b42248441034604640898211081217142e08a9b129a12a4268421180c2068c08c8441086e11240368c19077e134456a8261158a0b9c16882590ee608441e6880506ff210c69d896d124e0fcc62c42119caa2b5c77741a380c201b40d1810304c2084436b8df30aba2532108c4090882400c21b844918320ba416185c50b8218440d48f38834710dc030806d079608445f586a70c6202ac0d18956842301b4130806108e2112408382e91ade050665e8ef0815718c44ab81990839018660c818708fe02ac36885c100c207240a083cb0a562bb46dd41418b8202ac368826100c207246d084cd097211fc2208437089211ac00c83e318320502030c0ab04c201b460c818700c241c417483550c563a7c40a852b0ae5018613080ab099a112410085c10da212e423f843700da0844353806104b219b2108c2e906aa096433c40ab84c2110421b844900da30640c385c50b82084426880ab0392129a055c0ab20e22fac3e3861b0cad02ae23f82e906aa3684055852b06fe10143158d70842317042e28441089208440e483cb05ce11fc25d846905a2272a108c26100da12ec1a28441014e11fc2328f3b0b8a10dc2248c19040208442ae86a70f8e364c56a8547079519e66d0866d81363f1c23545479ea20ef2254cd9705862b52253c1ef20e638b408b8e010a0a2842108c02104210e3e3248e848423245447589eb124a287c4ff8ec311e5069e1768a0911d901b616e806c8283029c79c406d859601b2055c3cb097611fc5088141202d01b62e282df1832084429580ab0246069c7ae83310882112426684a70976))))) (q (q (q (ReplayFast.packedGroup 6 0x165c55f40f381ca039c12b80e104be03cc0a141b58002098c4738b6b11ca32fc4e3414385520e4c21c844300020ba43178315171603441e081b5201a25bc0a181d90a12345c1f2830f154639242bc8d28878339a44a7439380020ba43178b8b01a2398c0da900d12de076427f903b07261e9c1e085608727102c0a18393001232a2154c00105d218bc5c5826301a210f436c801d036a1b6421e844b1f7606020dacbe303662ff47e1852f008e017423282a8830306d44a240f381ca095c12f82df01e6060418a8547088615ca2a3c3150302145400082631dde13f421c8ccf0a0e165c50281830ae2406419d8333140e12e4128c5471be213b4752900e83072c947188980830310f4223844b05e20c54000826301a233f44c4898b0b9e2644498897704a21c8c1e6818281e7102c07280f309fa10e41df83151dde060428a4547926e26944d98e3d12e106061448315000203446128ccf0dde37442b8834f0b2e406419d8333140e16d41f88547025e17fc6f88fd312f623f40c08b4c8bff0d3c4d289ef169916d65d58b071c262e7a2b9cccf0dde145481d85970a0e150477d860f0c71141e74c898489fb0c540008eef199e1bbc28a903b0b2e13f42b890190676281c73285410e761bc44c044fd8b6a38c44c240f3887a111c22580e50bfe1304240829f05120c541318507043613f4175833108da15cc06880f28c0324ec4c289a1138224347678e2089bf000413188d31182236447088dd1c4a2352079cc2518ce137c0798c4b199a336481c8b5089bf2f3c63a84df1a45141e261846d19160d0c28384908bff0a2418a800104c603444b288cb184a17fc26088488bff17cc1ae859900c626ba2f9c98312f634f44be45d7930e260c4bd88fd1c4a25fa2e7c99312b625dc77e88d08b7b34b44c14581961a27622bcc29d139915ce424846a8acb25144ca895b0ed225aa2acc9ab1c7624f22a7cf25130d0e061c08ed48a8f233c6f888da8a732bf40748b528917122c29c85d70c59150e42489228a2b000413188dd1376378c4c1450b9f0a1512255c6a50d561a32254c4870e2a2bca242c6970c6511ae47f8991126238844bb444d8c023c4432c86d30d190f9e1f38c76884b113c1dd43e789be34921d8c5051aee3ba2040c15701010d9e128809b0e520a2c5d243538df61ca218bc51504a31ca454e81f79606150a0e4c68306cd04ee0608250822f16bc3334113932223fc4bb89311e222124710408180821ce202dc081060a3dcc79f401d81f6044a000c0e5003a046426184cd039239dc00081f704c60b74173836700b610e408b405b8002007408c8dfb099a07dc16e805b05ce39dc1b2813b09863bd425487bf07760bb667e903a84a33ffc7204235846a2caa11fc3051a3d08366ad820c846b2ca4145829916a908467358eb683c323fc191897682eb3cdc628416d96861f7c5b1411782b604e477a83cb022e113c2c086730f7d0076072801c82831304223858882372dac47e41139f6e3fdc4a640bf84be126204acc030af23c7a00ec2e10039007e2558ed0803b007400f84c1088e000408e814d04c60b9c12b8485100e112c1769011109205b200fc095003a047413182e71b1600740ab811d003e025416882e704ae3fd46a280bf0ace098c0898439197a0782089c263047d02fe08e8cde812b007423d801d0236044c0ab811d003e0b9c12b8ff505a235140a0801b017e07dc04a86b70d6211c46e64095812a00740ab811d0236044c00f82e704ae3fd41688d450282006c1318081004603041d6823e812b007408d811302ae047400f82e704ae3fd41688d450282006c05f81f7046a08447fa811b023a05cc000852b0036098c0688251077e10e41d6854f199605d46ad8941124e1ca4706809484a314ac00d844d0762108c213850f0aca1954585423584c6110c11f4141823a07dc19e835301c235440a0817388e225ca0a0c11d068a1a2408e833d02ee05041d686db109a21e411a885a8283047419e817704c605cc22680cb0db605044268879046b3ecc43341738002098c1f58141207634e43c58d46820b0a4c5df40c98bde33b200fc0c9003e007400080e1079610e40ab82d104ae04141198235002637e2082c1f7023a05cc1a98105062d05ce19e83530d01032600f801d088603241318861023a0b441738d450a6a362c65e8e628193007c21c8001003a03841df811b023a07dc13182d105ce095c06488070dbe398c7358a730d6e11ec0b98cbc8193007c21c8001003a0f2c1ca84430226047413182511cc60c5c3ab8ea10192389c34686b907ce026c5d182990e510f9e499899712f2267c480899d0b2e02f40ef8f5a862f398c17dc47b1979094600f801d0226046c08e833d05f6047419e8d8f0872000422190671da20c5422182508563412c35186a90c29020e808903a80a333f45d7401f803a046c08982e704ae0b441588157023a00040fb814d04c6007c070801b00a2008c235844d0106086c040842d0d6a1ada041c44d0036020c2c488611a8a37bc18b806f0849020e2b98083042301bc35b401f803a046c08e8113067a0bec1a982b102ae00040fb825701c2084434080510d6e10cc6c781770db6142c00f83e7004233f45094211803a04741688257042114ee1298f5f1ff50ac600e811d0002053413182d105ce095c158853b089a) (q (ReplayFast.packedGroup 6 0x37e5ce896681870e340204093800203da007c0030996000c00782df0886024c264844704be084420580828127030c0d68092817f38ec82382468127000c00782df017d000e001809304c63562049c00f05be030c00089571392000c131809305a6162443086cf1f123eec12b80e101ce3af407a8ab31bde050a049c0f30007037c26680c3001e097c16f82d301be03940f8825701fa044c26180d103321a841788003077e0f2c20e8093024e086c731837506a60c5a049c01b02fe098c06883c10302086c04d8381022a2ef46738065012506068198d3b108639241f986fb18b1000e0bf8083209e049c10d82f101a233cc6a380210005049e819830d1589044e23c80c281fb037c0d680c280bb01746ed8a9881bf030c00782df05a603f4089825f0002037c09380c9042211e41df84d104ae0f040c0883b1d4106061088ad506fd049e13182b1042211e4808884919ed044e061800f05be0b4c07e825f062a0d1418383c081fb000406f895704be098c0fe843d089641bc12b84c1076e0d14108847909622a1c7e6809b0a8501463628250801f097c00784cb0002030c00780e500a20ba415a80e101ce2adc01f888509920844808870c80a3111c15582a8801f097c00782630b12133406180fd001e0004174811304c63d544ab80e101ce1f5c01f84711ade3d341dd805082270604007c25f01fa044c00780e50186038412b80e708f2049c26680011cc63bbc17882e9056a03440c183bf08721c3456288551c6e0b041b341839cc6098c0c185072032352c667904f0bce06762cb8636824f000477782631392049c25c85071a9600843da83e30a8210e45d741278422060a089c25f01fa003c12b844b018611e426084c304c608448088112801f030c0d6800e824715040ce400f8186038407380f501fa000412f82e904ae27240938807067a003c01f8a0302461a0480582c51721048e202852b067a19644ab8cd71d8a072c1d88d9b0982007c1bc842300a103f607e80c30556060410c40fd8186048c0e480c305ae112c15580fc8393030c15581c909820aa20e4c25701860aac16b81c885530b5c07e41c988f20004131811303924042128c6c9138106d634d8af482fb165c81a4143897205f20a0cc0918a104ee6288c8d1c262d5a08bc04f0295030e06182510286050408b82c10586038412b80e501ce10440ec804104c616244308f3f061205dc09d867f1e01045e0a0825101860004131825f01c2095c07382e912de141428484ff0bb216144308433022d050e12881430186098c2068527199216244308f670aaa050447d867f188d050606182510286050414681b484fb0b3473141b584c6159c12f8257036a0fa2128c1430282086616b81a785be03f20c0c2631f71050613181410185050e06180f384c614d2061c0f30186097c0a182df034d050e0d380fd859609f2079c0c301ce095c0708263089610f407982df05a60602079c4c10896030c12b825f0286097c12b80e501ce03cc061843d088e112c0008263059613bc6e086d501fa11340e4ca191cea16f42a080631a6634d47fe901c833b34cc1f38bd081fb0e54258826304320c3a061c0f301ce038412f80c3033a072416f82d307920c541e0830700022cbc027847f01fa12340a541c981e606741e484390886030c07380e504ae038412f82c704a20b2c731826303921a1a128c0011dde0c5413182e906760ccc7328a05140e008479d8250833b030c079825704be0674219842705520b7c1698e63058e0c1e18a800104c63a446a586ef025e0c1c08684cd121237c447e42c7862a098c0c1cccf1c92352c2cb818285530c5428a8eef199e165c0c182a90596398c34382c317210aa600084fd05d1060e80c85710305067606180f301ce095c070825f033a0b7c16382a8860f0c1c5fc8980860f1b2c26e42c784c635f2154c345067a1b3c32c8fbb1481067618a85730596398c34382c10586076459782c71fd9030e21e844b01e6039c072825701c2097c000819d01860ba436c906f0d422902061c2a9080a0ed47ac83b10185067621e844708960b7c14f83071d8e0cec0ce430f930a26844e089a91d9e21ba0cec4ef1e3a067425a80dd09510c1e2608315072a098c30083430432363c2578681091a3d6210cc26309be08644bc8989133e0794031835a8433175c0f2835b0f021eac2ac821900c615c42354219927238ec4d340f381ce095c070825f01e6086416f82d3034e098c225843d03031b6400e828d20de060210cc0f304ae097c10c8307034d016e160805b03b10c1e2258143961a050a10cc0f304ae097c165821904fb000413186ef0a0e281474880a104fa07944c0427d8a0e2814050863513021df4513421981ce0384072844708960acc07d826301a21604187821919fa09f210cc43d088e112c159800104c603442c0830f04fa319c332821909de370436a828707260c1c3468e751386261c7fe806314310e4e645846d0396124435483108433000413189650432232a13ec44d098e212210cc5f30b320794363821912bd03ce073825701c2097c07982cb05a60e4c23241c9839209f2232ce630d0e0b0416181d9058e3c7419e439381ce038421e82a908961a1c0a142a984c60b0413e86d3165d09f616080fb19d609f46d441438002098c4a98929128625144a888c90a82) (ReplayFast.packedGroup 6 0x42d884e3024a015417288c0813f016435f809f1079035e3e981bd1c31015606b80551219035e06b81d480ab035c47e805503ae242206bc055015b2dac484409f837a38fa02fc1e50c1a2b0a02ac05f11ea01544828131013e23fc056889b03c602cc5ee40af8166165c29b40ad80be23d4131890b04be130422388fd087a243c48084b1120615c45ec8906813f112402f88f51216027c486843f05c6240447e82090ae20b1a04fc90b0d860154482860d00be23d42cb834f09ae130421f84b1121e240448385710fed017e12a88fd00be096448584bf120210d40b4890280bf015448288ff04ae226c12a88fd02623914392877d19860964485405580aa0954099890b015a23fc04f890d00be1b6430f805506ae18442f7890f0896226c21a890303c623f40e4843f12010156099890b013e243405688ff0896226c21a89030b2a02d426c81e3109e23d41a780af11fa1b2c16985011d7633543b88e1111f21e0402980550a22152c09787ab03823a1c0b28622815f017c21a89030896226c30f86d906a210fc30889010bde243c2b886bd106e1d9c3ff8395037612442528906815b02bc44d825f015e226c22389010266242c21e890311fa079412b88f50d960d8c0e48781121e1eac25980ac815f0164099890b04a223f436580af11ea02cc70e40af8266242c12888fd0d96027c48681e300b207fc2178901109e08f4260890f0ae20b4c47c812f1c3a0d8c70880af01621df43c0869b0b261c943298717057a054415f80d701da00bc10f4251813e243409981ff085e240412a80590266242c0f188f50166036c38b87ff106e0b1a0ffc90b1206303c0eac2e311f904ce04f890d0c3e1b64131889b03c6112447f80590876240c09982631136017c30882d906a2075447a88fd072a1e12099c263088a029c480843b00be112430f86d90d5a06a409985df09f6162c787847703ed04ce3218263113610ec4818445120211642528907079e126c56787c4813f027c47f81330892242a099c13311fa027c47f8435120607fc48081698b2a0b140b441ff813e10fc47f41c98b2a1d02099c09f11fe10d4481843f12020b5c47b84c10962243c6568906815b39bc483409f813e02b444d811b11fa04cc485825d11ea166c21d89028267165c0e440ad84c6242c2a0859711ea40b412d88fc813f027c44d826312161504158409f80b2078c08d88fd013e23e45ce8e7b12161c9c12e8d490dee23d204fc11b11fa1b740ff809f1206017c1aa84050592217c0e880ad0a6e10ec485411b83c60164363905f1c39027e0f18059016a3634389870f0e4a1e8c73d842104a223e202fc11b11fe04cc486805f1216098c2d085a31136240c47a809f118201640f18d8d0e261c3c39287bd0f4639ec7e08e3b11f22414128c3951d3d027e02f890b0b42240c131889b023623fc2c7809f12120944482869105a223e2128c05f1fba242a04fc05f1216168c47a85a11206098c44d8133121a046c47f86c51cf22d243e887cd101a1e8c71d8261078a23f4168809e80bf04cc486811b11fe163c3578efb0ffe1eac178889b04a2230402f8d3d04ea3a1a128c2f1113604cc486858f023623fc77d87ff0e2e01640f185371b1a02cc12842f18266243408d88ff0a82163c00088c10563097c55f88fc850302d46c683970e1d04ce2e0890b0266242435286af0502169448186410bc2412c1584281850216a448184fb0b82242c09989090d4a1abc42686410bc23b74158c90f096212fc48385ab12010a0635286af109a38d2099c4e302660aa213ac905072a3a7208dc84d04ea242c08d859d1219046e13a890b0892046a13ac2b11206163c2d882750d860a04484843f12021304258890f120e15c40dd8ea2850316c414042c5816a078c16242c78982243a162cffd1c221e0438b87ab1f26036213ac90d05ce242c48688c1026610d44818df30bc21abc21f904b1202243c2d584b1120d04ce484811b058a242c13a813311350b1608d890d109a167208dc11b1211086610c890a8563168421a89090503046c48682b11136000414088c085632434485813305530b9c46041698896226a02fc9030b5a23d405988c102d2242402f8295852a28f20b4c5a11216163c21a901f11fe241477d87f9101a05a202fc8c1120616b447a80b30b42242c2c786af03d61cec47f8d99120a101c3ae87d10f9a1f4c29e87bd1b66352440780db008a009c02f82d10dfa23e437183a11ad9046e0eb811a852b35243e984068503079c131890b0502110c48042818b1e1abc395904b121d09d65b5825f11f904ce0f386c90b1e213c4258e0320521f343e987d91b661e8c6a487fb0b76144409988f50b5a240c5a48ea71d0e3b9402a83f100d62a643838098826714440f384d3069e02cc4078dc7147a036c02285310a96009c03480590a8a1f9c3a786e102ca3ac4099872c84a323d42d6890284332dac13088fc83af0b8416682d7118223e47ce88f68393095447a41058cca04120c1c27f050200647b941219d5a04820c0d03106f5050e0158816822b0a5413a40fd81fa045429282d70286306420685c31ece2aa42a9414381fa045416b85250b8611545548603166104562e18114824f01647484115822614d416f81d6822703dc69040a18d8a028207ec5c301ef130427040f59e562d92079c03f1d15))) (q (ReplayFast.packedGroup 6 0x2bc407183e7004a295c0798513036e2aea079ca5715a22b0428f81b6804b2bc401283e701e62a043fe85c30e861e4c20685271ece2b4c0398a9681e710342938d9514d900960798a6901c60f9c2068e8b08da295c2938af109aa009456c8d6b037e1edc2a88a76837f13546b587b70f621c843a6879d1ed641b40398a751ed229c2012c025147506de1f789fb07b5038e07285c30112159c0718edf0d3a13540db81bf0d2a134c26384bd144a369c45f453f89b2134c22484371349146e019851b14dd0f0e26c84d7008e0f0c1cf43d987da0f6229dcafb165a0fcc59b45379f1e2542270c85509c10e3e5b98b8116fe2c6c582838f16b9004e18e83b5090205bc38a40098012004c42843b783d2414a18ec41d076d055602c81e30fa21f4c3928d4902aa06f422a416b8d7a38ba0b4c31d1d5500a60f381310c1a1b0c6e284891bfa1f443e68047101a1e8c098860d03ce12243b286c302d628cc43a8dfd0b9214fc01481691f3508560c382650b4e2a3a0d1c215034514a64c288cf13062e744ac425b80aa077c0ee88a680df01bc12d41f980de07e20ebc06f03ad04860378120884b01bc212405b80de016a08ec06f023908fe037823e803b01bc00e417980de05e2292c06f1a3d0bf603782fc80c301bc030423980de08e2184c06f061110ae037842a819f01bc067452380de334a28bc06f0bb513fe0378f5689fb01bc2e844e180de3cfa26fc06f1ac103ee03780fa89bb01bc78e44db80de19ea268c06f0ab512be0378f1a895301bc5a744a580de2e4224fc06f1b410ee603783b8893701bc6aa448780de121a20ec06f0839113e037844e892301bc55e448f80de2aca242c06f151512060378a4088e301bc413446b80de1b9a232c06f0c21076603781d888c3237c2a088dc88ab078c725444d8a6612cc25a831980aa0c642a741b58e7615040da442786ca302a210c5172085102670f8e1b14390ffe261845287d3108c52e43e782260dd20f0c1e1128900fe01f8a84832305fc0868191185d0f5e0f18e0f1c890f4e6718cf7155e31521e0cc830fbe324a1d8c5a31f5501ae03585491b710b1e163889d11850e8e291803904261d2c3c7881c8743114c1c48454871f0fc41c7439b9e5e2e8a1cbc4231b550e4e137804b08a50e3e2a4806b1b0639cc83c437b86f62ee21c0cb5f170e19945c2437f8d9228d21bdcbd50cca2f4a1bcc1df15690dd62ab85c307fe161a02ec3c5008e0172002c7590ec6172c002437386de136a1b3c9470652268a1abc68f0909000e13180030b110d5620b8a6486a70c5c0c78d1a86a30a9c24143179a4a0fb4686831708f2309a18bc4771a6a0c5c2368d2e862f31dc692831707a61724077829d006a08141b887fd0abe1d0c29687af0dc2118402184810736346c1e483ba869314a46b782828667170422b43179ad61edc3a687fc861f00041318ecc841710245dd41678ca2059a104c3730415000e3428002839f1abc10441338d5e04ca055c1c3039d01b603684e301550036037800c861b07b42718a0700023ca2184c2890b8d09de1448cf8841f083c13b43078d7e1e6217bc5211ab90bc60378e9485b3127c3dd8ee081af035c76442c783b607740ef8894858b044c7b3411181d61c6c0884127824e405215fc29d1a290af61e280470056050c109882d1032024c0f187430d8615ec1d142b19a322df41e28d2e85533d7c82b853a8417082c7a942758aca264a101c7870f221e243a787030405059e0b382f684bb37245ac425b891e18420d3c51f0bd9000e34584c90982097c0d3800284a3187c6c087c2823b217c08e422183b6077c467421f869a0d244ac4219841e3d140428c12806300c42ba42098d460b0c4a641ff8d960d2430787e3198507e641f80cf014d075e4d884908313062402a40938a2e2ddc1e28a90801b024c00641d5970e34441e38d3483a324fc4a28955129e228c6e788c88393108c1e540d981b228f403641c1983605020ddc045028505ce5ff83ed17f505a607780290a5e1b8c3d78dd70e7a28bc23183d7016e107a099c1d31695044e09985c30a4e3064089415185c20992057c953119225444a28929015e228a099c525001f01bc00740038002000c1aa86a705d104961918054823f047c020411d83a225ba076c37314b1012e131804a815b130c137405580aa230417080ad120a015446080ed1c5a3724092890903f61c1447c86190982243c000889b11fa07a40b4890d05ba088447b40ed82a20154460811d11ee02b448280011136130448782e705c2243481188fc815b015446080ed11fe02b44b9846d079502b602a88c1027e05cc0ad8133121603b447f8055118207e447e8449015905ce02a88c101da23fc099890b00020f2423d804a826705a448680ed11fe01544608001113606ec77a81c1120605cc1ca8e870f5a1e0c661813282e705a448681bb00aa23040b98ef48383015446083a502e506ee02a88c103f207ec47e9049121105a602a82a881db015446080ed05ce2432076c0551182000444d82dd11ee03b4485826111fa07a40a884c10962243c735838f120d0546092890881db15040a880ed12110546361805511820b7447b80011136130448782d105c2179c47c88fd0c1e204c6614125843203b602a88c1000216c4271812501da075c486413385c223f2076c0551182) (q (ReplayFast.packedGroup 6 0xb45258b2d004e2e6a0fac5a30b423f1a035c37100d5071635f81c503ce138c0fa8829202a07e44bc8571041b28ac12b892e83f3090c265805483eb3d0c4c18263114d07160aa8e78834b267c13188aa832f003c45941819376270451c895082f31b1c361898282e71b044118a9e829732143fe406b804e144403541499022206a094c08f00a9044e1868c49123d036e0cb81a103b1029e6da81f5096a36dc0d8406f887e1304258843501b6044c1d583c900de112c36c84c30bfa17ec2f8861f02e6061c237814b0a1e12541a481cb025205e41b682e306822b146f6809a80df11bc0378181014e044c1e480db089610fc6b7847b1dea302c0e281a50291071615682e8834b2994314406f822610fc258843500dd0606089843f096210d40c0806fa09a3b44820807f09de01ba0c0c181089606920bbc17705d106962618dec8303044c0838ef5014e0f2406d843f004204a40c082ad18a90606083843f02263bd40948289014e0f241df82ad1869029e08983c901b610d421f84b1014e1b74261847b02921054010814b83523b44820807f00dd00e601c8b0e806b00dc01a8f90814f0c54089844b030e0eac1d6843f0982130c05382110c0a17dc15182af0a1e030c0a5417788de35ba0b9c46f0a99052e18c80a5041a20945ad82368293052416b8128829307ec77a41298bc21304258844b0892130c02a85d311a6251c086899f1346266c35e83291f9d044e23b83ca81ff07bc08c8ef481fb130c02a40f384fe278c14140e386d61b7a06ec29b17d103661528f88809b275481a4003809a1044001404d8822036c06c8113058a136c31084110b0e155c07985890cea218429a8453030e306407e8b1708f211b447d81cd071a013206dc4c11dc503662c48fc90d1603fa067c0b301b63824736407b80f6103c05dc03d1b1102b61a283471e22029c5dc402d806600b401c8afa814b0c6410881771fce143c1188e66814707a40f188ce810704c40f18059050101de4c08181126d00ee041807705ce0b4c12c841300761b5c13183cb04a220fc553814b03f1020e03b84131fa209ba03bc261082600ec13184370b4210ec58980a5007a0bb2027c6c7076d012e1318441014e17140258263088210dc1cb80dd04b207e2025c25904c61104532803b0792110421b8449009617042e2826104c630643278aa702fe0efc0c385b1072a022403b83ab20e601b40fc812901ba12340a482e905123bbc10f8393097613347da8dd3092e22940278c0b02e60c6c05a80d905ea1c3c6a482ef0f461f4c05d897080ef098c41f83bd09f6141422781f904c2020c16582c100ed020e1308263154e20fc0e2814b05ba2ce453280779cc60a34338860680eb39f41b1404f8b3e1f6a025c3c90356110413180e3055e012a01dc2630826020c01d804f086e02b479a8a8d014618c403a807717d60abc23540ad8356020a027c6d704c6104c041804f08f61902027c1870c3a0f0c0278f348107104c067808314d63bdc27d90711b09020e209826314ca104c13180a709760b8c36b80cf04c6104c41f83c30c8217f42e080a7015a10a4261857d034a066c08e808309fa096456640838e122b1404140cf819e1b5c2e083c9093e112421b841304c6061c1c9863d0bf217f42fd84971eda098c553828505c60eba05dc1eb017613b435f89aa875f2de473140cf922610dc20983ab075e098c1738aa704c60b4c12c8117019d0e5e2688401072d0f0e354861f08490ece205826e873f102c23f431184061de20cec8b7114222bc3d288ac82e705cc60240e38076038c7f240fb84be03943428001054617e417480fb01ce038402d40fb8d120a8c2fc825708ee098c2f080fb0906196476083110a6601540bb84c11cc60e7c2218507175e333c0ce8f810a290e7e151800105d23bbc161867d09be008207dc0e701c203ea119c24b046505460008150873b0ecc1d6826e83ff08f440085a6804b00940ff4387804a3e821bac0251d2d057e012815e85eb00943974203804a1be20dbc0250e59067e08d8980832b1a2466e4073808a14c4101402580e628fc5728a7d004a2b640ca81b714d1009601282f51036220c3c3828905221d3c5508d93056a2a94544419588be206a027c04f002a00ec0ca819f0a2d0bd623a8a6885e7279c4ce41bf8b8a1192039c073157506de23d802480e711dc012c02508da28fc572807315e229a456c845d0f6e1d348368a7c81c7028c0ab8159090901ce23c8025957601cc0718af1147e00b40db8a69004a06fc6fa8ae715b21e1c25186e31b6e0f0c2118ac8836f28fc01681b7037f0f1c57241b795e237d47994025804a2bac5348ad1006e0f643cd8fb080e701cc52b40e380e6009457883eb08260ff452d8a4f14a20f643cf87930f661e1c6ba8a4908ba294a039caf100e6038c01983f3070e2b64578807301c614641f981b715a213541fe84a31335038e071846d1575038e55d807315e22b6422e87b70e9a11e4071904514bd038e22e87b70e9a1ff453e407395d600960718a57004a1044039853f0aae044c2c340738b862bc40398abb0a3e00941df82f5006610442c4868b1556301c3c8874d05e629da039c527004a01cc1ba8ad080e70f241df8ac909b2135c039839d073e011c5214073881a1e543ce80731526170c16240f38b7e3fa2012c3e715a2) (ReplayFast.packedGroup 6 0x3dc12f844708ee13040528493003e130c04dc26301a2026c8088a19024616f2052c1fd01ca003c0bb82ad00360abc2258477008210f412284c104ae098c27784a905460a2407b825f088e072c0a38cdd0b1a12c430280a50a06075c1f083b90cc20bac04d8d47202202dc0d3409b9e22212404d8a36814b193c00d826301a2121c0528cfd027621245168c58848b11bc00741778466003c12f800102ed08ce00780e50896097c21e86d90c7a11dc119846508de282c3e142338bde0b7c07b84c3068a0844808828483430c5c695405b86ca03e47c382f9034208cc02d827e800b152c002424386ba1df44068bc884730aac006421d80d23a3c7b741f58a0e40ec0da89811236018c28341db80020c3c46940b78632008425880b6837f0dc47864003800634820dcc24d047106a65998b851b862c1a0d3d01b1c86343c6848cc70a3a291a0cbc1e903da22c20c8ce0b130900d601a8be081ef170c07b4157896223c207bc00301ed00360d58157001903de07b81819a423f5c007408586d2080203ec07d010a10b20b9c98f132a23446f2898c82b3115c19981be826304c4248415383ca1dac55a4137930239844df413184fe07d429240b982b2080205bc1a90371025e4a189532092253a046c045148a0872041c51d205501462e5828f0cca069a003c0070982025c0bf8083011a22cc17a813711ba01444e089c3096226d439a8ae312a20b5c4c1408d80a2112c4e0813711ba054c4d789910b320e7a028c097138604dc46e81db00a217842fe895106520234258825f136a05cc4c1408d812e0ca409b88dd021a020c4cf88b30326260c23d842680a3270c028813711ba025c0ed8083133e054c4d78e2b0e4e1c946a4877d1cc2260c12f8e231165014609b88dd00a2264402c819680a3020c04b817f026e237422588b305be0b8c17a8951042206444c14007826e237404b8083133e054c4d7887f10f626ec79180511386001c12189c0800f076c75487d10e4a38ac3e787a10f9a1f0440687bd1462042408586bf0c1a04d42f185e51dc23abc82e8047078a14bc05b84630f6e1ecc003878d09f202341c283d507e902de6c88aad07a21cda028c1811376025c041899f02a626bc09b88dd03b604c443f887b0cc612e44da816306922704028860d01723f2c6ff836d16221f3408581090e4a1ef428987a31c563abc22d85ed008e0f143758803079e3a2405b8b6c830326ec04b8153135e04dc46e8131021a37fa04bc09713820c6c02a8b6b0301025e02a80970303130c4dd4097872e1b1409b88dd03ce054c4d7813115ee1f443ec880d0f063e8c6cf895113060cd404b8963061237fc62780b8812f04dc46e8af70fb21e0c6cf898302a626bc36287d1101a3e8c1648950810713244e18083137606040a989af026e23740f382d51306132c25b8fcb00aa26d43e887cd1fd619240b182d90e4a1ef4329880d0f8225447578d91012e0b244b1409782c61924362860d03ce0d346ab8ed3012e0c1c20d824506bd0b56041837282d3079c2768daf02d106060c084c9138506064e084cb00aa060404189bb0487090c16d8950848704dc12188dc8303352c041c083087e2642041c13711ba054c4d78447085e22cc04189a6826f054c4d78181026e0b444b14181800222cc0c084c113860b544e086bb09860e1c2de898320aa1df43de878100aa054c4d78847133e10fc21789911f7a269a1c3c00111660604261805503ba054c4d784bf09620bd44da8163059e258c09b838707550b5600088b30302130c02a81dd0982270c0a989af05aa12c425f8963136a0bd409b816315c60e1c4c183ab84aa24e20c0c18113750e5e26689c282a7054c46e800111660e5c4dd84c300aa130425889c3136a0eac4c18ae3097e0bd21d5c15305c223721cbc15311ba06065b582e11305054e0a989bb072e2dac4c1814d03010e7e12f8982872f054c1a4c9bb16d60c6e171898282a7130c02a81db02a6270c18d89830b7a2dac4dd83971cc21dec3fa87810eee1ccc57183df1ca2364472b818d0bc20fc422c8107073e267a18dc31b05ae25441a481531386015439a8397896226d21a4c2d7137601540a989c312a23fac18dc2e31381054e0a9834906350dce5b589ba86930b7c4a8431b863627040a9895100aa01441a489631f2e1f643c18d9f0592260a1b6c7d10fd10d260ed87e916d61f444c183370c690c6e26089ba82a70c6c12f88b3098226ec02a8349138204340ed87e902a6132417a43498c3e412a18dc4c11a950c2674d876d1f950bd6094899e846308c44a342f19d9e2682177ccfd003e00820b5c1dd011e05aa0abc00102b2055c17842ed89862602162cce5191a2d5c159c5310c8d002600081870011012e02583ca850b0f4c5dc428384362f2a140c47705650946266891283030b3416b8180847f012c6c24019840e0dca005c00b003108ce03e8232839b1a246de41c3839a070a0fac26303e905c62ae83088223019c088406182e201820e1c1c3047d08de09488b4846304a445141b994c60f8a0c5ce532069054e3e887cf0e4a36b40a981b90315031602c8adf037a0f5a03cc3c30c81006600c80790189007e211826f003e06a427884ef083a0ee20b5c57102d5087e6f887810d26286a0fcc32918c9037e45b88e1132a270c06f89c4805b055c0ac81d8804f)))) (q (q (ReplayFast.packedGroup 6 0xe00080028173000405c408580020212132c0010fdd08de000823681bf000406f41138002044a131c0011f8d08c60008230833b00040ce425f80020e8212dc00104b50856000821484af0004179424980020b1a122c001076108ce00083fe845b00041c9422180020d520a2c00116dd049e000812681af035c0a240af800202ba0e8c00103a108360008a8e84030004554408181ae0202036c00100d907f60008eb283e3035c23341ed80022c5a0f3c0d71db9076e06b8c5283af035c66041cb8002279a0e2c0012011027606b809c836b000480a41a781ae35ca0d0c0011ac5067e06b8624832b00046084187800231220bec0d70fa905e606b876082ef000444e4173800209920acc0010401008e06b802282af000445b414b8002228a0a3c001116104ee0008892826f00044534135800222d2099c0d70a1d04b600088a0824700044564121800222a208fc001117903ee00088ae81cf000444f40e58002114a070c0011155035e000818681a30ab43374029853a00a2065c4c1097e055a060c0011642303422940bd809a001a056c06d0a0e40547488127033e035c7cb404d809a198c05680bd06b2098c454899303d22ad43c080c11ce2032c02a884713110306261903a809b02b405e8263018210ec12c80d1088a0d1c4548993009a013a068c4c71329032e222903a815b02b4060c261207502b622284c105be09842618263015902f61308976816f000422b406b840e01aa02fc05f1b05029e21a80a681071b1c4de406184c609bc099815880bf3d843f94057854e20aa026c0b3016a274a014c5210295004e2908082802304ac09686ec801f0b0478b4001801e00442fc85e100ae00a4009800111b626f402f89ad0022097c02680fa80bb04944a7405796d600a612f80131302000412f88cf04be00a402689428053004412f8263000e1b2401489591dda0126266805480530b4c15a8263000e079c12f80d1130a06d44bb843904ae079c4bd8f970f9a1e8c6d981b510ca21a44979021049200a402440118022110c12f804d00c2084402e80130002098c00380552076015c6f886cb18e6236a02bc98100ae261a008c25f009a0184108801100263922030c01104be004c2658eee80bb097c02680131cc5015e0e28d868023004c1f5825f009a398c07280570c5e03dc05b825700c2009c060805d002214e429d81f7003615d414580cb1675017602b80e500260fac12f804d1cc6003c12b80610002030431e863f04c6001c07b80b70342134472c801b019640ec185843912ea048a00dc3bf003e33f2008c0b701ee004c1f580e5004200441df827119f9004606880b701ee039402b864f004218bc013805d00220114298850a80230fac02b806101ca004c007825705a60304065801b0c7a18fc26880e704c603dc05b80e108720f2c00880bc81c309bc42484231939032e12f804d002600041318315067e3dd46c7904d087221240b940c1816e03dc7bb4077845a0482030c0e701c201341698f17001d015e00785e104be0134009800104c6001c02b8e632032141c03b898100c2233a03bc669064a1a62030c1350d362c9202bc263000e097c0098571203101360268603001d013612f8013009a018474680570002281c4c0825702f10186026805700c201dc0008013140e0304814859704ae24f2060c055064e062a03bc0010026281c106405780c2004c80c804d00aa01dc02b8257016e15c475487cd0fb21e8c3c18e6112f210cc810839519f901de02b804d00aa01dc7888e3912ed01de026805500ae110c03b857113c101de02b8b6b130d015e00982631daa110c4c782cb00c2098c0098ed50866013474682570002281c0688055126e04dc4c088db12c226fc4d280770efa1e04097856d0a821c943d5850d00ae017471d406184c6001a026c1f1016e004c02684e90676039408f82df00c1013602682ad001d013616f82cb0996097c026801304c6076c76a82f101421bba030c00f05960abc2fa8195099e1b94338867d01820e7427f404d899a051c026843301ee07c405b801304c6039408f82df001e0b2c36f82af055a1b947bd8eef01960184010404d84ae004c13180070276333c65f8013000226040bb804c828f03940f8814682f3004c131800702fa24da0bbce7f137d051e198816f1d9504ee009800104c6001c46788db04ae07b451588c6824739240918dbf0099048e6f888cf125e20e44c340fb8002003c17480fb080901364c0804d03ca236a026c17d009902de23b800e814b018c7fe409b8d9605e44c240138896003c07b825701ca07f412f843d088e098c05284ef08ee12a405b8cfd09020fa41da831d0ce2140c25680130cc20c0c8088e6b04220b7c04d40b7801e112c223843d04be039412b80a508ee13bc2f080f703fa000405b812305be0b2c15782ad004202f46f3860900aa25dc4c982211585048e223843d04be112c12b800f0bc2029405b80e508ee03dc0918021098212c433783e08247111c21e825f0896095c00785e1014a02dc072847709de03dc0fe82d30c7a008405ec001095e13441f28d1708e102de000826311a6283c445888d13a228344fe8a1503ca3ff402f8597017a38443be8781142e1bc428886530f560b4c16f841f1c7627dc4f485490a5e3a6c1368e92814b09140728177001e0ab414482330896) (q (ReplayFast.packedGroup 6 0x3f2014c03b077e000412c8261008e24d405a8b6b126e11144998049118e046c02c893b15be00a449e40498002096449a80b500c20b9c094804f1275011e01d800104c207f4023804915be1ee44d5802913510126023800103fa00ec1df805911aa018417389a900022dac02789a5025211144cb4047807607a4130801100920f1402c8e3b0f5a1e8c3c187190f9a397c7028501156a0d6c3608047088a012c2638029036d012e3608e7d05ce2382024c00103fa00ec0f4825904c2368c067870f1a9236cc3bf82470446367c56f87b906b6011c222804913460f3c08989b8809300a425989a1079e26da023c03b04c2077c26689be8077000412c8261002225ec4978137007625e4222898103d601246d18d490fa6011a024c13703d60f1471d87a30f9a011e6bd8987080e00a44c2403b84c200041df83eb04de138c01d82ed038900ee1df800107d609bc26182610076261c1df800107d609bc09b8259125e25ec008825b00aa3a0c3d2870f0e2225fc6d987a31b5a091c71d873104460f144b4811316be197c0bd831280770efc00083eb04de098409b8259125e25ec12884c704b604a4741870f0f4638ec1ca8bc680030964130843708760134000803b008e261c4978137130200a40598985052a13340e24047800210ec5b589bf00922dac21d8147000210ec4df843b086e013413080290106098421d817f008e0c54817805d0c0604c2023c431087605fc12b8261030e17aa01dc4310876267413084311561000621b804d086210ec12c8261000225e40c9800104c210c44bc84370876018402a8e5d1339000601d80010cc610dc02684310876098403082dd1b4a011c108834515fd00ee0008437009a33f42118001086e013421d82610b86049c52640018076000418a843700c210dc026843b04b20984036804b125e04dc4c084e5119d012e3608df106c2051c49b88db0f0202cc38b84548077000401d8663086210ec1308343008e012c21b8bc70099012e218843b084638a2000c03b086210ec1308001008e170c23b837a808f015412b8e5d0389000623c817f086e013421d85c504c200442e1847700c2011c000807905be00540b88e62808f11b47b18c671e120ac43328081181500ee21b804d086210ec2e082610076369453580bb09f62c4c11f80ff000100ce20b8da4802300cc2058010806700cc2098010806700441f585c30b62012c0198d13178634142a4907718c500ce025804700220fac2e185b1037a00cc1d1845118e1011e00883eb008d012e1fe8011815a00440258154815b00440448155089205da008c01102b9011e12c818c80232f440aa84370b8600442bb80ac802305542e1801107921ed2008c19b07e600441a98cfe8023066c0aa83bf06de0f2c2368d2f15c231dc5c18cb51ba208140159045008e152c03487430e9620b40a186e102ca004406a80d301de0dd20c6c5c30b622f5c5848ba106ee152c2a48283175905760aa844902b9055613081d11b4a06340aa81c517a105560cd81d11b4a06341308259062e096c02a81cb04062f443d6808f0f060de41ad8e61046e0c540aa420388760f345e8808f025a39b409141cb83a236940c682610b6202f40ef8df103962f420efc055062a0c8c253800105be07660648210831b0744130897900aa07640c688d305ba39241918946831b0764130897904b216c40c680bc83b310ec0e8805504c225e40ef8da504b2066c2d880bd01c224cc4cb81d900b2234c16e82e705a2251c4d0895d06463e920eccb35019e316c58441d180c216c405e81d111a62e0c02c80e083a3066c18b80610986133413085b1017a006c23c847700020b4c16f81d1024e031a0dec78b18f9066e2e18d328327234c0c6c933133a1cfc07041778b862f44699807b062e05761308eee82af1a241a2403d807a2b1a058c0b50b05027608c81ef02b602746a9408b8c1a12240de837e80e3380c3e787f51b5a1f343b787d90d7e0d2c4318eeb02c201c43258775011619ac2e582b702a602c4101410d83be1304086817f024a12fc258815720c606320abc9b901f6064c4cd41558192055a014c2df099a032424c802902aa0b9c46980c91aa613340948cf28053055417388d30192354c26685f90c5e11e42368129179e2e4c5ea8029173d02c6058821c82ab13240aa83bf02b905560aa825100b213342fc84c102ee10c412b8b0682ef0efc6ec83b319f90556266817702aa139a064c5f901ee03220aec4c1016d04fe0ae84ec813716c404d41318b863ad208ec529026d044e18a844c82230fac1cd402f805e044204bc13108550206290889680c30b7408c8e2d05ce013426184cb04de168408981af023209840f784dd0b8a096408e8061012e11dc040406184360c0403040978d0e025a040c01b0101044e08c811300760972089c2dd099604640f781131cee09440cd841d03b204e409f83bb09f614143df8a6b142107660898e77098609bc21485228227046412e8113098609bc2d08b130175044e2d88cfd017900e60c3830d0072044a018cbc118c234340188c948303060425f80f08303170c0c040038b86000a0dbc237134105660ac903f03b1054e1a780b3036d039e4cc897902a6268201cc1e901cd00d601c901b00690a3e1458bfa84e3253c72d8928815b0c5c6994001800202b20cbc001032d) (ReplayFast.packedGroup 6 0x262c7198976816b3b5c05b86fb016902de05a80f718d60e8c67940b5853e00bc0af8035016a033c14e80b71931033e14f802f02be02d45f78035016f0114210823d028d02d658a829d16d102ce5808b671ede2d0a00bc017015b01b4050c1f5000d022e045829702e9022e1478c0a80f7350c04940718232024202ec071098224f403880e505ae00bc261807b0116001c096805d00a9022e056807080f70394171893a80e324dc03d807105c6039203dc08b01ca01ec067893c80f724dc03d80a113ad022e072808b05c2231a045c08b127a02cc26089368167001c050808b125a1b2449e80c902fe0cdc0b4802e8117022c49b82e300e1022e00382e31276022c2b880ad897e24ca045c6bd125a022c07b84c3097e3be440f87fb025a02b421a80b3122216e2059c16b126502b649885411a65022e18f808a814324ec072807b80e224f404580a105c202da038c12d12760394170807105ae00bc03d80a19f3a0b34495407180aa03941708137005e028405688c710ae214c496832100e102b605680b30c2e02d2050c32b059224ec05088c6826f3fac49d40d7833e035a094c8331a050286050892a8237004c10940c5857a23bc680409f800e06d4748903b2032031404f898080bf16ec2db859100bd043e23c82dd005e042e23b8b0c8213091407f40fd85222d42038c1610d7a13ac03840f1883a0ef2070c4c90125033e19780c880af1a2402b40b78992000a03bc077045e05e2058cb19078e308a057c3c7188902460478aca8107102c04140038006234a047c08f065a1052047c41502de0b3416b825506d62b342658871129a3fbc577407b8006132c4694003800e023c00188cf05c6237a001c07b0276000c26080ae8007000c46d408f8006023c26088da811f0244047807b027602be02a860b11c10246001857111b61304470408f8d8604ec03d8003119e0244462810f011d02461f5807b1b4a04ec09484c101e22f4a047c25511c5022e16b802e80f7000c26188da8007000c12a8b6b119d000e09d8841108a000c0f586c9118e165c39588e101ca0ce425e88d90dea04fc466403780f60722001c037000615c447084b911b1000e1f584e302763694094800300aa30043e787a107f20fdc1be83cd004100de02a813b1c061f3c3d08dad0252396c1f584e301060efc3648163105e385c18a808f0ae221144708841118e032446f808b079a00dc1fa408b87d6138c09d81290106024c0f587dd072a0e9404588d6806f15a42b78e030f9a1f043e8880d0d920fb401b8385094212743c3864d0eb61cf414d853d06ad023e09d81291c061f3c6d68e170f42396c1fc83f7079a023c19188cf04aa231a047c37d07d6138c6d28083077e000c516872880f3130c0a8405d8652211c2b88821012100be09b80af02a601e401784c101e2042c0a580b703c602c40678435017a016402e838108ee006c526405d862a052c057802f03c602c40678435017a01640a98079098612c4070805d011e058c70340b1815e054c03c810b005e052c20c811b01c212c4047805d155a1f146a48e82815f00bc057843f128e00bc05784351292052c07e808f0216077405840fd81fa00ba057c109128604dc12a80ae826f04240c9410b805e13044aa4109805e04dc07b810906b210fc0854137826e054e25f802e826f00bc260818106b20424085c02f098208441a28137046236945de4109898600ba038c07102121c72038ce030f9e36b40f5807102162ba2017c1871286095400381951192253c13e893f1fa604bc0a5818d00a6380c3ec81eb10b221744948271005e054a0c6c007129e052c0c38943098a06320cac18703270b844a1418d84aa24a20c3cb6b129d05fe064833900a902be07282e3015d05ee3ab8df3041505de1b3805482e73cac0228ada80ff01fc010417182922d0c3c58b268293052437d8cb10566320a0a4cc311882052461e4165956a246c040400f83a6003a0afc2bf182d057611e80e482ab40043798c2082a3132c04140c1845e04ca000c0010181051e0008264800f000400340df8002037a071c00101c50516000825e828700040a8411d8002047209bc0010a6d04c60008214824f000423041238002102208dc0010465044e0008144815f0004057410d8002080200ec001003903fe00081ec81f700040ca40ef800216ba072c00102e503860008918819f00044f840b7800223a205ac001139d02ce0008888815b0004443409380020392041c001016d02060008a2280f300044f640618002287202ec00113e5013e0008c5d04024104106404d840a14bc2888b7701263d2c3a1404b8166078c0af404980023e3400340478796277427f403b8002104c0724029878e33d2008c31503b10006000825904c216c401480bd0882112401d897b125e04dc4c0897903d6011c44881c500221f4c6bd84cd130d011e09b81eb0e1e35243d187d3201e35ec25c8986807716c401480bd0892065c220800104b22dac4d28147126e2674008877f032e0d8c55a835b0d8226f418a80c9137d00462d880110b8635243d48e831b1a39b471d83f1012631e2014c02900760efc0008259008e018416e805502963ecc0a38445098212c40ce80e0808f0004014812304b204b401d8261027606d40f2844501c2011c09a8ab50f021eac73784b101f5011e16f814b021a))) (q (ReplayFast.packedGroup 6 0x11dc0208cf505163362020c0f7005e0104023800d0c9e00bc02586fb0002321c1458c8c809700ac109874b0e161d0c3a7875900ba00047f181bb0aea2a74552804b051609ac134826d176a339c0358f1319c2086c655404b99722ec4025822500ce061404c4047805e00047f1808a8083000480883c70516331a00ec01d002a11ec020404382ba01ba020c043008200ba021c02f00023e7c057802f00023e7c1598fac8083000407e8b1c805304340a2401d88ee00560178001002a0d9465e4015802a007400680f7002600bc0008ba7006a276c0d98bfd18560e446938d5305260fac5f680730705007607b80151496046c3a5878f01ee004c0178001117220d4809801d07e61ed463582b31949007600088b92026202c1e382ff03a9005623c802f0d0e00060008477002a00741108000803b00a400a8365003900a623b8000803b000423b801d002b000400a8479161a00ba00ec00108f2039411e80f700260054017801d056a00a40638041053a34d2020cb9517e602347bc402981ca08f40208b8b01ee046c3a1874f0051010600a80e5047a00bc14e8b8b01ee046c3a1874f163a3cac5f8401d971603dc017801f02361d0c3ac801d1a6a0a745ca8c2d1ede2fda00ecb8b01ee046c3a1874f003a00a66538f2b170d00763a1874f0eb203dc017829d003a2fd47b78af91e562e3200fc2f90305007614e8c28802f10d4277801c802b000400a801705ae039416f82dd098602b41c481a1048a002a00bc0150066000200ac29f00020a8416b8015038e039426184cb0976013c084401580020a7c15082a305ae039414480f71716068c3a1874f047a0b2c16e82df04ce015400b83890006007c260800107160e24061805505122e2c0d187490fca1d0c3a7823d002637ac23684b10732010462e801500520c6413c80c0805300a45af4015971614b4313823b01ce011400a8d36808308f4144820f03520c64014cf2b19e9007e0008267053e0b7c16e82cb05ae039411e82a3051203dc1508b8b03461d0c3a78055002e0e2c0618013010a0f240a280cd021a37543ee82791bc208642968043047637aa00bc05b015a047426080df064e2d7c67a8f2b191d00561c783811e4d00060238001005e007c12a801500820b9c00b85d50eae2ce40fd8029077e1bec162829700ad00a62ea8f7f1bf6096c05040178082011c000802f01ee193c00f8255002a00a40068ea11a8a046452582eb0a121774109857f005a0c14129801709561bec0444041808e0004017801f04aa005417480c900821d5c0bd86d9013e0efc37d82c505323442020c0150002007c12a804705d203246c9802f01ee193c11e80350052084c2ea863f0c7a1d0c7bf849503721d3c02083bf0df601ba020c02f00820aa476d408984220b12023c01f04aa000416982d1005e03dc327801f047a005402383bf0df60b1414b8057001a292c10987430e9e01be64a80f51a19011e0178015015a13040209011098639aa020c6fb209e0b12000c015003e095415182a105ba0b2c16f80f7008e14ac133805b07960004081847f05763034143848b09de07fc0f8865d08c90006133801f04aa0b7416582df002a0a8c023805b079603dc151852b05960a8400f8255020611fc15d828703fe0104117813303e20e9c00040418542007c086820f0076010202dc007013604844ad8977132623440518eb91f7d011e07b83bf015a130406f8031a02207543328c6a805300a437d81c0803f03dc3278031005e01741338205003e016c0378299008e364c3ab800d1496084c37d8743178a342c68a8b6919321d3c2ba8aa503762a740228f2d009501be02d801f006203dc00a800d0509016e00f8031005e017400a8267008e03941b482e305c2016c14b8a671ba602ac78c8f17011e06c413189f90df6264c4ad8055024223445c781850095016e0188d9301ee005423f8f19011e0a1200fc0f70c9e00c40178015202231ac14c829703aa007c0238756803f33f401a82130e961e3c60a83bf0f163ec41f5801f0161015e5f78c1705662c52023c2cd01c900a6533814100522d7a018c2d701c9005600a82a501f2073c07b80310eae0364806852b0a12051c1b281ad100e079c25282e9049e00b2018c147058200540188147002a0a9402d8f5f047a011c1df82b501ee193c11c8a4b06ca0cf440382eb09821a2411683eb04261bec0b887431f2a033a023c2d305a20b0400a82a506ca051c05684c1068a00c60be80da802f1d0c3ac80b6802b0d9405a8689054e31b400b83bf0df602d400b83cb077e0a9c344803106ca015c07b864f0baa00d410987430eb201bc6e98f191db23dfc1748a95002a0bac0a681db01c6011c1d280fb078206ec0b6406f806a02d407b864f06ca015c10987430eb20a9c00b83bf019e0f2c0208689006203443df81cd0baa35dc15a82c1025a0bac13d81d700de0224077823d044e0524059406f81c613cc03780f0825b0f2c34482a706a20d046bf8015077a27e426e4017816a0d9415386890062175400b8f7f05d237ec6af40b798d633cc7898b46802f0d9405a82a70d1200c4168801681130b0c17e8465068212ec3094031816a0d9402b85d5054e0c5431782d30c7e374c76c8f3d002a126c4ee842519fa1bec0188089021a02da018ccfd0061033e5e18b0105662ea205bc0bd0242) (q (ReplayFast.packedGroup 6 0x9623c8014803b27e40784015882a0052005cf170016248200ac001002a2f945cf818918a9006e1088012802b006c00a8003051214ac00c801d01ca0cf432c8683004209341178077034e0ba2010c4c1021a038200ec019002a000c1448e2d1b920cf400e87e10d0d00762959067057604c200ccf8b0005005600080030512006423985e1002a092400e8c550022049410882e9098235bc0c88898803b006400dc0030512055a00cc003161a000c1448345098203941e4840b00f64094086401588ee050c000846900062c340008033171608f40a683bf05120d1419e866305d600643f0801480330d142608f5f022601ea00acbfd036605cc5ed8c33106230ea005c9f904c5001626080ac800700bc16b8001005e000c15082ab055e11a4072823d18ee31e45998c4b18aa31ec61b8665008a0552001c001005e039416f82dd059608f40018015186e31dc63c8b331ba2081c2988f2b0ea2002c00380ad000a16cc260897700322652005c001047a2ccc63b8c371e561d4c6a687550f1e31e46e88be5077e006c00583eb081e08ac630400b80020efc11e8c77186e3cac3aa878f048a024c0058037017631bc52a8c60803700041df8b3318f210fc6d28d53014e31bc2a48a5518c202ec6688065045230fa00ac001005e0b7416f8015186e31e45cf80ad0002039411e8b3318ee3cac3aa878f077e146c63083c918d20d7c20c807a802b000400180e5047a0b2c16e82df0982005406f8007186e31dc63c8b331ba2081c2988f2b0b6600143a88977003321b44ad8993024219140124015800213045c5800301ca08f416f83bf186e31dc63c8b3314f22f945cf85311efa035406980531e56053c21f84350eaa1d4c3c78d4d0a363dbc6308c3f07f627346378979037e01d407583108007039416e800309961054000823d05ba0b7c5c58c3718ee2ccc09381728027000462a4005800e053402c811d014a04d2000c01505120014000801301ee31ac516400581ee004c0008b670056005416b82890c9e344c64b8057042d000600280190002005400980f70512006c1f5804303ed006e3c580198002004c5b24001802a006c1448001003a00641f580a911060c5a00ec001002a0a24009801907e633cc51640198f16000600080059f8a006a000c0f7002600640008225002a006c15582af000a33d40828d14800b03dc00080130032089400a801b05560abc083851d000a33a45e282bd1a02044478a8cb2800b03dc0098031003201040008225002a0a240158cfb0e861d3c00d82ab050a0014010806f003a32ba020c3bf05dd006600a82d7006225e400d82dd11a60b7c0f2816500821dfc3fd82ab00260a240158cfb0e8e1fc43a187930e9e0abc28e80f7050a006468a84f50d96017a00cc10703ca0594020851d0002006443b8cdb178a031478a8f2f1965010602c81a500c6047a018c3fd00360054155803107d6004c144802b19f61d1c3f887430f261d3c157810701ee0a1400c8d151a0a15246c140198a3a00040208cdb19322f1415e8d071e2a006479540419b061524681403187d60054144802b19f61d1c3f887490fca006c15782ab0a3a004c07b83fd03aa404401884f51b0613dc2a48bcd0bd1006e009801505120104023878b145a0fb400d8129062d011e00a828911020102021c01b1459010600a8289002600d467d87430e9e0b5c021401d847a3c12009c479002a004c0008280803302fc1ee4013844203dc00a82ad00260aac18a828900022e2c0d187430e921f9400e8b85008214e40238b3f17120d4c2e580190ad621f2023c0010a722e1458383f1170e1ebc3b18b1d022a2cf4298846d16fa35ac0768166808300745c1801d002a0ab414480f705562e2c0d187430e9e0c5416b8001160e010466d8b410a62102c4bc804709ee173434f87c8808f0054144855f02ba2dec1cc818f16e1010600a82ab055a0a2407b8b8b034600743a18763062a0b7416b8b1d008e172c56e8b3d008214c4201855f16e9011e0008b50808325e428688d2803b0054156828901ee0aac5c581a30e861d3c00e8d33002a0b5c07b8046803b010400a82ad051203dc1558b8b0346004c000801d17a20d4c0748d350e86328c2e583170e9e0e6400c823d0a96086c65a401d80820054156828901ee0aac5c581a30e861d3c16b8001009603a400e8ca70e9e0114795823d1a6e11b410d8d31196e01a4104401d800203a41f885cb009a007464d818f193d012e00a82d70095015e3a1801d8e9e0072026c36f0099011e00e8ca48083005415680411a6a010400a82ad051203dc1558b8b03461d0c3b18013062a0b7416f82d7040a011c2e58c2715ba328c20582b912f2234c0f2835b1f4e1dfc447808105ee1fec6eb8d4e808f000466c4041802a0ab414480f705562e2c0d187430e9e0c5416e82df05ae0104205897911a6329c62f82430aea016408f4041802a0b5c15582ad051203dc5c581a30e861d3c3b18047062a0b7416f804115ba102c4bc88d302ba3cac77e89a080830054156828901ee068c3a1876305560c5416e82d7081625e446981e506b61df43928040809700745d54047802a0ab414480f705562e2c0d187430e9e0b5c000801d191101066158f310b9604bc0958272803b05747954015805e000400a801d04aa0d940208b5f05162d42020c02f0002) (ReplayFast.packedGroup 5 0x1ee00240038003000211dc6a340038006001c00282e106ca003458640078016133400282e300060a2400380050016003c2618010801f0b3c172807104e9002e0018007000a003c144800b05c600461668ee6801f0b84002400b800a001c260899505c6000c17080bd0512002c2b880ca8017000463c4005800a00260038078800b0004004800500060a240088c54800b002c00380050002000c0048289005500360008c550512351c23e803f0f95002e00080090016351c003800305120784009400b821e0026000800b1a8e001c00180092075002e0038003010600261448a60800f000c144800b000e0034261800906d211dc00a80170baa003c27040178006002c003800903560d945bc401593f200ea006c00b001206ac003836b06d20d940018289051a09541668091012d0026005800709860d94004847b0996337406181f30482024a004c00b000e0d941b48003001211e41e5836506d239dc00484c3059a132c116819913f20e941d4848e80130a245658101051a0b3413f40078016132c001800b0012001c0d5800d002a130c1e5809313f20e94291801705a621c408b401785120ba41608b78802b002c0d780078016132c0008003001a0054004800b012607243948979000e004c26683251ff1001e000872912f201b418a84cd16d62884030800703150056261800a801b002c1c4801508f2000462a8003099a130c23b80070019005600581ad08ee00241c6838b0712002c001828901ca130c014824b049a0054169801f0d0d00561748093079203fc03e85631ee2035a004c00b077e000c144814d0232130c0f7815b0996133409c813d00120274072823d002a11dc0078035012a001c0008b3702e630e2003c0071b7e2dac0244015851209dc146803d01e500260018289001607bc08c815b027238b426684cb001239dc25d80c3004607bc072804f067e3594043400d80020374640400b882a003412a82e1059a0b8c1b5836906ca000c14480190036025c41d8015001618ea00ac2890026005421f801700fe05da00dc2e1051200fc0854019800600341b282fb16f1005614481f900a9003600a80030512003400a800305120064012801b0982032405c8027003a0ba426484b90582008404989f902b10076001828901f2073c1e582d11672364c2828dcd0042070c00e802c804f000401280270c9e006400a83bf00060a2423d8013108608d462b83850f1a01cc3f28c391866014461d401b80060a2400c801a8057084462a4019800200642608039062a00540838025099212e404981c90e5225e402a821f0245))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23831 : (runProg 6 (evenMask 217) (s23831,get4 s23831 0) p23831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h92 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z810,Z5723,Z810,Z810⟩,⟨(R u104 Z1954 104),(R (R Z7102 u44 44) u108 108),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3009⟩,⟨⟨(R u65 Z237 65),(R (R Z4306 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1283,(R (R Z6223 u82 82) u116 116),Z1283,Z1283⟩,⟨Z2189,(R Z7292 u82 82),Z2189,Z2189⟩,Z3218⟩,⟨⟨(R u65 Z450 65),(R (R Z5079 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,(R Z6721 u68 68),Z1482,Z1482⟩,⟨(R u113 Z2529 113),Z7740,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3357⟩,⟨⟨Z676,(R (R Z5369 u22 22) u86 86),Z676,Z676⟩,⟨(R Z1734 u42 42),(R Z6873 u68 68),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2793,Z3618⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u20 20),Z5813,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2002 u40 40),Z7144,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3051 127)⟩,⟨⟨(R Z294 u86 86),(R (R Z4784 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u92 Z1317 92),(R (R Z6431 u44 44) u108 108),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2319 u46 46),(R (R (R Z7383 u44 44) u83 83) u108 108),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u106 Z503 106),Z5145,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1510,(R Z6746 u68 68),Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R Z7795 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3420⟩,⟨⟨Z709,(R (R Z5388 u22 22) u86 86),Z709,Z709⟩,⟨Z1788,(R (R Z6914 u82 82) u116 116),Z1788,Z1788⟩,(R u127 Z2840 127),Z3672⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4057 u22 22) u86 86),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1142,(R (R (R Z6012 u44 44) u68 68) u108 108),Z1142,Z1142⟩,⟨(R u104 Z2068 104),(R (R Z7199 u82 82) u116 116),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u79 Z331 79),(R (R Z4905 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 Z1370 92),(R Z6559 u116 116),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u110 (R u106 Z2386 106) 110),Z7586,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z5328 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1549,(R (R Z6778 u68 68) u83 83),Z1549,Z1549⟩,Z2664,Z3467⟩,⟨⟨(R u15 Z741 15),(R (R Z5415 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1821,(R (R Z6996 u44 44) u108 108),Z1821,Z1821⟩,(R u104 (R u88 Z2895 88) 104),Z3733⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4266 u22 22) u86 86),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z6118,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2107 u42 42),(R (R (R Z7252 u44 44) u82 82) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3175⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4951 u22 22) u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R (R Z6677 u44 44) u108 108) u116 116),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7689,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3317⟩,⟨⟨(R u15 Z621 15),(R (R Z5348 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R Z6837 u68 68),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u113 Z2744 113),Z3542⟩,⟨⟨(R u15 Z762 15),Z5534,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1918,(R Z7043 u82 82),Z1918,Z1918⟩,Z2965,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3849,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5749,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1960,Z7118,Z1960,Z1960⟩,Z3018⟩,⟨⟨Z247,Z4359,Z247,Z247⟩,⟨Z1288,(R (R (R Z6275 u44 44) u83 83) u108 108),Z1288,Z1288⟩,⟨(R Z2214 u44 44),(R (R (R Z7327 u44 44) u83 83) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u110 Z3222 110)⟩,⟨⟨Z460,(R (R Z5084 u22 22) u86 86),Z460,Z460⟩,⟨Z1492,(R (R Z6728 u68 68) u116 116),Z1492,Z1492⟩,⟨(R u113 Z2534 113),(R (R Z7754 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3375⟩,⟨⟨Z688,(R (R Z5373 u22 22) u86 86),Z688,Z688⟩,⟨(R u106 Z1749 106),(R (R Z6882 u68 68) u116 116),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R Z2803 u86 86),Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R (R Z5935 u44 44) u108 108),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2010 104),(R (R Z7165 u44 44) u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z298 u86 86),(R (R Z4789 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1324,Z6496,Z1324,Z1324⟩,⟨(R u110 Z2329 110),Z7412,(R u110 Z2329 110),(R u110 Z2329 110)⟩,(R u127 Z3253 127)⟩,⟨⟨Z512,(R (R Z5313 u22 22) u86 86),Z512,Z512⟩,⟨Z1519,(R (R Z6751 u68 68) u82 82),Z1519,Z1519⟩,⟨(R u113 Z2575 113),(R (R Z7811 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3437⟩,⟨⟨Z714,(R (R Z5395 u22 22) u86 86),Z714,Z714⟩,⟨Z1798,(R Z6922 u83 83),Z1798,Z1798⟩,(R u127 Z2849 127),Z3684⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4114,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),Z6031,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2073 104),(R Z7219 u82 82),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z4938 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 Z1421 92),(R (R Z6583 u44 44) u108 108),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u110 (R u106 Z2391 106) 110),Z7595,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z5332 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6791 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2706 49),Z3493⟩,⟨⟨(R u79 Z745 79),Z5427,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1845 104),(R (R Z7011 u44 44) u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u49 Z2920 49),Z3741⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4271 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1236,(R (R Z6151 u44 44) u108 108),Z1236,Z1236⟩,⟨(R u106 Z2115 106),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3199⟩,⟨⟨Z406,Z4976,Z406,Z406⟩,⟨(R u92 Z1443 92),(R (R Z6682 u44 44) u108 108),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2477 u44 44) u46 46),Z7696,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3323⟩,⟨⟨Z643,(R (R Z5352 u22 22) u86 86),Z643,Z643⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z6847 u68 68),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,Z2756,Z3572⟩,⟨⟨(R u15 Z766 15),Z5542,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R Z7051 u82 82),Z1923,Z1923⟩,Z2987,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z886 u20 20) u22 22),Z5756,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u110 (R u104 Z1964 104) 110),Z7128,(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,(R u63 Z3030 63)⟩,⟨⟨(R Z268 u22 22),Z4733,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1296,(R (R Z6330 u44 44) u108 108),Z1296,Z1296⟩,⟨(R Z2236 u108 108),(R Z7351 u83 83),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z484 u42 42),Z5094,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1497,(R Z6733 u68 68),Z1497,Z1497⟩,⟨(R u49 Z2542 49),(R (R Z7762 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3393⟩,⟨⟨(R Z696 u46 46),(R (R Z5379 u22 22) u86 86),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u106 Z1758 106),Z6893,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u63 Z2808 63),Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1069,(R Z5957 u68 68),Z1069,Z1069⟩,⟨(R u104 Z2059 104),(R (R Z7173 u82 82) u83 83),(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3073⟩,⟨⟨(R u15 Z305 15),(R (R Z4795 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1333,Z6538,Z1333,Z1333⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z7450 u116 116),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5317 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1532,(R (R Z6756 u68 68) u82 82),Z1532,Z1532⟩,⟨(R u49 Z2598 49),(R (R Z7836 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3455⟩,⟨⟨Z718,(R (R Z5406 u22 22) u86 86),Z718,Z718⟩,⟨Z1808,Z6961,Z1808,Z1808⟩,Z2859,Z3701⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4182,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1171,Z6071,Z1171,Z1171⟩,⟨(R u104 Z2079 104),(R Z7238 u82 82),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u63 Z3140 63)⟩,⟨⟨Z353,(R (R Z4942 u22 22) u86 86),Z353,Z353⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z6611 u44 44) u108 108),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u110 Z2398 110),(R (R Z7607 u44 44) u108 108),(R u110 Z2398 110),(R u110 Z2398 110)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z586 u28 28),(R (R Z5337 u22 22) u86 86),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z6813 u44 44) u68 68) u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2719 49),Z3500⟩,⟨⟨(R u79 Z750 79),Z5464,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1879,(R (R (R Z7028 u44 44) u108 108) u116 116),Z1879,Z1879⟩,(R u113 Z2940 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4278 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1242,(R Z6175 u82 82),Z1242,Z1242⟩,⟨(R u110 (R u106 Z2169 106) 110),(R (R Z7269 u82 82) u116 116),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,(R u110 Z3209 110)⟩,⟨⟨(R u1 Z424 1),Z5012,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1456,(R (R Z6687 u44 44) u108 108),Z1456,Z1456⟩,⟨(R u110 (R u104 Z2495 104) 110),Z7710,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,Z3327⟩,⟨⟨(R u79 Z648 79),(R (R Z5359 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6855 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2767,Z3591⟩,⟨⟨(R u79 Z786 79),Z5563,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1934,(R (R (R Z7063 u44 44) u83 83) u108 108),Z1934,Z1934⟩,(R u106 Z2994 106),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z5760,Z934,Z934⟩,⟨Z1977,Z7135,Z1977,Z1977⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z272 u22 22),Z4747,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1306,Z6346,Z1306,Z1306⟩,⟨Z2295,(R Z7361 u83 83),Z2295,Z2295⟩,(R u63 Z3238 63)⟩,⟨⟨(R u106 Z498 106),Z5112,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1503,(R Z6740 u68 68),Z1503,Z1503⟩,⟨(R u49 Z2546 49),(R (R Z7782 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3399⟩,⟨⟨(R u110 Z704 110),(R (R Z5384 u22 22) u86 86),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1773,(R Z6906 u82 82),Z1773,Z1773⟩,(R u63 Z2824 63),Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4014,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1074 u86 86),(R Z6000 u68 68),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2063 104),(R (R Z7186 u82 82) u83 83),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R (R Z3096 u28 28) u44 44)⟩,⟨⟨(R u15 Z317 15),Z4822,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1356,(R (R Z6550 u44 44) u108 108),Z1356,Z1356⟩,⟨(R u110 (R u106 Z2380 106) 110),Z7578,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,Z3264⟩,⟨⟨(R u79 Z539 79),(R (R Z5324 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1542,(R (R Z6763 u68 68) u82 82),Z1542,Z1542⟩,⟨(R u113 Z2634 113),(R Z7852 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3462⟩,⟨⟨(R u15 Z731 15),(R (R Z5411 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1814,(R (R Z6987 u44 44) u108 108),Z1814,Z1814⟩,(R (R Z2883 u24 24) u40 40),Z3716⟩⟩,⟨⟨⟨Z159,(R (R Z4257 u22 22) u86 86),Z159,Z159⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z6084 u44 44) u108 108),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2083,(R Z7246 u82 82),Z2083,Z2083⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4947 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u92 Z1432 92),(R (R Z6655 u44 44) u108 108),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7624 u44 44) u108 108) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u92 Z603 92),(R (R Z5341 u22 22) u86 86),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1606,(R Z6830 u68 68),Z1606,Z1606⟩,(R u113 Z2733 113),Z3517⟩,⟨⟨(R u79 Z757 79),Z5505,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1892,Z7036,Z1892,Z1892⟩,(R u113 Z2953 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4298 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1268,(R (R (R Z6213 u44 44) u82 82) u108 108),Z1268,Z1268⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,(R u110 Z3213 110)⟩,⟨⟨(R u65 Z440 65),(R (R Z5075 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1478,(R Z6713 u68 68),Z1478,Z1478⟩,⟨(R u49 Z2524 49),(R (R Z7726 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3342⟩,⟨⟨(R u79 Z659 79),(R (R Z5364 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6861 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2778 u22 22),Z3614⟩,⟨⟨(R u79 Z790 79),Z5660,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1950 u40 40) u46 46),Z7096,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R u106 Z3003 106),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3842,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z5724,Z811,Z811⟩,⟨(R u110 Z1955 110),(R Z7104 u116 116),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u106 Z3010 106)⟩,⟨⟨(R u65 Z238 65),(R (R Z4308 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1285,(R Z6226 u82 82),Z1285,Z1285⟩,⟨Z2203,(R Z7297 u83 83),Z2203,Z2203⟩,(R u110 Z3219 110)⟩,⟨⟨(R u65 Z452 65),(R (R Z5080 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1483,(R Z6723 u68 68),Z1483,Z1483⟩,⟨(R u113 Z2530 113),(R (R Z7743 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3359⟩,⟨⟨Z677,(R (R Z5370 u22 22) u86 86),Z677,Z677⟩,⟨Z1735,(R (R (R (R Z6875 u44 44) u68 68) u108 108) u116 116),Z1735,Z1735⟩,Z2800,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5814,Z1023,Z1023⟩,⟨(R u104 Z2004 104),(R Z7149 u116 116),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u127 Z3056 127)⟩,⟨⟨Z295,(R (R Z4785 u22 22) u86 86),Z295,Z295⟩,⟨(R u92 Z1318 92),(R (R Z6432 u44 44) u108 108),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u110 Z2326 110),(R (R (R (R Z7389 u44 44) u83 83) u108 108) u116 116),(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u106 Z504 106),Z5148,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1512,(R Z6747 u68 68),Z1512,Z1512⟩,⟨(R u49 Z2551 49),(R (R Z7803 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3432⟩,⟨⟨(R u110 Z710 110),(R (R Z5389 u22 22) u86 86),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1789,(R Z6915 u82 82),Z1789,Z1789⟩,(R u127 Z2841 127),Z3680⟩⟩,⟨⟨⟨Z88,(R (R Z4058 u22 22) u86 86),Z88,Z88⟩,⟨Z1145,(R (R Z6019 u68 68) u116 116),Z1145,Z1145⟩,⟨(R u104 Z2069 104),(R Z7216 u82 82),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3124⟩,⟨⟨(R u79 Z335 79),Z4910,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 Z1371 92),Z6562,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u110 (R u106 Z2387 106) 110),Z7587,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5329 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1550 u86 86),(R Z6783 u68 68),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R Z2670 u20 20),Z3488⟩,⟨⟨(R u79 Z742 79),(R (R Z5416 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1822,(R Z6998 u116 116),Z1822,Z1822⟩,(R u104 (R u88 Z2901 88) 104),Z3735⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4267 u22 22) u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z6126,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2108 u42 42),(R (R Z7254 u82 82) u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3177⟩,⟨⟨(R u88 Z393 88),Z4962,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R (R Z6678 u44 44) u108 108) u116 116),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2454,(R (R Z7692 u44 44) u108 108),Z2454,Z2454⟩,Z3318⟩,⟨⟨(R u15 Z622 15),(R (R Z5349 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z6840 u68 68),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R u113 Z2745 113),Z3553⟩,⟨⟨(R u15 Z763 15),Z5538,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1919,(R Z7044 u82 82),Z1919,Z1919⟩,Z2966,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5750,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 (R u104 Z1961 104) 110),(R (R Z7123 u44 44) u108 108),(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,(R u63 Z3023 63)⟩,⟨⟨Z249,Z4553,Z249,Z249⟩,⟨Z1293,(R (R (R Z6276 u44 44) u83 83) u108 108),Z1293,Z1293⟩,⟨Z2229,(R Z7330 u83 83),Z2229,Z2229⟩,(R u110 Z3223 110)⟩,⟨⟨Z470,(R (R Z5085 u22 22) u86 86),Z470,Z470⟩,⟨Z1494,(R Z6729 u68 68),Z1494,Z1494⟩,⟨(R u113 Z2536 113),Z7758,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3378⟩,⟨⟨(R Z693 u46 46),(R (R Z5374 u22 22) u86 86),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u106 Z1752 106),(R Z6884 u82 82),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R Z2804 u86 86),Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1048 u22 22),(R Z5943 u116 116),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2013 104),(R (R Z7166 u44 44) u108 108),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z299 u86 86),(R (R Z4790 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u92 Z1326 92),Z6503,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u110 Z2330 110),Z7434,(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z513 15),(R (R Z5314 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1527,(R (R Z6753 u68 68) u82 82),Z1527,Z1527⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7815 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3439⟩,⟨⟨(R u110 Z715 110),(R (R Z5396 u22 22) u86 86),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1799,(R (R (R Z6927 u44 44) u83 83) u108 108),Z1799,Z1799⟩,(R u127 Z2850 127),Z3686⟩⟩,⟨⟨⟨Z113,(R (R Z4125 u22 22) u86 86),Z113,Z113⟩,⟨(R u88 Z1158 88),Z6050,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2074 104),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z4939 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z6584 u44 44) u108 108),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u110 (R u106 Z2392 106) 110),Z7596,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,(R u63 Z3273 63)⟩,⟨⟨Z562,(R (R Z5334 u22 22) u86 86),Z562,Z562⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6807 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2707 49),Z3495⟩,⟨⟨(R u79 Z747 79),Z5439,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z7013 u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,(R u49 Z2921 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4274 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1238,(R (R Z6152 u44 44) u108 108),Z1238,Z1238⟩,⟨Z2135,(R (R Z7262 u82 82) u116 116),Z2135,Z2135⟩,(R Z3200 u46 46)⟩,⟨⟨(R u1 Z411 1),Z5003,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1447,(R (R Z6683 u44 44) u108 108),Z1447,Z1447⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z7700 u44 44) u108 108),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3324⟩,⟨⟨(R u79 Z645 79),(R (R Z5353 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z6848 u68 68),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,Z2761,Z3575⟩,⟨⟨(R u15 Z767 15),Z5555,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1924,(R Z7052 u82 82),Z1924,Z1924⟩,(R Z2989 u42 42),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z5757,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u110 (R u104 Z1965 104) 110),Z7129,(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,(R u63 Z3031 63)⟩,⟨⟨Z269,(R (R Z4735 u22 22) u86 86),Z269,Z269⟩,⟨Z1297,(R (R Z6331 u44 44) u108 108),Z1297,Z1297⟩,⟨(R Z2237 u108 108),(R Z7354 u83 83),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u106 Z489 106),Z5104,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1499,(R Z6735 u68 68),Z1499,Z1499⟩,⟨(R u49 Z2543 49),(R Z7766 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3394⟩,⟨⟨(R Z697 u46 46),(R (R Z5380 u22 22) u86 86),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1761,(R (R Z6896 u44 44) u108 108),Z1761,Z1761⟩,(R u63 Z2811 63),Z3642⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3911 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1070 u86 86),(R Z5959 u68 68),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2060 104),(R (R Z7175 u82 82) u83 83),(R u104 Z2060 104),(R u104 Z2060 104)⟩,(R Z3093 u28 28)⟩,⟨⟨(R u15 Z308 15),(R (R Z4796 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1339 u82 82),Z6540,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u110 Z2377 110),Z7452,(R u110 Z2377 110),(R u110 Z2377 110)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z524 15),(R (R Z5318 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1533,(R (R (R (R Z6759 u44 44) u68 68) u82 82) u108 108),Z1533,Z1533⟩,⟨(R u49 Z2607 49),(R (R (R Z7846 u44 44) u108 108) u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3456⟩,⟨⟨(R u15 Z726 15),(R (R Z5408 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,(R (R Z6966 u44 44) u108 108),Z1809,Z1809⟩,Z2860,Z3703⟩⟩,⟨⟨⟨Z146,(R (R Z4253 u22 22) u86 86),Z146,Z146⟩,⟨(R Z1181 u83 83),Z6079,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u104 Z2080 104),(R Z7240 u82 82),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u127 Z3151 127)⟩,⟨⟨Z354,(R (R Z4943 u22 22) u86 86),Z354,Z354⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z6619 u116 116),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7611,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z5338 u22 22) u86 86),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6816 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2727 113),Z3501⟩,⟨⟨(R u79 Z751 79),Z5465,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1880,(R (R Z7029 u44 44) u108 108),Z1880,Z1880⟩,(R u113 Z2943 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4282 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1259,(R Z6190 u82 82),Z1259,Z1259⟩,⟨(R u106 Z2170 106),(R Z7270 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3210⟩,⟨⟨(R u1 Z426 1),Z5025,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1465,(R (R Z6688 u44 44) u108 108),Z1465,Z1465⟩,⟨(R u104 Z2500 104),Z7711,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3328⟩,⟨⟨(R u79 Z656 79),(R (R Z5361 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6857 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2775 u22 22),Z3595⟩,⟨⟨(R u79 Z787 79),Z5578,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1943,(R (R Z7065 u83 83) u116 116),Z1943,Z1943⟩,(R u106 Z2997 106),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,Z5807,Z936,Z936⟩,⟨Z1989,Z7136,Z1989,Z1989⟩,(R u127 Z3045 127)⟩,⟨⟨(R Z273 u22 22),(R (R Z4752 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1307,Z6410,Z1307,Z1307⟩,⟨(R Z2316 u46 46),(R (R (R Z7365 u44 44) u83 83) u108 108),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u106 Z500 106),Z5135,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1504,(R Z6742 u68 68),Z1504,Z1504⟩,⟨(R u49 Z2547 49),(R (R (R Z7788 u44 44) u108 108) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3412⟩,⟨⟨(R u110 Z706 110),(R (R Z5385 u22 22) u86 86),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1785,(R Z6907 u82 82),Z1785,Z1785⟩,(R u63 Z2826 63),Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4018,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,(R Z6007 u68 68),Z1075,Z1075⟩,⟨(R u104 Z2064 104),(R (R Z7187 u82 82) u83 83),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R (R Z3097 u28 28) u44 44)⟩,⟨⟨(R u15 Z318 15),Z4855,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1361,(R (R Z6551 u44 44) u108 108),Z1361,Z1361⟩,⟨(R u110 (R u106 Z2381 106) 110),Z7580,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z543 79),(R (R Z5325 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1545,(R (R Z6768 u68 68) u83 83),Z1545,Z1545⟩,(R (R Z2645 u83 83) u116 116),Z3463⟩,⟨⟨(R u15 Z732 15),(R (R Z5412 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1815,(R Z6989 u116 116),Z1815,Z1815⟩,(R (R Z2884 u24 24) u40 40),Z3718⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4258 u22 22) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1216 88),Z6095,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2095,(R Z7247 u82 82),Z2095,Z2095⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4948 u22 22) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u92 Z1433 92),(R (R Z6656 u44 44) u108 108),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7626 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z5342 u22 22) u86 86),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z6831 u68 68),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R u113 Z2738 113),Z3521⟩,⟨⟨(R u15 Z759 15),Z5521,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1893,(R (R Z7037 u82 82) u83 83),Z1893,Z1893⟩,(R u113 Z2955 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4301 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1273,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1273,Z1273⟩,⟨(R u110 (R u106 Z2181 106) 110),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,Z3214⟩,⟨⟨(R u65 Z446 65),(R (R Z5076 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,(R (R Z6714 u68 68) u82 82),Z1479,Z1479⟩,⟨(R u113 Z2525 113),(R Z7730 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3345⟩,⟨⟨(R u79 Z660 79),(R (R Z5365 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6862 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2779 u22 22),Z3615⟩,⟨⟨(R u79 Z791 79),Z5663,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z1951 104),Z7097,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u106 Z3005 106),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5747,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u110 Z1958 110),Z7105,(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R u106 Z3011 106)⟩,⟨⟨(R u65 Z239 65),(R (R Z4310 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1286,(R Z6256 u83 83),Z1286,Z1286⟩,⟨Z2204,(R Z7321 u83 83),Z2204,Z2204⟩,(R u110 Z3220 110)⟩,⟨⟨Z455,(R (R Z5082 u22 22) u86 86),Z455,Z455⟩,⟨Z1490,(R Z6725 u68 68),Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R Z7745 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3372⟩,⟨⟨Z679,(R (R Z5371 u22 22) u86 86),Z679,Z679⟩,⟨(R Z1736 u42 42),(R (R (R Z6876 u44 44) u68 68) u108 108),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R Z2801 u86 86),Z3620⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1038,Z5863,Z1038,Z1038⟩,⟨(R u104 Z2007 104),Z7150,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z296 u86 86),(R (R Z4787 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1320,Z6446,Z1320,Z1320⟩,⟨(R u110 Z2327 110),(R (R (R Z7390 u44 44) u83 83) u108 108),(R u110 Z2327 110),(R u110 Z2327 110)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u106 Z505 106),Z5161,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1513,(R (R (R Z6748 u68 68) u82 82) u83 83),Z1513,Z1513⟩,⟨(R u113 Z2572 113),(R (R (R Z7809 u44 44) u108 108) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3434⟩,⟨⟨(R u110 Z712 110),(R (R Z5393 u22 22) u86 86),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1796,(R Z6919 u83 83),Z1796,Z1796⟩,(R u127 Z2846 127),Z3682⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4059 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R Z6026 u68 68),Z1148,Z1148⟩,⟨(R u104 Z2070 104),(R Z7217 u82 82),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z340 79),Z4917,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1377 92),Z6566,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u110 Z2388 110),Z7591,(R u110 Z2388 110),(R u110 Z2388 110)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5330 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1552 u86 86),(R Z6785 u68 68),(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R Z2671 u20 20),Z3489⟩,⟨⟨(R u79 Z743 79),(R (R Z5417 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1828,Z7000,Z1828,Z1828⟩,(R u104 (R u88 Z2905 88) 104),Z3738⟩⟩,⟨⟨⟨Z194,(R (R Z4269 u22 22) u86 86),Z194,Z194⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6130,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2110 106),(R Z7255 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3195⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4968,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u92 Z1439 92),(R (R (R Z6679 u44 44) u108 108) u116 116),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z7694 u116 116),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,Z3319⟩,⟨⟨(R u15 Z630 15),(R (R Z5350 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R (R (R Z6843 u44 44) u68 68) u108 108),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,Z2750,Z3559⟩,⟨⟨(R u15 Z764 15),Z5539,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1920,(R (R (R Z7048 u44 44) u82 82) u108 108),Z1920,Z1920⟩,Z2976,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5753,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1962 104),(R Z7125 u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u63 Z3024 63)⟩,⟨⟨Z256,Z4555,Z256,Z256⟩,⟨Z1294,Z6310,Z1294,Z1294⟩,⟨Z2230,(R Z7343 u83 83),Z2230,Z2230⟩,Z3225⟩,⟨⟨Z471,(R (R Z5086 u22 22) u86 86),Z471,Z471⟩,⟨Z1495,(R Z6730 u68 68),Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R (R (R Z7760 u44 44) u108 108) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3380⟩,⟨⟨(R Z694 u46 46),(R (R Z5377 u22 22) u86 86),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u106 Z1753 106),(R Z6885 u83 83),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z2805 u86 86),Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,Z5951,Z1063,Z1063⟩,⟨Z2029,(R Z7170 u116 116),Z2029,Z2029⟩,Z3068⟩,⟨⟨Z300,(R (R Z4791 u22 22) u86 86),Z300,Z300⟩,⟨(R u92 Z1327 92),(R (R Z6514 u44 44) u108 108),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨(R u110 Z2331 110),Z7436,(R u110 Z2331 110),(R u110 Z2331 110)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z517 15),(R (R Z5315 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1529,(R (R Z6754 u68 68) u82 82),Z1529,Z1529⟩,⟨Z2594,Z7817,Z2594,Z2594⟩,Z3441⟩,⟨⟨(R u110 Z716 110),(R (R Z5404 u22 22) u86 86),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1800,(R Z6943 u116 116),Z1800,Z1800⟩,(R u127 Z2852 127),Z3688⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4126 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1159 88),Z6062,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2077 104),(R (R Z7224 u82 82) u116 116),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u63 Z3136 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z4940 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z6608,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u110 (R u106 Z2393 106) 110),(R (R Z7600 u44 44) u108 108),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,(R u63 Z3274 63)⟩,⟨⟨Z565,(R (R Z5335 u22 22) u86 86),Z565,Z565⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6810 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2713 49),Z3496⟩,⟨⟨(R u79 Z748 79),Z5450,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z7015,Z1871,Z1871⟩,(R u49 Z2930 49),Z3758⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4275 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1239,(R Z6159 u116 116),Z1239,Z1239⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z7264 u82 82),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,(R Z3201 u46 46)⟩,⟨⟨(R u1 Z414 1),Z5008,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R (R Z6684 u44 44) u108 108),Z1452,Z1452⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7702 u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3325⟩,⟨⟨(R u79 Z646 79),(R (R Z5354 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6851 u44 44) u68 68) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2764,Z3579⟩,⟨⟨(R u15 Z768 15),Z5556,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1930,(R Z7055 u83 83),Z1930,Z1930⟩,(R Z2990 u42 42),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),Z5758,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1966 104),(R (R Z7132 u44 44) u108 108),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u63 Z3035 63)⟩,⟨⟨(R Z270 u22 22),Z4740,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1298,(R (R Z6332 u44 44) u108 108),Z1298,Z1298⟩,⟨(R Z2238 u108 108),(R (R (R Z7357 u44 44) u83 83) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u106 Z492 106),Z5106,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1500,(R Z6738 u68 68),Z1500,Z1500⟩,⟨(R u49 Z2544 49),(R Z7767 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3395⟩,⟨⟨Z702,(R (R Z5381 u22 22) u86 86),Z702,Z702⟩,⟨Z1765,(R Z6898 u116 116),Z1765,Z1765⟩,(R u63 Z2814 63),Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3978,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1071 u86 86),(R Z5970 u68 68),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2061 104),(R (R Z7177 u82 82) u83 83),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R (R Z3094 u28 28) u44 44)⟩,⟨⟨(R u15 Z309 15),(R (R Z4797 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,Z6546,Z1341,Z1341⟩,⟨(R u110 Z2378 110),(R (R (R Z7480 u44 44) u108 108) u116 116),(R u110 Z2378 110),(R u110 Z2378 110)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z530 15),(R (R Z5319 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1538,(R (R (R Z6761 u68 68) u82 82) u116 116),Z1538,Z1538⟩,⟨(R u49 Z2610 49),(R (R (R Z7847 u44 44) u108 108) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3458⟩,⟨⟨(R u15 Z728 15),(R (R Z5409 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1812,Z6982,Z1812,Z1812⟩,(R Z2880 u40 40),Z3704⟩⟩,⟨⟨⟨Z152,(R (R Z4254 u22 22) u86 86),Z152,Z152⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z6082 u44 44) u108 108),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u104 Z2081 104),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u127 Z3152 127)⟩,⟨⟨Z364,(R (R Z4944 u22 22) u86 86),Z364,Z364⟩,⟨(R u92 Z1430 92),Z6626,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7618 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5339 u22 22) u86 86),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6817 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2731 113),Z3505⟩,⟨⟨(R u79 Z752 79),Z5484,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1881,(R (R Z7030 u44 44) u108 108),Z1881,Z1881⟩,(R u113 Z2947 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4290 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1260,(R Z6191 u82 82),Z1260,Z1260⟩,⟨(R u106 Z2172 106),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u110 Z3211 110)⟩,⟨⟨(R u65 Z434 65),(R (R Z5073 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,(R Z6706 u116 116),Z1470,Z1470⟩,⟨(R u49 Z2510 49),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3335⟩,⟨⟨(R u79 Z657 79),(R (R Z5362 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6858 u44 44) u68 68) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2776 u22 22),Z3596⟩,⟨⟨(R u79 Z788 79),Z5581,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z7077 u44 44) u108 108),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,Z2998,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),Z5811,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1990,(R (R Z7140 u44 44) u108 108),Z1990,Z1990⟩,(R u127 Z3049 127)⟩,⟨⟨Z282,Z4757,Z282,Z282⟩,⟨Z1308,Z6412,Z1308,Z1308⟩,⟨(R Z2317 u46 46),(R Z7368 u83 83),(R Z2317 u46 46),(R Z2317 u46 46)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u106 Z501 106),Z5139,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1506,(R (R (R Z6743 u44 44) u68 68) u108 108),Z1506,Z1506⟩,⟨(R u49 Z2548 49),(R (R Z7789 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3417⟩,⟨⟨(R u110 Z707 110),(R (R Z5386 u22 22) u86 86),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1786,(R Z6909 u82 82),Z1786,Z1786⟩,(R u127 Z2834 127),Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R (R (R Z6010 u44 44) u68 68) u108 108),Z1129,Z1129⟩,⟨(R u104 Z2065 104),(R Z7192 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u92 Z3101 92)⟩,⟨⟨(R u15 Z320 15),Z4874,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1364 u28 28),(R (R Z6552 u44 44) u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 Z2384 110),(R (R Z7583 u44 44) u108 108),(R u110 Z2384 110),(R u110 Z2384 110)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z544 79),(R (R Z5326 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1547 u86 86),(R (R (R (R Z6774 u44 44) u68 68) u83 83) u108 108),(R Z1547 u86 86),(R Z1547 u86 86)⟩,Z2652,Z3464⟩,⟨⟨(R u15 Z735 15),(R (R Z5413 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,Z6990,Z1817,Z1817⟩,(R (R Z2885 u24 24) u40 40),Z3719⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4259 u22 22) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1217 88),Z6098,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2104 u42 42),(R Z7248 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4949 u22 22) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z6662 u116 116),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7631 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3300 127)⟩,⟨⟨Z618,(R (R Z5343 u22 22) u86 86),Z618,Z618⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z6833 u68 68),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,(R u113 Z2739 113),Z3524⟩,⟨⟨(R u15 Z760 15),Z5529,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1894,(R Z7040 u82 82),Z1894,Z1894⟩,(R u113 Z2956 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4302 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1274,(R (R (R Z6215 u44 44) u82 82) u108 108),Z1274,Z1274⟩,⟨(R u106 Z2182 106),(R (R Z7290 u82 82) u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u110 Z3215 110)⟩,⟨⟨(R u65 Z447 65),(R (R Z5077 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,(R Z6718 u68 68),Z1480,Z1480⟩,⟨(R u113 Z2526 113),(R (R Z7736 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3351⟩,⟨⟨Z669,(R (R Z5367 u22 22) u86 86),Z669,Z669⟩,⟨Z1712,(R (R (R Z6869 u44 44) u68 68) u108 108),Z1712,Z1712⟩,Z2781,Z3616⟩,⟨⟨(R u79 Z793 79),Z5708,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u110 (R u104 Z1952 104) 110),Z7098,(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,(R u106 Z3007 106),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5748,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u110 Z1959 110),Z7106,(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3013⟩,⟨⟨Z244,Z4357,Z244,Z244⟩,⟨Z1287,(R (R (R Z6274 u44 44) u83 83) u108 108),Z1287,Z1287⟩,⟨(R Z2212 u44 44),(R Z7322 u83 83),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3221⟩,⟨⟨Z459,(R (R Z5083 u22 22) u86 86),Z459,Z459⟩,⟨Z1491,(R (R (R Z6726 u44 44) u68 68) u108 108),Z1491,Z1491⟩,⟨(R u113 Z2533 113),Z7747,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3373⟩,⟨⟨Z682,(R (R Z5372 u22 22) u86 86),Z682,Z682⟩,⟨(R Z1737 u42 42),(R (R (R Z6877 u44 44) u68 68) u108 108),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R Z2802 u86 86),Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1044 u22 22),Z5869,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2009 104),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z297 u86 86),(R (R Z4788 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1321,Z6494,Z1321,Z1321⟩,⟨(R u110 Z2328 110),(R (R (R Z7391 u44 44) u83 83) u108 108),(R u110 Z2328 110),(R u110 Z2328 110)⟩,(R u127 Z3252 127)⟩,⟨⟨Z506,Z5164,Z506,Z506⟩,⟨Z1516,(R (R Z6749 u68 68) u82 82),Z1516,Z1516⟩,⟨(R u113 Z2573 113),(R (R Z7810 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3436⟩,⟨⟨(R u110 Z713 110),(R (R Z5394 u22 22) u86 86),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1797,(R Z6921 u83 83),Z1797,Z1797⟩,(R u127 Z2847 127),Z3683⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4060 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),Z6030,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2071 104),(R Z7218 u82 82),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z4937 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1393 u83 83),Z6568,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u110 Z2390 110),(R (R Z7592 u44 44) u108 108),(R u110 Z2390 110),(R u110 Z2390 110)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z5331 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1553,(R (R (R Z6788 u44 44) u68 68) u108 108),Z1553,Z1553⟩,Z2700,Z3491⟩,⟨⟨(R u79 Z744 79),Z5420,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1834,(R (R Z7004 u44 44) u108 108),Z1834,Z1834⟩,Z2912,Z3739⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4270 u22 22) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1235,(R (R Z6150 u44 44) u108 108),Z1235,Z1235⟩,⟨(R u106 Z2112 106),(R Z7256 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R Z3198 u46 46)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4975,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R (R Z6680 u44 44) u108 108) u116 116),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z7695,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,Z3320⟩,⟨⟨(R u15 Z634 15),(R (R Z5351 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u92 Z1645 92),(R Z6846 u68 68),(R u92 Z1645 92),(R u92 Z1645 92)⟩,Z2753,Z3560⟩,⟨⟨(R u15 Z765 15),Z5541,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1922,(R (R Z7050 u82 82) u116 116),Z1922,Z1922⟩,Z2978,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5755,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1963 104),Z7127,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u63 Z3025 63)⟩,⟨⟨Z262,Z4615,Z262,Z262⟩,⟨Z1295,Z6312,Z1295,Z1295⟩,⟨Z2235,(R (R (R Z7348 u44 44) u83 83) u108 108),Z2235,Z2235⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z483 u42 42),(R (R Z5087 u22 22) u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1496,(R (R Z6731 u68 68) u82 82),Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R (R Z7761 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3392⟩,⟨⟨(R Z695 u46 46),(R (R Z5378 u22 22) u86 86),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u106 Z1756 106),Z6891,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2806,Z3639⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1064,(R Z5954 u68 68),Z1064,Z1064⟩,⟨(R u104 Z2058 104),(R Z7171 u116 116),(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3071⟩,⟨⟨(R u15 Z302 15),(R (R Z4794 u22 22) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u92 Z1330 92),(R (R Z6516 u44 44) u108 108),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2347,(R (R Z7448 u44 44) u108 108),Z2347,Z2347⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5316 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1530,(R (R Z6755 u68 68) u82 82),Z1530,Z1530⟩,⟨(R u49 Z2597 49),(R (R (R Z7834 u44 44) u108 108) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3452⟩,⟨⟨(R u110 Z717 110),(R (R Z5405 u22 22) u86 86),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1801,Z6960,Z1801,Z1801⟩,Z2855,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4127 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1165 88),Z6063,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2078 104),(R Z7226 u82 82),(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u63 Z3138 63)⟩,⟨⟨Z349,(R (R Z4941 u22 22) u86 86),Z349,Z349⟩,⟨(R u92 Z1426 92),(R (R Z6610 u44 44) u108 108),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u110 Z2394 110),Z7604,(R u110 Z2394 110),(R u110 Z2394 110)⟩,(R u127 Z3291 127)⟩,⟨⟨Z567,(R (R Z5336 u22 22) u86 86),Z567,Z567⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6812 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2718 49),Z3498⟩,⟨⟨(R u79 Z749 79),Z5451,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1873,(R (R Z7022 u44 44) u108 108),Z1873,Z1873⟩,(R u49 Z2932 49),Z3759⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4276 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1241,Z6166,Z1241,Z1241⟩,⟨(R u110 (R u106 Z2168 106) 110),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,(R Z3203 u46 46)⟩,⟨⟨(R u1 Z415 1),Z5010,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1453,(R (R Z6686 u44 44) u108 108),Z1453,Z1453⟩,⟨(R u110 (R u104 Z2494 104) 110),(R (R Z7707 u44 44) u108 108),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,Z3326⟩,⟨⟨(R u79 Z647 79),(R (R Z5355 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6854 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2765,Z3589⟩,⟨⟨(R u79 Z785 79),Z5558,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1931,(R Z7058 u83 83),Z1931,Z1931⟩,Z2992,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z889 u22 22),Z5759,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u110 Z1968 110),(R Z7134 u116 116),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u63 Z3036 63)⟩,⟨⟨(R Z271 u22 22),Z4742,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1305,(R Z6339 u116 116),Z1305,Z1305⟩,⟨(R Z2240 u108 108),(R Z7360 u83 83),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u106 Z495 106),Z5111,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1501,(R Z6739 u68 68),Z1501,Z1501⟩,⟨(R u49 Z2545 49),Z7768,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3397⟩,⟨⟨Z703,(R (R Z5382 u22 22) u86 86),Z703,Z703⟩,⟨Z1770,Z6899,Z1770,Z1770⟩,(R u63 Z2815 63),Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3986 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u86 86),(R Z5992 u68 68),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2062 104),(R (R (R (R Z7183 u44 44) u82 82) u83 83) u108 108),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R (R Z3095 u28 28) u44 44)⟩,⟨⟨(R u15 Z315 15),(R (R Z4798 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1355,Z6548,Z1355,Z1355⟩,⟨(R u110 (R u106 Z2379 106) 110),(R (R Z7482 u44 44) u108 108),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5323 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1539,(R (R Z6762 u68 68) u82 82),Z1539,Z1539⟩,⟨(R u113 Z2632 113),(R (R Z7848 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3460⟩,⟨⟨(R u15 Z730 15),(R (R Z5410 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1813,Z6984,Z1813,Z1813⟩,(R (R Z2882 u24 24) u40 40),Z3706⟩⟩,⟨⟨⟨Z156,(R (R Z4255 u22 22) u86 86),Z156,Z156⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z6083 u44 44) u108 108),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2082 104),(R (R Z7245 u82 82) u116 116),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4946 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z6654 u44 44) u108 108),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7620 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u92 Z594 92),(R (R Z5340 u22 22) u86 86),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6829 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2732 113),Z3506⟩,⟨⟨(R u79 Z754 79),Z5504,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1885,(R Z7034 u116 116),Z1885,Z1885⟩,(R u113 Z2952 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4294 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1267,(R Z6203 u82 82),Z1267,Z1267⟩,⟨(R u110 (R u106 Z2179 106) 110),(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,Z3212⟩,⟨⟨(R u65 Z437 65),(R (R Z5074 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,Z6710,Z1471,Z1471⟩,⟨(R u49 Z2518 49),(R (R Z7725 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3341⟩,⟨⟨(R u79 Z658 79),(R (R Z5363 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6860 u68 68) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2777 u22 22),Z3613⟩,⟨⟨(R u79 Z789 79),Z5608,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z7079 u116 116),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u106 Z3001 106),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z5812,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2001 u40 40),(R Z7142 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3050 127)⟩,⟨⟨Z291,Z4764,Z291,Z291⟩,⟨(R u92 Z1315 92),(R (R Z6430 u44 44) u108 108),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R Z2318 u46 46),(R (R (R Z7372 u44 44) u83 83) u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u63 Z3247 63)⟩,⟨⟨Z502,Z5144,Z502,Z502⟩,⟨Z1507,(R (R Z6745 u68 68) u116 116),Z1507,Z1507⟩,⟨(R u49 Z2549 49),(R (R Z7790 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3418⟩,⟨⟨Z708,(R (R Z5387 u22 22) u86 86),Z708,Z708⟩,⟨Z1787,(R (R (R Z6912 u44 44) u82 82) u108 108),Z1787,Z1787⟩,(R u127 Z2837 127),Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4046,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,(R (R (R Z6011 u44 44) u68 68) u108 108),Z1141,Z1141⟩,⟨(R u104 Z2067 104),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u92 Z3110 92)⟩,⟨⟨(R u79 Z328 79),Z4894,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1366 u28 28),(R Z6558 u116 116),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z7585 u116 116),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z545 79),(R (R Z5327 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1548 u86 86),(R (R (R Z6776 u68 68) u83 83) u116 116),(R Z1548 u86 86),(R Z1548 u86 86)⟩,Z2658,Z3465⟩,⟨⟨(R u15 Z739 15),(R (R Z5414 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1818,Z6991,Z1818,Z1818⟩,(R u104 Z2888 104),Z3722⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4262 u22 22) u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z6103 u82 82),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2105 u42 42),(R Z7249 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u88 Z382 88),(R (R Z4950 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6670,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7688,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3316⟩,⟨⟨(R u15 Z620 15),(R (R Z5346 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1629 u28 28),(R (R (R Z6834 u44 44) u68 68) u108 108),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R u113 Z2743 113),Z3536⟩,⟨⟨(R u15 Z761 15),Z5533,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1897,(R Z7042 u82 82),Z1897,Z1897⟩,(R u113 Z2958 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4303 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1282,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1282,Z1282⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z7291 u82 82) u116 116),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u110 Z3217 110)⟩,⟨⟨(R u65 Z449 65),(R (R Z5078 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,(R Z6720 u68 68),Z1481,Z1481⟩,⟨(R u113 Z2527 113),(R Z7738 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3352⟩,⟨⟨Z671,(R (R Z5368 u22 22) u86 86),Z671,Z671⟩,⟨(R Z1733 u42 42),(R Z6872 u68 68),(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z2790,Z3617⟩,⟨⟨(R u79 Z794 79),Z5721,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z1953 104),Z7099,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u106 Z3008 106),Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23831 ok23831)
