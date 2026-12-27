import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s27959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107215269298240) (lf 9002920942854914785348) (lf 57349)) (node (lf 33538124898317) (lf 9150449837458353291292) (lf 33538124898317) (lf 33538124898317)) (node (lf 47834326425623) (lf 1080977167783460942) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852565098911132447113276) (lf 122610311299164) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537246859) (lf 783705503087034384) (lf 10537246859) (lf 10537246859)) (node (lf 138001394393259) (lf 1008911876090232876) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218715) (lf 107758515421192) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293443) (lf 1098999263142838280) (lf 3293443) (lf 3293443))) (node (node (lf 10268893319) (lf 7379400274593406222360) (lf 10268893319) (lf 10268893319)) (node (lf 98531217821735768226848834) (lf 1116988373153251374) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 1004418175557320724) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 9002812830075578630164) (lf 3506491) (lf 3506491))) (node (node (lf 270363) (lf 8265069170114444247064) (lf 270363) (lf 270363)) (node (lf 61028197556295) (lf 9150593969139103825978) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681444) (lf 14966128696) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3309933) (lf 9003074050948594499626) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4630585349) (lf 1135017070347386952) (lf 4630585349) (lf 4630585349)) (node (lf 1974447) (lf 1008892084881096732) (lf 1974447) (lf 1974447)) (node (lf 8120885321) (lf 1117010363385823316) (lf 8120885321) (lf 8120885321)) (node (lf 1056879) (lf 76969572139016) (lf 1056879) (lf 1056879))) (node (node (lf 13892968591) (lf 9297942718657935556624) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311901) (lf 119852807913516) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827035) (lf 666609717040283660) (lf 1827035) (lf 1827035)) (node (lf 3457297) (lf 882782497342275596) (lf 3457297) (lf 3457297))) (node (node (lf 3825410057) (lf 963853888912719896) (lf 3825410057) (lf 3825410057)) (node (lf 8486466157489704943750) (lf 7600923349557583544374) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590572) (lf 14965735462) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3211591) (lf 8117450179329202356244) (lf 3211591) (lf 3211591))) (node (node (lf 1826971) (lf 8855419023669752184856) (lf 1826971) (lf 1826971)) (node (lf 1646737) (lf 9298086860234290741312) (lf 1646737) (lf 1646737)) (node (lf 16712130791) (lf 122608163815484) (lf 16712130791) (lf 16712130791)) (node (lf 3375485) (lf 9002920932959310135346) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9739988966106397196292) (lf 1117010368419266646) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550824083) (lf 9298239962830412316700) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449786056728) (lf 9150593984532266614870) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 2023647) (lf 846770192460890120) (lf 2023647) (lf 2023647))) (node (node (lf 5570207763) (lf 9298023783451228373008) (lf 5570207763) (lf 5570207763)) (node (lf 516143) (lf 1135039055815114796) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 909804096918732812) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 891789696731381772) (lf 3473695) (lf 3473695))) (node (node (lf 12550627475) (lf 9297942723055982067736) (lf 12550627475) (lf 12550627475)) (node (lf 50033081278475) (lf 1135007169977679926) (lf 50033081278475) (lf 50033081278475)) (node (lf 8855513644349823500462) (lf 105014769418282) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277139) (lf 120952453529638) (lf 3277139) (lf 3277139))) (node (node (lf 6510092321) (lf 981870486713892892) (lf 6510092321) (lf 6510092321)) (node (lf 1089990970954113218) (lf 9298239982621621616704) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140754200477940) (lf 1062957271447494724) (lf 140754200477940) (lf 140754200477940)) (node (lf 83565836787736) (lf 1062957271447273528) (lf 83565836787736) (lf 83565836787736)))) (node (node (node (lf 11476885643) (lf 7600743184681767469072) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 1008906378532012076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 14966128703) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050865) (lf 129749620293640) (lf 17249050865) (lf 17249050865))) (node (node (lf 10182981044251920580612) (lf 8265105194513416765456) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 581699) (lf 7379562416274619760686) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1004400583371014164) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 9002893890470824935436) (lf 3408175) (lf 3408175))) (node (node (lf 85837127537679366701088780) (lf 7600923333064909127704) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14832722117) (lf 8265042167208377647162) (lf 14832722117) (lf 14832722117)) (node (lf 7986896979) (lf 1004423675128807474) (lf 7986896979) (lf 7986896979)) (node (lf 3514795) (lf 846770192461004842) (lf 3514795) (lf 3514795))) (node (node (lf 10847144907794593103878) (lf 8264961085922410414108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7852499029) (lf 8855401035659521736776) (lf 7852499029) (lf 7852499029)) (node (lf 16846315739) (lf 990902975072010314) (lf 16846315739) (lf 16846315739)) (node (lf 107212853379100) (lf 8707746011679214305340) (lf 107212853379100) (lf 107212853379100))))) (node (node (node (node (lf 548869) (lf 1116999922857476160) (lf 1062957271447568452) (lf 548869)) (node (lf 1351112876580225036) (lf 7896107269240841109532) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1108007568553951430) (lf 8265105228598277226574) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224653501) (lf 1099000919389798492) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1140973575) (lf 963849490866208784) (lf 1140973575) (lf 1140973575)) (node (lf 9224227824150620029082) (lf 927851479636181036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 122609640030216) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178761) (lf 666609714423037964) (lf 3178761) (lf 3178761))) (node (node (lf 14429642899) (lf 8043483061248158040088) (lf 14429642899) (lf 14429642899)) (node (lf 118211393167559) (lf 9150548926545760272430) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 81370840555540) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 909808493555810324) (lf 3408193) (lf 3408193))) (node (node (lf 778267) (lf 963853888913047576) (lf 778267) (lf 778267)) (node (lf 12322920488879339913230) (lf 7600959383852160712768) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028083) (lf 134155384815672) (lf 139104933028083) (lf 139104933028083)) (node (lf 3408241) (lf 990889780730855474) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1543577607) (lf 1117005970372755534) (lf 1543577607) (lf 1543577607)) (node (lf 1974417) (lf 8043744272225569259548) (lf 1974417) (lf 1974417)) (node (lf 8120967253) (lf 1117012562409111636) (lf 8120967253) (lf 8120967253)) (node (lf 909407) (lf 990868890009567240) (lf 909407) (lf 909407))) (node (node (lf 10035172900632860393480) (lf 8264961079325340647440) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 139101174472891) (lf 138546787287084) (lf 139101174472891) (lf 139101174472891)) (node (lf 12987084341976450695200) (lf 765688908842614796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195157) (lf 1098955282677284876) (lf 3195157) (lf 3195157))) (node (node (lf 10268885140) (lf 1116976278525018136) (lf 10268885140) (lf 10268885140)) (node (lf 40136939708425) (lf 9298023804341949300790) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211051) (lf 122608700391462) (lf 7584211051) (lf 7584211051)) (node (lf 3342663) (lf 8117513229723985657876) (lf 3342663) (lf 3342663))) (node (node (lf 1826959) (lf 9150593950447406153752) (lf 1826959) (lf 1826959)) (node (lf 1728595) (lf 1080969471202066496) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 891820484734795844) (lf 16577880247) (lf 16577880247)) (node (lf 3506557) (lf 9003074055346641010738) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1138699) (lf 1080987068958376032) (lf 1138699) (lf 1138699)) (node (lf 16443220147) (lf 900815587817930796) (lf 16443220147) (lf 16443220147)) (node (lf 67626206978123) (lf 8855446081551400173658) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105473) (lf 93465468026888) (lf 2105473) (lf 2105473))) (node (node (lf 10134659219) (lf 8265042144118633463824) (lf 10134659219) (lf 10134659219)) (node (lf 1564847) (lf 7379517380278345973806) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1004423672578670604) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 76972793724940) (lf 3211559) (lf 3211559))) (node (node (lf 14698373275) (lf 819738700702728216) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519691862294538) (lf 9150593966940080570422) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242088) (lf 1004411579963850794) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391835) (lf 945859281344233510) (lf 3391835) (lf 3391835))) (node (node (lf 15100813469) (lf 1134992876326191132) (lf 15100813469) (lf 15100813469)) (node (lf 8929206034056095482002) (lf 8043708267617806041160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17181909238) (lf 1099000917779185732) (lf 17181909238) (lf 17181909238)) (node (lf 900827138058944536) (lf 1098989367538040888) (lf 900827138058944536) (lf 900827138058944536)))) (node (node (node (lf 15944059559947) (lf 8264825971336519286800) (lf 15944059559947) (lf 15944059559947)) (node (lf 1107989974220161174) (lf 864793387331960876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555816989) (lf 105013292728328) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018081) (lf 909830483788398600) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268876947) (lf 8265123208911926280208) (lf 10268876947) (lf 10268876947)) (node (lf 1630403) (lf 900815588623450158) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 122605479067668) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522863) (lf 990868890815528972) (lf 3522863) (lf 3522863))) (node (node (lf 85837127663781805736230924) (lf 8855301930079440338968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15906463885) (lf 8265069188806141919290) (lf 15906463885) (lf 15906463885)) (node (lf 16577896691) (lf 1098983324385181746) (lf 16577896691) (lf 16577896691)) (node (lf 3228003) (lf 93465468141610) (lf 3228003) (lf 3228003))) (node (node (lf 58827026571307) (lf 7379535384781250838556) (lf 58827026571307) (lf 58827026571307)) (node (lf 7852433429) (lf 8855419050058031251528) (lf 7852433429) (lf 7852433429)) (node (lf 16846119099) (lf 1062960569982378058) (lf 16846119099) (lf 16846119099)) (node (lf 100060054863916) (lf 909830485801779260) (lf 100060054863916) (lf 100060054863916))))) (node (node (node (node (lf 77978150488493595035746308) (lf 963880284506996808) (lf 9003002015344788996178) (lf 77978150488493595035746308)) (node (lf 11142328850567594852390) (lf 9150485866255372320796) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798001593970114710) (lf 8855446074954330406990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104127525053) (lf 134153237332072) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5301723143) (lf 6862972500923845558288) (lf 5301723143) (lf 5301723143)) (node (lf 35738222026797) (lf 1080973869248479276) (lf 35738222026797) (lf 35738222026797)) (node (lf 16980353181) (lf 6980100104) (lf 16980353181) (lf 16980353181)) (node (lf 3293449) (lf 7453151215494289850380) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 9297861658262689251352) (lf 1253401) (lf 1253401)) (node (lf 127008023109831) (lf 9298167915131978907694) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 1062972117538930708) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 1098959680723943444) (lf 3547567) (lf 3547567))) (node (node (lf 1319067) (lf 1116976278525345816) (lf 1319067) (lf 1319067)) (node (lf 8781650092016033906830) (lf 8265042170506912530496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555110105330) (lf 909830485197799484) (lf 138555110105330) (lf 138555110105330)) (node (lf 3539313) (lf 7231970451485188653106) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4764917767) (lf 123158389325908) (lf 4764917767) (lf 4764917767)) (node (lf 63225878437907) (lf 9298122869240100470812) (lf 63225878437907) (lf 63225878437907)) (node (lf 8120868889) (lf 1135030259721961556) (lf 8120868889) (lf 8120868889)) (node (lf 2105583) (lf 81367618715656) (lf 2105583) (lf 2105583))) (node (node (lf 1224996691971768328) (lf 837748701165731856) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12953559197) (lf 1135024762163740716) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 105012756152332) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 9002776796880513089548) (lf 3375389) (lf 3375389))) (node (node (lf 3959660571) (lf 7084333434206809341976) (lf 3959660571) (lf 3959660571)) (node (lf 7047028805) (lf 9150485880549023481910) (lf 7047028805) (lf 7047028805)) (node (lf 7449960527) (lf 122610311200806) (lf 7449960527) (lf 7449960527)) (node (lf 3260747) (lf 9003074038853966594068) (lf 3260747) (lf 3260747))) (node (node (lf 2214830097) (lf 9298275989428408090648) (lf 2214830097) (lf 2214830097)) (node (lf 63228026216531) (lf 8855401031261475225664) (lf 63228026216531) (lf 63228026216531)) (node (lf 9150697582724241866934) (lf 945863686705791044) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3408255) (lf 103361072824376) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2885804043) (lf 1135043458626453624) (lf 2885804043) (lf 2885804043)) (node (lf 1548437) (lf 1080959575597105196) (lf 1548437) (lf 1548437)) (node (lf 104576584825608357357961242) (lf 9298276025712291807322) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067521) (lf 1098976173398310920) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161240211) (lf 8265069165716397735952) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705601592) (lf 7084387489496965791790) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258181) (lf 1062926485121916940) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 8117414146134136815628) (lf 3326247) (lf 3326247))) (node (node (lf 51129237069837) (lf 7084387477402337886232) (lf 51129237069837) (lf 51129237069837)) (node (lf 15772377291) (lf 7379562422871689527354) (lf 15772377291) (lf 15772377291)) (node (lf 1657395039200706664) (lf 1004423674591936554) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3178845) (lf 1098981670956531750) (lf 3178845) (lf 3178845))) (node (node (lf 15101075617) (lf 783712102706954268) (lf 15101075617) (lf 15101075617)) (node (lf 5704933397) (lf 9298086864632337252424) (lf 5704933397) (lf 5704933397)) (node (lf 8389615675) (lf 1004423676470984774) (lf 8389615675) (lf 8389615675)) (node (lf 963877532842246168) (lf 1098999263142838328) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 24740957921293) (lf 702640709660016656) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524279136281) (lf 1008908577555300396) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 14965587976) (lf 68725987057749) (lf 68725987057749)) (node (lf 9482761497348356702400) (lf 1062952873400696840) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1237015) (lf 9150593946049359642640) (lf 1237015) (lf 1237015)) (node (lf 11953940565910847266882) (lf 9298059828740921819182) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13282160193960349040712) (lf 882810540257738772) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309875) (lf 9003074034455920082956) (lf 3309875) (lf 3309875))) (node (node (lf 121506572181645) (lf 900803493995544600) (lf 121506572181645) (lf 121506572181645)) (node (lf 1941725) (lf 1008908577555513402) (lf 1941725) (lf 1941725)) (node (lf 16577880275) (lf 107764957872184) (lf 16577880275) (lf 16577880275)) (node (lf 3211625) (lf 8117414162626811232298) (lf 3211625) (lf 3211625))) (node (node (lf 102816082649227) (lf 9150422815860589019164) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 9150593976835685220424) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366109) (lf 1004423677276291154) (lf 68727329366109) (lf 68727329366109)) (node (lf 1008913530592428078) (lf 990895279094595644) (lf 1008913530592428078) (lf 1008913530592428078))))) (node (node (node (node (lf 1597587) (lf 1008916280780783688) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 9150512887853136592924) (lf 16040452267) (lf 16040452267)) (node (lf 5839167513) (lf 9298276019115222040654) (lf 5839167513) (lf 5839167513)) (node (lf 9445872513899808129212) (lf 1099008059235991647) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11745222795) (lf 7895990169053459496976) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860077) (lf 981897974504865836) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 129757338238984) (lf 778331) (lf 778331)) (node (lf 3260685) (lf 9002677717688710758412) (lf 3260685) (lf 3260685))) (node (node (lf 18143619751945) (lf 864774695634173976) (lf 18143619751945) (lf 18143619751945)) (node (lf 8486466157489772093634) (lf 7084387493895012302902) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930661) (lf 122606955348006) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260741) (lf 846758100785922068) (lf 3260741) (lf 3260741))) (node (node (lf 1826977) (lf 8855401009271242670104) (lf 1826977) (lf 1826977)) (node (lf 1695889) (lf 927847081992372288) (lf 1695889) (lf 1695889)) (node (lf 8121147447) (lf 1004418178241675324) (lf 8121147447) (lf 8121147447)) (node (lf 3252619) (lf 9002857882564526833714) (lf 3252619) (lf 3252619)))) (node (node (node (lf 108861718642823) (lf 138551552344148) (lf 108861718642823) (lf 108861718642823)) (node (lf 11289920815357025861650) (lf 8855446047466539712540) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120770585) (lf 8265123247394833252438) (lf 8120770585) (lf 8120770585)) (node (lf 2056431) (lf 1098959680723648520) (lf 2056431) (lf 2056431))) (node (node (lf 1204243) (lf 7600923328666862616592) (lf 1204243) (lf 1204243)) (node (lf 1135012671898730652) (lf 1080987063388209196) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 882810539720867852) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 801717706465624076) (lf 3522845) (lf 3522845))) (node (node (lf 10537361555) (lf 7895990173451506008088) (lf 10537361555) (lf 10537361555)) (node (lf 13490512069) (lf 9150512902146787754038) (lf 13490512069) (lf 13490512069)) (node (lf 16040943791) (lf 129757338239014) (lf 16040943791) (lf 16040943791)) (node (lf 3490127) (lf 882803388063301670) (lf 3490127) (lf 3490127))) (node (node (lf 4362346521) (lf 900805692213264412) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020455122562727954) (lf 8855446067257749012544) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131113) (lf 1004423676336767044) (lf 8121131113) (lf 8121131113)) (node (lf 900827137522073616) (lf 909834881834975288) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 10403029131) (lf 6715299469142098378768) (lf 10403029131) (lf 10403029131)) (node (lf 134153036513428) (lf 864791188308672556) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029675210) (lf 9298276037806919712880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969249) (lf 111055640920072) (lf 8657969249) (lf 8657969249))) (node (node (lf 46731190509587) (lf 1008885487811330064) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953559201) (lf 8264979110216524578862) (lf 12953559201) (lf 12953559201)) (node (lf 7986815079) (lf 105013292875796) (lf 7986815079) (lf 7986815079)) (node (lf 3309867) (lf 7305793435686459179020) (lf 3309867) (lf 3309867))) (node (node (lf 51129237020685) (lf 8855274908481676066840) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663173) (lf 9150449853951027707962) (lf 1663173) (lf 1663173)) (node (lf 2105585) (lf 97860763189298) (lf 2105585) (lf 2105585)) (node (lf 3375457) (lf 1098986069003108390) (lf 3375457) (lf 3375457))) (node (node (lf 417827) (lf 9297942725255005323292) (lf 417827) (lf 417827)) (node (lf 64327135158341) (lf 1080973869248577608) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 1062972120894373958) (lf 16980599027) (lf 16980599027)) (node (lf 1116999920173121560) (lf 7305793462074738245692) (lf 1116999920173121560) (lf 1116999920173121560)))) (node (node (node (lf 9887652997285959254020) (lf 702640712344371216) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33539064487979) (lf 900825483422728236) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441861204) (lf 6375800840) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3219847) (lf 1062957271447273480) (lf 3219847) (lf 3219847))) (node (node (lf 5838675991) (lf 702645107706527768) (lf 5838675991) (lf 5838675991)) (node (lf 11953940565910645915652) (lf 963865983540953134) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 909808494965243924) (lf 1925227) (lf 1925227)) (node (lf 3178809) (lf 1098959680723795988) (lf 3178809) (lf 3178809))) (node (node (lf 8117414157133615939732) (lf 9150485864056349065240) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14832672909) (lf 8265105217603160948794) (lf 14832672909) (lf 14832672909)) (node (lf 2007157) (lf 115461539381304) (lf 2007157) (lf 2007157)) (node (lf 3178861) (lf 882798992432857130) (lf 3178861) (lf 3178861))) (node (node (lf 128655344124075) (lf 864776895999770652) (lf 128655344124075) (lf 128655344124075)) (node (lf 5839151127) (lf 9298276015816687157320) (lf 5839151127) (lf 5839151127)) (node (lf 114852675792889672658419804) (lf 1062972121699680338) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 107214598209590) (lf 1098981670956892220) (lf 107214598209590) (lf 107214598209590)))))) (node (node (node (node (node (lf 90117) (lf 963877535526600768) (lf 8117513256112264724548) (lf 90117)) (node (lf 59927477723179) (lf 9298023790048298139676) (lf 59927477723179) (lf 59927477723179)) (node (lf 135804116164807) (lf 1117005965339295822) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 1062970465587028060) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537279629) (lf 819734300642869264) (lf 10537279629) (lf 10537279629)) (node (lf 102816351084699) (lf 1080969471201902636) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977949) (lf 122608700391432) (lf 123709890977949) (lf 123709890977949)) (node (lf 3318163) (lf 129749620686856) (lf 3318163) (lf 3318163))) (node (node (lf 12282175639) (lf 7600761203478323494936) (lf 12282175639) (lf 12282175639)) (node (lf 98530627489893313900199942) (lf 1135002771931168814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 990873288258060308) (lf 16040960235) (lf 16040960235)) (node (lf 3522875) (lf 846758097833099284) (lf 3522875) (lf 3522875))) (node (node (lf 270351) (lf 8855364980474223640600) (lf 270351) (lf 270351)) (node (lf 43435743043599) (lf 9298167921729048674362) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724918087124272316500) (lf 129755190755384) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3342701) (lf 846774590507515954) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1409392645) (lf 113262784577614) (lf 1409392645) (lf 1409392645)) (node (lf 12953444497) (lf 1080949679992766492) (lf 12953444497) (lf 12953444497)) (node (lf 5839069209) (lf 1135024762163740756) (lf 5839069209) (lf 5839069209)) (node (lf 1056863) (lf 846753699786227720) (lf 1056863) (lf 1056863))) (node (node (lf 1187857) (lf 7084369458605781860368) (lf 1187857) (lf 1187857)) (node (lf 68723570745373) (lf 123151745450028) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827031) (lf 1004384090159480844) (lf 1827031) (lf 1827031)) (node (lf 3490065) (lf 909804095509151756) (lf 3490065) (lf 3490065))) (node (node (lf 87971199107220) (lf 981868287690637336) (lf 87971199107220) (lf 87971199107220)) (node (lf 1646665) (lf 864791189650931766) (lf 1646665) (lf 1646665)) (node (lf 16980484331) (lf 103358321360934) (lf 16980484331) (lf 16980484331)) (node (lf 3227975) (lf 882786897804951572) (lf 3227975) (lf 3227975))) (node (node (lf 1237135) (lf 9150566928849641881624) (lf 1237135) (lf 1237135)) (node (lf 1974497) (lf 963875879145603136) (lf 1974497) (lf 1974497)) (node (lf 16712130775) (lf 1062954528037240892) (lf 16712130775) (lf 16712130775)) (node (lf 3391869) (lf 9002956961756329164850) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79791760533807327459983364) (lf 1135024766928781398) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16308986035) (lf 9298275991627431346204) (lf 16308986035) (lf 16308986035)) (node (lf 12691900407449651839000) (lf 9298167937122211463254) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2023615) (lf 882798990016725000) (lf 2023615) (lf 2023615))) (node (node (lf 3422773267) (lf 900799095949033488) (lf 3422773267) (lf 3422773267)) (node (lf 1581247) (lf 1135043453861691436) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 945860934504169484) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 909804095509299212) (lf 3490079) (lf 3490079))) (node (node (lf 14698111123) (lf 6863008534118911098904) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519692063694914) (lf 8265105215404137693238) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 882810541734133802) (lf 1974385) (lf 1974385)) (node (lf 3178841) (lf 129749620293670) (lf 3178841) (lf 3178841))) (node (node (lf 10805813401) (lf 1008892084880769052) (lf 10805813401) (lf 10805813401)) (node (lf 981902380672499858) (lf 9298276011418640646208) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140754200477940) (lf 1062972120760156228) (lf 140754200477940) (lf 140754200477940)) (node (lf 83567380365336) (lf 1098986069003108408) (lf 83567380365336) (lf 83567380365336)))) (node (node (node (lf 13624500363) (lf 684626313834856464) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 1080963973643681836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 105012755791880) (lf 1810525) (lf 1810525)) (node (lf 17249050849) (lf 134148203675656) (lf 17249050849) (lf 17249050849))) (node (node (lf 10182981046450943836164) (lf 8855401004873196158992) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 614467) (lf 864786791604420654) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 81368088772628) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 891789699013197836) (lf 3440943) (lf 3440943))) (node (node (lf 85837127663781805736280084) (lf 864774696976515096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906463941) (lf 8855337977568157040698) (lf 15906463941) (lf 15906463941)) (node (lf 7986896947) (lf 105015306682418) (lf 7986896947) (lf 7986896947)) (node (lf 3539297) (lf 882798990016839722) (lf 3539297) (lf 3539297))) (node (node (lf 10847144912192639614982) (lf 9150404801462079504412) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241820693) (lf 9150548940839411433544) (lf 6241820693) (lf 6241820693)) (node (lf 16846315707) (lf 1004423676739420234) (lf 16846315707) (lf 16846315707)) (node (lf 963877533110681628) (lf 9002893916859104002108) (lf 963877533110681628) (lf 963877533110681628))))) (node (node (node (node (lf 90119) (lf 1135014321366990912) (lf 1098986069003403332) (lf 90119)) (node (lf 1351139265865949226) (lf 8043681221830785957916) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 999917328870719638) (lf 9150548944137946316878) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664527069) (lf 129755190755432) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3154255887) (lf 1008885487811002384) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150619963546) (lf 109956800512044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980386013) (lf 120952655151112) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 6936642381429482881036) (lf 3211529) (lf 3211529))) (node (node (lf 12282159239) (lf 8264843990133075312664) (lf 12282159239) (lf 12282159239)) (node (lf 113812943986823) (lf 9298122879135705120814) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 122605479460884) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 990873288056438804) (lf 3473729) (lf 3473729))) (node (node (lf 516111) (lf 981868287690965016) (lf 516111) (lf 516111)) (node (lf 13893198023) (lf 900825484228100160) (lf 13893198023) (lf 13893198023)) (node (lf 16712114419) (lf 882810542942093372) (lf 16712114419) (lf 16712114419)) (node (lf 3457393) (lf 97863514652722) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2617319431) (lf 117653516222531) (lf 2617319431) (lf 2617319431)) (node (lf 131954281660560) (lf 8265105201110486532124) (lf 131954281660560) (lf 131954281660560)) (node (lf 6510256153) (lf 1135026961187029076) (lf 6510256153) (lf 6510256153)) (node (lf 115457138689183988937637950) (lf 76972793364488) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1224988445433233416) (lf 9150404794865009737744) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12685107357) (lf 1008923970718318636) (lf 12685107357) (lf 12685107357)) (node (lf 17248821469) (lf 801717705861644300) (lf 17248821469) (lf 17248821469)) (node (lf 3277077) (lf 765688906225369100) (lf 3277077) (lf 3277077))) (node (node (lf 10738671766) (lf 1134990677302935576) (lf 10738671766) (lf 10738671766)) (node (lf 7047028807) (lf 7600959378354602573878) (lf 7047028807) (lf 7047028807)) (node (lf 7584211047) (lf 122608834625574) (lf 7584211047) (lf 7584211047)) (node (lf 3162443) (lf 9002956945263654748180) (lf 3162443) (lf 3162443))) (node (node (lf 8191210140627507527822) (lf 9298167903037351002136) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033618231379) (lf 1116998268757901376) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781975) (lf 909834889686761540) (lf 16577781975) (lf 16577781975)) (node (lf 3539325) (lf 882808885621522488) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1812045835) (lf 1117015865977405536) (lf 1812045835) (lf 1812045835)) (node (lf 1466517) (lf 95663149137964) (lf 1466517) (lf 1466517)) (node (lf 51133398212635) (lf 9150593986731289870426) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658067577) (lf 1062942977795899400) (lf 8658067577) (lf 8658067577))) (node (node (lf 10403094675) (lf 8855337954478412857360) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 819750795330633774) (lf 1581121) (lf 1581121)) (node (lf 133056612319426) (lf 105012756545548) (lf 133056612319426) (lf 133056612319426)) (node (lf 3227943) (lf 1062926485121597452) (lf 3227943) (lf 3227943))) (node (node (lf 8043618171440365453450) (lf 8264961083723387158552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291233317385788735498) (lf 9298167919530025418806) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662171752) (lf 945860936517435434) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3440987) (lf 990895278289027110) (lf 3440987) (lf 3440987))) (node (node (lf 10805780625) (lf 6862972507520915324956) (lf 10805780625) (lf 10805780625)) (node (lf 6241820755) (lf 8265069196502723313736) (lf 6241820755) (lf 6241820755)) (node (lf 17181909236) (lf 909835982755938374) (lf 17181909236) (lf 17181909236)) (node (lf 927848735823216664) (lf 1098993765584617528) (lf 927848735823216664) (lf 927848735823216664)))) (node (node (node (lf 24740152582155) (lf 8855121781696298680336) (lf 24740152582155) (lf 24740152582155)) (node (lf 135252682399894) (lf 900822184887795756) (lf 135252682399894) (lf 135252682399894)) (node (lf 68725718605909) (lf 81370235961352) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018049) (lf 945859281344233480) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537312403) (lf 8855419019271705673744) (lf 10537312403) (lf 10537312403)) (node (lf 1663171) (lf 7896107279136445759534) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 860290892853379092) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 8707854071681992327180) (lf 3162419) (lf 3162419))) (node (node (lf 86322065875085) (lf 9150449835259330035736) (lf 86322065875085) (lf 86322065875085)) (node (lf 1810629) (lf 9298086856935755857978) (lf 1810629) (lf 1810629)) (node (lf 16846332147) (lf 1099000916571226162) (lf 16846332147) (lf 16846332147)) (node (lf 3309923) (lf 1062942977796014122) (lf 3309923) (lf 3309923))) (node (node (lf 58827831894059) (lf 837755298235498524) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045637) (lf 9150566955237920948296) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298289549712696230074) (lf 1062972121162809418) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 107215269134380) (lf 8117513251714218213436) (lf 107215269134380) (lf 107215269134380))))) (node (node (node (node (lf 1138823) (lf 981894683016511560) (lf 1098999263142936668) (lf 1138823)) (node (lf 11142328850567594852366) (lf 9298059818845317169180) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510272597) (lf 9150593980134220103758) (lf 6510272597) (lf 6510272597)) (node (lf 9445872513900345131228) (lf 134148204068959) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5301985295) (lf 7084333429808762830864) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026781) (lf 1117002666804314156) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520860) (lf 14966128648) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326217) (lf 8117234002149041668108) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 783709901133545496) (lf 13745439023113) (lf 13745439023113)) (node (lf 118211393151111) (lf 9150666020136072118318) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 1098983322371915796) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 7231970434992514236436) (lf 3178821) (lf 3178821))) (node (node (lf 1319063) (lf 1134990677303263256) (lf 1319063) (lf 1319063)) (node (lf 1695945) (lf 8855337980866691924032) (lf 1695945) (lf 1695945)) (node (lf 2023543) (lf 1004413780195098684) (lf 2023543) (lf 2023543)) (node (lf 3178869) (lf 7748479285549995622450) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4765048839) (lf 131954482479188) (lf 4765048839) (lf 4765048839)) (node (lf 11289668611578869858322) (lf 8265123215508996046876) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8120967241) (lf 1117024657037197396) (lf 8120967241) (lf 8120967241)) (node (lf 2105567) (lf 846758097832804360) (lf 2105567) (lf 2105567))) (node (node (lf 9731956877) (lf 9150422809263519252496) (lf 9731956877) (lf 9731956877)) (node (lf 16980123837) (lf 1008926169741606956) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 122604942196748) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 801717703244398604) (lf 3391773) (lf 3391773))) (node (node (lf 6107144219) (lf 7379481339386699038744) (lf 6107144219) (lf 6107144219)) (node (lf 4899512329) (lf 9298059833138968330294) (lf 4899512329) (lf 4899512329)) (node (lf 7449960495) (lf 12818645030) (lf 7449960495) (lf 7449960495)) (node (lf 3293515) (lf 93462246801446) (lf 3293515) (lf 3293515))) (node (node (lf 4362346525) (lf 819740897712635932) (lf 4362346525) (lf 4362346525)) (node (lf 50033618214931) (lf 8265123235300205346880) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 945863680263340100) (lf 2039929) (lf 2039929)) (node (lf 3506559) (lf 1062952873400696888) (lf 3506559) (lf 3506559)))) (node (node (node (lf 5033385995) (lf 5756068777307456864272) (lf 5033385995) (lf 5033385995)) (node (lf 2007229) (lf 1116988373152940076) (lf 2007229) (lf 2007229)) (node (lf 104576584825608357357895706) (lf 9150666047623862812768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034801) (lf 103358120001544) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161436819) (lf 9150512881256066826256) (lf 14161436819) (lf 14161436819)) (node (lf 96718788228421268288241696) (lf 7379535394676855488558) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 1098983321835044876) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 846753702739410956) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 7379535382582227583000) (lf 18143888187405) (lf 18143888187405)) (node (lf 14698504331) (lf 7600923351756606799930) (lf 14698504331) (lf 14698504331)) (node (lf 16175194349) (lf 105014769811498) (lf 16175194349) (lf 16175194349)) (node (lf 3244381) (lf 909834881834975270) (lf 3244381) (lf 3244381))) (node (node (lf 8265006124671490523280) (lf 8264925057125391384604) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 51132995625029) (lf 963880277192114248) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332443) (lf 108858631249990) (lf 8255332443) (lf 8255332443)) (node (lf 981891931351760920) (lf 129749620686904) (lf 981891931351760920) (lf 981891931351760920)))) (node (node (node (lf 9887580933094851559428) (lf 6420169578360718196752) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 66524816023577) (lf 1080966172666970156) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555767837) (lf 105014769303560) (lf 53332555767837) (lf 53332555767837)) (node (lf 3162371) (lf 1098981670956531720) (lf 3162371) (lf 3162371))) (node (node (lf 1677910035) (lf 9298167898639304491024) (lf 1677910035) (lf 1677910035)) (node (lf 11953868501719538221060) (lf 927837186387722286) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282196222757368004680) (lf 882786897200971796) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326259) (lf 81367618863124) (lf 3326259) (lf 3326259))) (node (node (lf 121508719730837) (lf 7896107267041817853976) (lf 121508719730837) (lf 121508719730837)) (node (lf 1810573) (lf 1080966172667183162) (lf 1810573) (lf 1810573)) (node (lf 16846315731) (lf 107758515421240) (lf 16846315731) (lf 16846315731)) (node (lf 3260777) (lf 846770195413827626) (lf 3260777) (lf 3260777))) (node (node (lf 129205167055019) (lf 9297996768450533867548) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761367) (lf 9298167929425630068808) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 115461539561554) (lf 68727329366077) (lf 68727329366077)) (node (lf 1116999921649516590) (lf 8707854098070271393852) (lf 1116999921649516590) (lf 1116999921649516590))))) (node (node (node (node (lf 106662426919046) (lf 1117002666804314147) (lf 106662426919046) (lf 106662426919046)) (node (lf 1071961176664260750) (lf 9298086840443081441308) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510272585) (lf 981902372551442516) (lf 6510272585) (lf 6510272585)) (node (lf 9335178535360133824700) (lf 1099008066416705644) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 13892706443) (lf 8264925050528321617936) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860061) (lf 1008919572671741996) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 134153237331976) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 801717702841647116) (lf 3326221) (lf 3326221))) (node (node (lf 31337759285257) (lf 900803493190008856) (lf 31337759285257) (lf 31337759285257)) (node (lf 7896134315035445444742) (lf 8264979114614571089974) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930605) (lf 105015306240038) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293509) (lf 8707709960891962720276) (lf 3293509) (lf 3293509))) (node (node (lf 1269911) (lf 9150548914451132366872) (lf 1269911) (lf 1269911)) (node (lf 15101190345) (lf 8043708263219759530048) (lf 15101190345) (lf 15101190345)) (node (lf 7986896951) (lf 990895278490615868) (lf 7986896951) (lf 7986896951)) (node (lf 3449251) (lf 882803390479368242) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13745036271621) (lf 981902379597906006) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550856883) (lf 9150593952646429409308) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449786155080) (lf 9150566962934502342742) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 2056415) (lf 3758407688) (lf 2056415) (lf 2056415))) (node (node (lf 1543675923) (lf 864770298930003984) (lf 1543675923) (lf 1543675923)) (node (lf 532543) (lf 1117015860944044076) (lf 532543) (lf 532543)) (node (lf 942187) (lf 882782499154460684) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 9002812825677532119052) (lf 3359007) (lf 3359007))) (node (node (lf 10537361547) (lf 8264925054926368129048) (lf 10537361547) (lf 10537361547)) (node (lf 13490503876) (lf 1008906378532257846) (lf 13490503876) (lf 13490503876)) (node (lf 16040911055) (lf 134153237332006) (lf 16040911055) (lf 16040911055)) (node (lf 3539279) (lf 1098976173398310950) (lf 3539279) (lf 3539279))) (node (node (lf 6509830169) (lf 927827290380140572) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020456222074355730) (lf 9150593972437638709312) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077753) (lf 107764958167108) (lf 66528306077753) (lf 66528306077753)) (node (lf 107212048072720) (lf 945863679390810168) (lf 107212048072720) (lf 107212048072720)))) (node (node (node (lf 11476770955) (lf 6862873421732043227152) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796967) (lf 900819985864507436) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 122605479125012) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969217) (lf 115454224302088) (lf 8657969217) (lf 8657969217))) (node (node (lf 46731190542357) (lf 1080943082922999824) (lf 46731190542357) (lf 46731190542357)) (node (lf 17248559293) (lf 8855274920576303972398) (lf 17248559293) (lf 17248559293)) (node (lf 7047274567) (lf 122605478920212) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 7748515293456293724172) (lf 3391789) (lf 3391789))) (node (node (lf 51131384569877) (lf 9150422813661565763608) (lf 51131384569877) (lf 51131384569877)) (node (lf 1810635) (lf 9298023806540972556346) (lf 1810635) (lf 1810635)) (node (lf 1990771) (lf 1004406082942500914) (lf 1990771) (lf 1990771)) (node (lf 3408225) (lf 1098999263142838310) (lf 3408225) (lf 3408225))) (node (node (lf 56628540203047) (lf 7084369465202851627036) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734814781461) (lf 1117002666804412488) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 1098987168514957382) (lf 16980599019) (lf 16980599019)) (node (lf 1135014318682636312) (lf 7748515319844572790844) (lf 1135014318682636312) (lf 1135014318682636312)))) (node (node (node (lf 9887652997286160605188) (lf 8264843985735028801552) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 94905178124558541550665754) (lf 927847081589604396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 14965735432) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3227907) (lf 1098986069003108360) (lf 3227907) (lf 3227907))) (node (node (lf 3691175955) (lf 6420169582758764707864) (lf 3691175955) (lf 3691175955)) (node (lf 13423386818) (lf 981880382318870574) (lf 13423386818) (lf 13423386818)) (node (lf 7315742795) (lf 1004413777510744084) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 765693304271880212) (lf 3359035) (lf 3359035))) (node (node (lf 8117414157133615939724) (lf 9298059816646293913624) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906414733) (lf 9298122885732774887482) (lf 15906414733) (lf 15906414733)) (node (lf 68727329415253) (lf 122609640030264) (lf 68727329415253) (lf 68727329415253)) (node (lf 3195245) (lf 8707746001783609655338) (lf 3195245) (lf 3195245))) (node (node (lf 128654538793098) (lf 8043645193033766928412) (lf 128654538793098) (lf 128654538793098)) (node (lf 7986667591) (lf 963883575726997582) (lf 7986667591) (lf 7986667591)) (node (lf 114852675792889672658419772) (lf 1098993770618060882) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 1116999922186387510) (lf 9003074060844199149628) (lf 1116999922186387510) (lf 1116999922186387510)))))) (node (node (node (node (node (lf 155653) (lf 1008913531800387648) (lf 9002956971651933814852) (lf 155653)) (node (lf 59926403964941) (lf 7600959364060951412764) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116164759) (lf 1135020364117213262) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245805) (lf 1062972122370768988) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85771571798154) (lf 864770297587662864) (lf 85771571798154) (lf 85771571798154)) (node (lf 7010609527555859234970) (lf 1116998268757737516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353243) (lf 111057050353672) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 134148204068872) (lf 3326211) (lf 3326211))) (node (node (lf 14429659287) (lf 702645110390882328) (lf 14429659287) (lf 14429659287)) (node (lf 98531217785703672605851654) (lf 8265105211006091182126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 1004423673115541524) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 882786895388934164) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 9150512885654113337368) (lf 778273) (lf 778273)) (node (lf 12322848423038629232654) (lf 9150666026733141884986) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13724936101522781798484) (lf 129757338239032) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3285391) (lf 882803388063350834) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 963883583041880142) (lf 4630618117) (lf 4630618117)) (node (lf 1581201) (lf 1116978477548601372) (lf 1581201) (lf 1581201)) (node (lf 8120885273) (lf 1008926169741606996) (lf 8120885273) (lf 8120885273)) (node (lf 1007727) (lf 882782497342062600) (lf 1007727) (lf 1007727))) (node (node (lf 9346855575561) (lf 7379517363785671557136) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953559227) (lf 131948912214060) (lf 12953559227) (lf 12953559227)) (node (lf 1827023) (lf 105012756004876) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 76972793577484) (lf 3522833) (lf 3522833))) (node (node (lf 87971199107220) (lf 1008889885857513496) (lf 87971199107220) (lf 87971199107220)) (node (lf 4899528773) (lf 8265006136212335362102) (lf 4899528773) (lf 4899528773)) (node (lf 16980517101) (lf 105015977410598) (lf 16980517101) (lf 16980517101)) (node (lf 3260743) (lf 8707745989688981749780) (lf 3260743) (lf 3260743))) (node (node (lf 1564823) (lf 9298140881439586730008) (lf 1564823) (lf 1564823)) (node (lf 1843345) (lf 981890277923520576) (lf 1843345) (lf 1843345)) (node (lf 16712130743) (lf 1062972120223285308) (lf 16712130743) (lf 16712130743)) (node (lf 3416479) (lf 9003001997752602951730) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205138888510980100) (lf 1008926176385433690) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1089973376620322962) (lf 819750793317302316) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1794139) (lf 9150666042126304673878) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 891806189405683720) (lf 1958111) (lf 1958111))) (node (node (lf 5570256915) (lf 7896107262643771342864) (lf 5570256915) (lf 5570256915)) (node (lf 1564859) (lf 6863008546213539004462) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 1004418175020449804) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 945832893065134092) (lf 3522847) (lf 3522847))) (node (node (lf 12550627467) (lf 7379517368183718068248) (lf 12550627467) (lf 12550627467)) (node (lf 12175256455500754599946) (lf 9298140897932261146678) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856946281) (lf 882798991828877354) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211609) (lf 882808885621522470) (lf 3211609) (lf 3211609))) (node (node (lf 10805813393) (lf 1080949679992438812) (lf 10805813393) (lf 10805813393)) (node (lf 1089988771729391762) (lf 927851480038883400) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140754200477940) (lf 1098986074036666436) (lf 140754200477940) (lf 140754200477940)) (node (lf 878301993096364056) (lf 1098987168514752568) (lf 878301993096364056) (lf 878301993096364056)))) (node (node (node (lf 7453250302387237781643) (lf 7895891089861657165840) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 104465887019158) (lf 1116992771199516716) (lf 104465887019158) (lf 104465887019158)) (node (lf 53332555817045) (lf 76972189384712) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050817) (lf 882808885621522440) (lf 17249050817) (lf 17249050817))) (node (node (lf 10182981046451145187332) (lf 9150548910053085855760) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 680003) (lf 8265006131814288850990) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 105013293023252) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 9002920912068589207564) (lf 3457327) (lf 3457327))) (node (node (lf 85837127663781805736280076) (lf 7896071238244798824472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624713357) (lf 9298059835337991585850) (lf 13624713357) (lf 13624713357)) (node (lf 8255332403) (lf 122607492726834) (lf 8255332403) (lf 8255332403)) (node (lf 3162467) (lf 909820588183715882) (lf 3162467) (lf 3162467))) (node (node (lf 1400875) (lf 9297978754052024352796) (lf 1400875) (lf 1400875)) (node (lf 7852433477) (lf 9298122893429356281928) (lf 7852433477) (lf 7852433477)) (node (lf 16846250203) (lf 111057654505546) (lf 16846250203) (lf 16846250203)) (node (lf 1008913529384468508) (lf 7748524327043827548220) (lf 1008913529384468508) (lf 1008913529384468508))))) (node (node (node (node (lf 155655) (lf 927851487487967304) (lf 9003074065242245660740) (lf 155655)) (node (lf 1351139265865949196) (lf 8265042150715703230492) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1108007568553951382) (lf 8265123242996786741326) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664527037) (lf 129749620686943) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5301739535) (lf 1080943082922672144) (lf 5301739535) (lf 5301739535)) (node (lf 9224227823600260169882) (lf 963880277192015916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304989) (lf 122610311200776) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 7231790286609372577804) (lf 3227913) (lf 3227913))) (node (node (lf 14429642887) (lf 8855139800492854706200) (lf 14429642887) (lf 14429642887)) (node (lf 127008023060679) (lf 8855446057362144362542) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250187) (lf 1062954525352886292) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 81370840236052) (lf 3506497) (lf 3506497))) (node (node (lf 778255) (lf 1008889885857841176) (lf 778255) (lf 778255)) (node (lf 16040714439) (lf 7896107289032050409536) (lf 16040714439) (lf 16040714439)) (node (lf 16980549875) (lf 882808887433527356) (lf 16980549875) (lf 16980549875)) (node (lf 3482023) (lf 1062947375842525234) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 117660831105108) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 8855401011470265925660) (lf 1466419) (lf 1466419)) (node (lf 8120868937) (lf 1080987063388209236) (lf 8120868937) (lf 8120868937)) (node (lf 2105595) (lf 1062926485121237000) (lf 2105595) (lf 2105595))) (node (node (lf 1224996691971784716) (lf 7084387473004291375120) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16980091067) (lf 1080981565829988396) (lf 16980091067) (lf 16980091067)) (node (lf 15101304993) (lf 1004400582834143244) (lf 15101304993) (lf 15101304993)) (node (lf 3293461) (lf 7231889365801174908940) (lf 3293461) (lf 3293461))) (node (node (lf 10738671764) (lf 6715398552731947221016) (lf 10738671764) (lf 10738671764)) (node (lf 4899528713) (lf 8265042165009354391606) (lf 4899528713) (lf 4899528713)) (node (lf 7584211023) (lf 122609103093798) (lf 7584211023) (lf 7584211023)) (node (lf 3195211) (lf 9003001981259928535060) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 9150666008041444212760) (lf 1318945) (lf 1318945)) (node (lf 47834460741651) (lf 1135012667535818816) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577781943) (lf 909834883244310596) (lf 16577781943) (lf 16577781943)) (node (lf 3359103) (lf 945859281344233528) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2885787659) (lf 1135030264486920288) (lf 2885787659) (lf 2885787659)) (node (lf 2007219) (lf 963865983540641836) (lf 2007219) (lf 2007219)) (node (lf 67626072694859) (lf 9298167939321234718810) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067569) (lf 97860293378056) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161191059) (lf 9150485859658302554128) (lf 14161191059) (lf 14161191059)) (node (lf 70922862567481) (lf 8264961095818015064110) (lf 70922862567481) (lf 70922862567481)) (node (lf 7315726437) (lf 76972794044428) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 1098955282677432332) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 8855256894083166552088) (lf 1286173) (lf 1286173)) (node (lf 14698537163) (lf 9150666024534118629430) (lf 14698537163) (lf 14698537163)) (node (lf 1657395039200723052) (lf 1004418177033715754) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3490139) (lf 103361072824358) (lf 3490139) (lf 3490139))) (node (node (lf 12953329817) (lf 7084333436405832597532) (lf 12953329817) (lf 12953329817)) (node (lf 5704933445) (lf 8855365006862502707272) (lf 5704933445) (lf 5704933445)) (node (lf 2056315) (lf 1004413780866187334) (lf 2056315) (lf 2056315)) (node (lf 83568521142296) (lf 120953259130936) (lf 83568521142296) (lf 83568521142296)))) (node (node (node (lf 24740957888523) (lf 9150269686876188377104) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737953558553) (lf 102260219002924) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 122605478772744) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952513) (lf 990895278289027080) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537345173) (lf 9298140877041540218896) (lf 10537345173) (lf 10537345173)) (node (lf 1728707) (lf 8265042160611307880494) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820872) (lf 846758100181942292) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195187) (lf 1062926485121990668) (lf 3195187) (lf 3195187))) (node (node (lf 88521223348365) (lf 9298023787849274884120) (lf 88521223348365) (lf 88521223348365)) (node (lf 1941701) (lf 963872580610719802) (lf 1941701) (lf 1941701)) (node (lf 16443662547) (lf 105015977410616) (lf 16443662547) (lf 16443662547)) (node (lf 3342691) (lf 1098971775351849002) (lf 3342691) (lf 3342691))) (node (node (lf 90068884478223274941366282) (lf 7896044218846057807900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995510293) (lf 9298140907827865796680) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 1098989367538212938) (lf 2072701) (lf 2072701)) (node (lf 117660831105068) (lf 945859282820808764) (lf 117660831105068) (lf 117660831105068))))) (node (node (node (node (lf 1204359) (lf 1008916274136809507) (lf 1099008059235991656) (lf 1204359)) (node (lf 11142328850567594819598) (lf 927827290783072284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839167561) (lf 9298167932724164952142) (lf 5839167561) (lf 5839167561)) (node (lf 9445872513900345131196) (lf 134155384815720) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9731956875) (lf 7379481334988652527632) (lf 9731956875) (lf 9731956875)) (node (lf 68723839311931) (lf 1135017065582231596) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 129755190755336) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 666609717644263436) (lf 3178765) (lf 3178765))) (node (node (lf 1677910037) (lf 819738698689380376) (lf 1677910037) (lf 1677910037)) (node (lf 127007486173319) (lf 9298239972726016966702) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930667) (lf 1099000914557960212) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195205) (lf 7305757411287486660628) (lf 3195205) (lf 3195205))) (node (node (lf 1319055) (lf 8043744270026546003992) (lf 1319055) (lf 1319055)) (node (lf 1843407) (lf 9150485886046581620800) (lf 1843407) (lf 1843407)) (node (lf 8121147507) (lf 945860937725395004) (lf 8121147507) (lf 8121147507)) (node (lf 3277173) (lf 8117414167024857743410) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13355835527) (lf 136347495596067) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357227327522) (lf 9150566931048665137180) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510157849) (lf 1135039055815114836) (lf 6510157849) (lf 6510157849)) (node (lf 2105535) (lf 990873288056143880) (lf 2105535) (lf 2105535))) (node (node (lf 10805715085) (lf 9297996761853464100880) (lf 10805715085) (lf 10805715085)) (node (lf 139101174472861) (lf 1117012562409111596) (lf 139101174472861) (lf 139101174472861)) (node (lf 942181) (lf 860290892316508172) (lf 942181) (lf 942181)) (node (lf 3473693) (lf 6936777489418304241676) (lf 3473693) (lf 3473693))) (node (node (lf 3959644179) (lf 7600842268271616311320) (lf 3959644179) (lf 3959644179)) (node (lf 57729259970569) (lf 927841584434233398) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449731119) (lf 14966128678) (lf 7449731119) (lf 7449731119)) (node (lf 3359055) (lf 846770192460890150) (lf 3359055) (lf 3359055))) (node (node (lf 6509830173) (lf 837755296490553372) (lf 6509830173) (lf 6509830173)) (node (lf 102158438020456222141603906) (lf 9150566950839874437184) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926621122665) (lf 1004418178778546244) (lf 70926621122665) (lf 70926621122665)) (node (lf 3539327) (lf 1098981670956531768) (lf 3539327) (lf 3539327)))) (node (node (node (lf 5033517067) (lf 684626311150501904) (lf 5033517067) (lf 5033517067)) (node (lf 16443220117) (lf 1135002771930857516) (lf 16443220117) (lf 16443220117)) (node (lf 138003542139091) (lf 9298240000213807661152) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658034785) (lf 107756703383560) (lf 8658034785) (lf 8658034785))) (node (node (lf 7748434236364146507923) (lf 963849490866536464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11806492703664705601568) (lf 7600896323561772761134) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 1098955282677751820) (lf 7315693637) (lf 7315693637)) (node (lf 3244331) (lf 8707709956493916209164) (lf 3244331) (lf 3244331))) (node (node (lf 51129505521677) (lf 837753099212242968) (lf 51129505521677) (lf 51129505521677)) (node (lf 129207314800843) (lf 864793388674187322) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952557) (lf 122606955855914) (lf 17248952557) (lf 17248952557)) (node (lf 3277149) (lf 107759119400998) (lf 3277149) (lf 3277149))) (node (node (lf 319523) (lf 8855220867485170778140) (lf 319523) (lf 319523)) (node (lf 64327672045651) (lf 981894675970031688) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332411) (lf 122608834904134) (lf 8255332411) (lf 8255332411)) (node (lf 1008913529116033048) (lf 134148204068920) (lf 1008913529116033048) (lf 1008913529116033048)))) (node (node (node (lf 9887652990688889487364) (lf 7084252365015470014480) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1405189058262908952) (lf 1116994970222805036) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 68725987057693) (lf 105015306240008) (lf 68725987057693) (lf 68725987057693)) (node (lf 3187075) (lf 891820483057057800) (lf 3187075) (lf 3187075))) (node (node (lf 1677910023) (lf 9150666003643397701648) (lf 1677910023) (lf 1677910023)) (node (lf 11953940559313576148996) (lf 8265069182209072152622) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860044872) (lf 1004410478975811604) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3424567) (lf 846758097832951828) (lf 3424567) (lf 3424567))) (node (node (lf 6936696433977169445004) (lf 8265042148516679974936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1941645) (lf 1116994970223018042) (lf 1941645) (lf 1941645)) (node (lf 16309182643) (lf 122608700391480) (lf 16309182643) (lf 16309182643)) (node (lf 3309929) (lf 9002857878166480322602) (lf 3309929) (lf 3309929))) (node (node (lf 129204361715851) (lf 7379562406379015110684) (lf 129204361715851) (lf 129204361715851)) (node (lf 5839151175) (lf 9150666034429723279432) (lf 5839151175) (lf 5839151175)) (node (lf 68727329235005) (lf 122609640210514) (lf 68727329235005) (lf 68727329235005)) (node (lf 837769590745808950) (lf 9003002003250161090620) (lf 837769590745808950) (lf 837769590745808950))))) (node (node (node (node (lf 872488965) (lf 1117002666804314179) (lf 872488965) (lf 872488965)) (node (lf 1581231) (lf 963856087936303132) (lf 1581231) (lf 1581231)) (node (lf 8120967255) (lf 1008923970718318676) (lf 8120967255) (lf 8120967255)) (node (lf 9445872510601273245884) (lf 666609712007053320) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11745222791) (lf 8855220860888101011472) (lf 11745222791) (lf 11745222791)) (node (lf 35738221912093) (lf 1117005965339246636) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 134148203995144) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 76969572352012) (lf 3375377) (lf 3375377))) (node (node (lf 1677893641) (lf 927825091356885016) (lf 1677893641) (lf 1677893641)) (node (lf 8486430125394151096454) (lf 9150422830154240180278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 122607492284454) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342661) (lf 7453367392674450538516) (lf 3342661) (lf 3342661))) (node (node (lf 1269903) (lf 9298122867041077215256) (lf 1269903) (lf 1269903)) (node (lf 1843401) (lf 8265069192104676802624) (lf 1843401) (lf 1843401)) (node (lf 7986667575) (lf 1004423675799896124) (lf 7986667575) (lf 7986667575)) (node (lf 3187075) (lf 8707746006181656166450) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133315338245) (lf 1008923977362178134) (lf 40133315338245) (lf 40133315338245)) (node (lf 12282388627) (lf 9298167905236374257692) (lf 12282388627) (lf 12282388627)) (node (lf 12691792315561036808216) (lf 9298140915524447191126) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 2056383) (lf 103358119854088) (lf 2056383) (lf 2056383))) (node (node (lf 1812111379) (lf 8265006115321614434320) (lf 1812111379) (lf 1812111379)) (node (lf 516155) (lf 1135030259721961516) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 1004410478438940684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 846753699786588172) (lf 3408159) (lf 3408159))) (node (node (lf 12550643867) (lf 8855220865286147522584) (lf 12550643867) (lf 12550643867)) (node (lf 1663051) (lf 1080963973643927606) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 134155384815654) (lf 16040911023) (lf 16040911023)) (node (lf 3162451) (lf 103358120001574) (lf 3162451) (lf 3162451))) (node (node (lf 4362346513) (lf 85767544471580) (lf 4362346513) (lf 4362346513)) (node (lf 133605361377491) (lf 9298167925027583557696) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131065) (lf 107759119622212) (lf 8121131065) (lf 8121131065)) (node (lf 963877532305375248) (lf 990899676335603768) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 13624254603) (lf 7084234350616960499728) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508519) (lf 927841584031383596) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029675162) (lf 14965792806) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657838145) (lf 120952453529608) (lf 8657838145) (lf 8657838145))) (node (node (lf 83418980732527781374738436) (lf 1116971880478834704) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1153027620231151776) (lf 9150422825756193669166) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 860280997248581652) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 882782499758440460) (lf 3457325) (lf 3457325))) (node (node (lf 51131384569869) (lf 9297996766251510611992) (lf 51131384569869) (lf 51131384569869)) (node (lf 1941707) (lf 900822185693216826) (lf 1941707) (lf 1941707)) (node (lf 7852679251) (lf 882810542271004722) (lf 7852679251) (lf 7852679251)) (node (lf 3473761) (lf 801734195918815274) (lf 3473761) (lf 3473761))) (node (node (lf 56628540137479) (lf 7379517370382741323804) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327135158293) (lf 1135017065582329928) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 945866978798223434) (lf 16980599003) (lf 16980599003)) (node (lf 878307490923020316) (lf 8117450201319434911804) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 86321394720907) (lf 9150287701274697891856) (lf 86321394720907) (lf 86321394720907)) (node (lf 94905178124558541550600218) (lf 105558753935404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441811996) (lf 105015977410568) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3260675) (lf 108858631045128) (lf 3260675) (lf 3260675))) (node (node (lf 5838921751) (lf 6715317487938654404632) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 1008901980485746734) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 945860935041040404) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 7231889370199221420052) (lf 3391803) (lf 3391803))) (node (node (lf 8117414155484147122316) (lf 927825091759816728) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906611341) (lf 9298140900131284402234) (lf 15906611341) (lf 15906611341)) (node (lf 68727597867093) (lf 122610311200824) (lf 68727597867093) (lf 68727597867093)) (node (lf 3244397) (lf 891806191687614506) (lf 3244397) (lf 3244397))) (node (node (lf 128655344099466) (lf 8265006121918684200988) (lf 128655344099466) (lf 128655344099466)) (node (lf 5839052823) (lf 981897974504915022) (lf 5839052823) (lf 5839052823)) (node (lf 114852675792889672658288700) (lf 1099000918718709842) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 900827140743299136) (lf 891820485338775620) (lf 900827140743299136) (lf 900827140743299136)))))) (node (node (node (node (node (lf 286725) (lf 1080971125838446656) (lf 9003002007648207601732) (lf 286725)) (node (lf 59927477723149) (lf 900805693018800156) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116066455) (lf 8043744299713359953998) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719085) (lf 1098999263142862940) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1140973579) (lf 79170474704912) (lf 1140973579) (lf 1140973579)) (node (lf 9224227824150620029098) (lf 1135012667535654956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 122609103093768) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 666609713215078412) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 7895909108658213191704) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821732469624815622) (lf 8855401021365870575662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 105013293416468) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 891794094777892884) (lf 3375425) (lf 3375425))) (node (node (lf 221199) (lf 9298086838244058185752) (lf 221199) (lf 221199)) (node (lf 12322920488879339945998) (lf 9298276008120105762874) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936103172250566740) (lf 134153237332024) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3375473) (lf 909824986230226994) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630683653) (lf 1008919579315667022) (lf 4630683653) (lf 4630683653)) (node (lf 1974465) (lf 1134992876326518812) (lf 1974465) (lf 1974465)) (node (lf 6510256201) (lf 1080983764853276756) (lf 6510256201) (lf 6510256201)) (node (lf 1007711) (lf 891789696731021320) (lf 1007711) (lf 1007711))) (node (node (lf 18143082815497) (lf 819734302656217104) (lf 18143082815497) (lf 18143082815497)) (node (lf 106115557187741) (lf 136347495596076) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 122604942049292) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 1062926485121449996) (lf 3178773) (lf 3178773))) (node (node (lf 87971199107220) (lf 1080947480969183256) (lf 87971199107220) (lf 87971199107220)) (node (lf 57729259987013) (lf 8855301946572114755638) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554573168874) (lf 122608163455014) (lf 138554573168874) (lf 138554573168874)) (node (lf 3293511) (lf 9002893894868871446548) (lf 3293511) (lf 3293511))) (node (node (lf 1826967) (lf 8855446045267516456984) (lf 1826967) (lf 1826967)) (node (lf 1080987069697294480) (lf 1008911876090396736) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16577880279) (lf 1099000917242314812) (lf 16577880279) (lf 16577880279)) (node (lf 3473789) (lf 1098976173398753330) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9740205143286557491204) (lf 1117012567442522202) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1548467) (lf 837765192095219756) (lf 1548467) (lf 1548467)) (node (lf 51133398278219) (lf 9298239994716249522262) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445859000902036996286) (lf 990885382684229640) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5570453523) (lf 8043681215233716191248) (lf 5570453523) (lf 5570453523)) (node (lf 1564855) (lf 7084369475098456277038) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 990868890211549196) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 990868890009927692) (lf 3162407) (lf 3162407))) (node (node (lf 14698111115) (lf 7600878297068635340824) (lf 14698111115) (lf 14698111115)) (node (lf 12175328513094792527882) (lf 8855446061760190873654) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186217) (lf 1004410480452206634) (lf 70926084186217) (lf 70926084186217)) (node (lf 3277145) (lf 891816085010481190) (lf 3277145) (lf 3277145))) (node (node (lf 12953329821) (lf 1116978477548273692) (lf 12953329821) (lf 12953329821)) (node (lf 1089990970752647314) (lf 7896134315027861192776) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712122612) (lf 1098986069003329604) (lf 16712122612) (lf 16712122612)) (node (lf 878307490654584856) (lf 1062960569982206008) (lf 878307490654584856) (lf 878307490654584856)))) (node (node (node (lf 1155085) (lf 8043465042451602014224) (lf 1155085) (lf 1155085)) (node (lf 135252682399922) (lf 1135007169977434156) (lf 135252682399922) (lf 135252682399922)) (node (lf 68725987057755) (lf 122604941836296) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018097) (lf 891816085010481160) (lf 17249018097) (lf 17249018097))) (node (node (lf 86321931657363) (lf 9298122862643030704144) (lf 86321931657363) (lf 86321931657363)) (node (lf 1614019) (lf 9298023799943902789678) (lf 1614019) (lf 1614019)) (node (lf 135255904018630) (lf 81370236256276) (lf 135255904018630) (lf 135255904018630)) (node (lf 3506479) (lf 9002956940865608237068) (lf 3506479) (lf 3506479))) (node (node (lf 85837127663780156267462668) (lf 8265006119719660945432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15906611403) (lf 927843783457488954) (lf 15906611403) (lf 15906611403)) (node (lf 7718199347) (lf 1062954527366152242) (lf 7718199347) (lf 7718199347)) (node (lf 3195235) (lf 990885382684344362) (lf 3195235) (lf 3195235))) (node (node (lf 32438747504683) (lf 7084387479601361141788) (lf 32438747504683) (lf 32438747504683)) (node (lf 5704818709) (lf 8265123239698251857992) (lf 5704818709) (lf 5704818709)) (node (lf 16846250171) (lf 122609103339594) (lf 16846250171) (lf 16846250171)) (node (lf 1116999920441557020) (lf 891816087292264508) (lf 1116999920441557020) (lf 1116999920441557020))))) (node (node (node (node (lf 155659) (lf 109964249694280) (lf 8117513257211776352326) (lf 155659)) (node (lf 1433647) (lf 8855337961075482624028) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 8855419053356566134862) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664395965) (lf 129757338239080) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5301723147) (lf 1116971880478507024) (lf 5301723147) (lf 5301723147)) (node (lf 1548349) (lf 1008916274136809516) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 12818645000) (lf 139103322218653) (lf 139103322218653)) (node (lf 3260681) (lf 7305577262904345001996) (lf 3260681) (lf 3260681))) (node (node (lf 14429905047) (lf 9150287705672744402968) (lf 14429905047) (lf 14429905047)) (node (lf 118210990497927) (lf 9150593962542034059310) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250155) (lf 1062930883168428052) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 1062930883168108564) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614215221262) (lf 1080947480969510936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893165199) (lf 8043681241621995257920) (lf 13893165199) (lf 13893165199)) (node (lf 16980582645) (lf 1004410481660166204) (lf 16980582645) (lf 16980582645)) (node (lf 3506545) (lf 1098976173398360114) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2617368583) (lf 119859854393428) (lf 2617368583) (lf 2617368583)) (node (lf 63225878470707) (lf 9150548916650155622428) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704851481) (lf 1117015860944044116) (lf 5704851481) (lf 5704851481)) (node (lf 2105591) (lf 765693303332175880) (lf 2105591) (lf 2105591))) (node (node (lf 1224996691971784712) (lf 7379535378184181071888) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 139100906021021) (lf 1117010363385823276) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564941984) (lf 76970042261516) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326229) (lf 765688909446594572) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 6862972505321892069400) (lf 1269787) (lf 1269787)) (node (lf 57729259986953) (lf 8855337975369133785142) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584210991) (lf 122609640030246) (lf 7584210991) (lf 7584210991)) (node (lf 3244363) (lf 1098959680724336660) (lf 3244363) (lf 3244363))) (node (node (lf 2214830105) (lf 9298239960631389061144) (lf 2214830105) (lf 2214830105)) (node (lf 63228026200147) (lf 8265105220901695832128) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577650871) (lf 1004413780731969604) (lf 16577650871) (lf 16577650871)) (node (lf 3383707) (lf 990895278289027128) (lf 3383707) (lf 3383707)))) (node (node (node (lf 5033271307) (lf 1117024662070427760) (lf 5033271307) (lf 5033271307)) (node (lf 16443138197) (lf 1008901980485435436) (lf 16443138197) (lf 16443138197)) (node (lf 50033349713947) (lf 9150666044325327929434) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658067553) (lf 846774590507466760) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161207443) (lf 9298059812248247402512) (lf 14161207443) (lf 14161207443)) (node (lf 11806208975238779568160) (lf 9297978763947629002798) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 122604942589964) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 7231970430594467725324) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 9297978751853001097240) (lf 15944730714125) (lf 15944730714125)) (node (lf 15772278987) (lf 9298276005921082507318) (lf 15772278987) (lf 15772278987)) (node (lf 1657395039200723048) (lf 990885382885965866) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539291) (lf 1062952873400696870) (lf 3539291) (lf 3539291))) (node (node (lf 15100813465) (lf 7379481341585722294300) (lf 15100813465) (lf 15100813465)) (node (lf 7852433491) (lf 9150512912042392404040) (lf 7852433491) (lf 7852433491)) (node (lf 8389615707) (lf 990900776048754758) (lf 8389615707) (lf 8389615707)) (node (lf 107212584943640) (lf 1062970465587003448) (lf 107212584943640) (lf 107212584943640)))) (node (node (node (lf 15944059559941) (lf 9297843639466133225488) (lf 15944059559941) (lf 15944059559941)) (node (lf 66524816023607) (lf 963872580610506796) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 12818104328) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248821441) (lf 103361072824328) (lf 17248821441) (lf 17248821441))) (node (node (lf 85772108734610) (lf 8855446040869469945872) (lf 85772108734610) (lf 85772108734610)) (node (lf 1613893) (lf 9150485876150976970798) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 1004406080929234964) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277107) (lf 1098955282677825548) (lf 3277107) (lf 3277107))) (node (node (lf 103914386137229) (lf 7600959361861928157208) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613965) (lf 981886979388637242) (lf 1613965) (lf 1613965)) (node (lf 16443662515) (lf 122608163455032) (lf 16443662515) (lf 16443662515)) (node (lf 3178857) (lf 7231970447087142141994) (lf 3178857) (lf 3178857))) (node (node (lf 90068884532266470469812234) (lf 8264979100320919928860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045589) (lf 8855446071655795523656) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727732084845) (lf 1099000918181838922) (lf 68727732084845) (lf 68727732084845)) (node (lf 136347495268387) (lf 9002956967253887303740) (lf 136347495268387) (lf 136347495268387))))) (node (node (node (node (lf 1204363) (lf 1008916274136809539) (lf 1204363) (lf 1204363)) (node (lf 11745452175) (lf 8265069172313467502620) (lf 11745452175) (lf 11745452175)) (node (lf 8120885333) (lf 9150666037728258162766) (lf 8120885333) (lf 8120885333)) (node (lf 9445872513900345000124) (lf 1099008064269221996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 9731956871) (lf 783705505637187600) (lf 9731956871) (lf 9731956871)) (node (lf 33539064438813) (lf 113255335444524) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 129749620613128) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 8707529812508821061644) (lf 3244301) (lf 3244301))) (node (node (lf 1677910025) (lf 837753097467297816) (lf 1677910025) (lf 1677910025)) (node (lf 127008023044231) (lf 9298276001523035996206) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129722712109) (lf 105014769303590) (lf 62129722712109) (lf 62129722712109)) (node (lf 3227973) (lf 7748479269057321205780) (lf 3227973) (lf 3227973))) (node (node (lf 1564833) (lf 8265105198911463276568) (lf 1564833) (lf 1564833)) (node (lf 1974479) (lf 9298059838636526469184) (lf 1974479) (lf 1974479)) (node (lf 8121147479) (lf 945859282216828988) (lf 8121147479) (lf 8121147479)) (node (lf 3309941) (lf 846774593460338738) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13355901063) (lf 136352529055828) (lf 13355901063) (lf 13355901063)) (node (lf 11289920813158002606098) (lf 9298140883638609985564) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120967193) (lf 1135043453861691476) (lf 8120967193) (lf 8120967193)) (node (lf 2056439) (lf 1062930883167813640) (lf 2056439) (lf 2056439))) (node (node (lf 1187981) (lf 7379562399781945344016) (lf 1187981) (lf 1187981)) (node (lf 16980091037) (lf 1135026961187029036) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 846753702135431180) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 7231925394598193938444) (lf 3490077) (lf 3490077))) (node (node (lf 6107389979) (lf 783709903683698712) (lf 6107389979) (lf 6107389979)) (node (lf 7047028745) (lf 8265069186607118663734) (lf 7047028745) (lf 7047028745)) (node (lf 16040943823) (lf 129755190755366) (lf 16040943823) (lf 16040943823)) (node (lf 3457359) (lf 97860293378086) (lf 3457359) (lf 3457359))) (node (node (lf 2214797329) (lf 864776894657429532) (lf 2214797329) (lf 2214797329)) (node (lf 102158438002440724053245970) (lf 9298140903429819285568) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926621122617) (lf 990899676537126980) (lf 70926621122617) (lf 70926621122617)) (node (lf 878307490117713936) (lf 891820483057057848) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 9597722763) (lf 6420151563962208682000) (lf 9597722763) (lf 9597722763)) (node (lf 2007189) (lf 837769590141796396) (lf 2007189) (lf 2007189)) (node (lf 121510733439131) (lf 9298276029010826690656) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034753) (lf 108856349229064) (lf 8658034753) (lf 8658034753))) (node (node (lf 1220629) (lf 981863889644453904) (lf 1220629) (lf 1220629)) (node (lf 11806492703664705568800) (lf 837765193840148526) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 1099000914021089292) (lf 7852564549) (lf 7852564549)) (node (lf 3260715) (lf 9002857861673805905932) (lf 3260715) (lf 3260715))) (node (node (lf 33537050976269) (lf 8264979098121896673304) (lf 33537050976269) (lf 33537050976269)) (node (lf 8634058124478159274122) (lf 8265006138411358617658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974509) (lf 1099000916034355242) (lf 1974509) (lf 1974509)) (node (lf 3318163) (lf 1062957271447273510) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 9150368772665060474908) (lf 352291) (lf 352291)) (node (lf 51132995624981) (lf 1008916274136907848) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 1062958370959122502) (lf 8255135803) (lf 8255135803)) (node (lf 1080971123154092056) (lf 1099008059235991608) (lf 1080971123154092056) (lf 1080971123154092056)))) (node (node (node (lf 9887652997286160605194) (lf 7379400270195359711248) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1531963) (lf 1135009369000722476) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 12818251784) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195139) (lf 107759119400968) (lf 3195139) (lf 3195139))) (node (node (lf 3691192343) (lf 9298275985030361579536) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115941660810297348) (lf 9150512897748741242926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196226605860028488) (lf 891794096455729172) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522871) (lf 882786895388786708) (lf 3522871) (lf 3522871))) (node (node (lf 8117288054694580748428) (lf 8855337958876459368472) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906611397) (lf 1135009369000935482) (lf 15906611397) (lf 15906611397)) (node (lf 9224480056519836713138) (lf 122609103093816) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342697) (lf 7305793452179133595690) (lf 3342697) (lf 3342697))) (node (node (lf 102266259726474) (lf 7600923335263932383260) (lf 102266259726474) (lf 102266259726474)) (node (lf 7986667603) (lf 9298239987019668127816) (lf 7986667603) (lf 7986667603)) (node (lf 68726792364093) (lf 1062964973599031378) (lf 68726792364093) (lf 68726792364093)) (node (lf 900827140072210486) (lf 1062952873401057340) (lf 900827140072210486) (lf 900827140072210486))))) (node (node (node (node (lf 1409359877) (lf 1117002671837872200) (lf 1409359877) (lf 1409359877)) (node (lf 1433745) (lf 981870486714220572) (lf 1433745) (lf 1433745)) (node (lf 6510272537) (lf 1080981565829988436) (lf 6510272537) (lf 6510272537)) (node (lf 1056891) (lf 765688905285599240) (lf 1056891) (lf 1056891))) (node (node (lf 13892706439) (lf 9150368766067990708240) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311917) (lf 117653516222508) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843423) (lf 860268902083624972) (lf 1843423) (lf 1843423)) (node (lf 3408145) (lf 846753699786440716) (lf 3408145) (lf 3408145))) (node (node (lf 3825410069) (lf 83568521216024) (lf 3825410069) (lf 3825410069)) (node (lf 8486466154191170060422) (lf 7379562420672666271798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429734148749317144620) (lf 12818251814) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162439) (lf 7748515297854340235284) (lf 3162439) (lf 3162439))) (node (node (lf 1564827) (lf 8265123213309972791320) (lf 1564827) (lf 1564827)) (node (lf 1974473) (lf 9150512907644345892928) (lf 1974473) (lf 1974473)) (node (lf 16712130803) (lf 105015977771068) (lf 16712130803) (lf 16712130803)) (node (lf 3219847) (lf 9002893911361545863218) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852274697) (lf 1080981571400237142) (lf 40133852274697) (lf 40133852274697)) (node (lf 16308953267) (lf 9150666010240467468316) (lf 16308953267) (lf 16308953267)) (node (lf 12691900401952093700120) (lf 8855446079352376918102) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 2023663) (lf 93462246801416) (lf 2023663) (lf 2023663))) (node (node (lf 3422724115) (lf 9150449830861283524624) (lf 3422724115) (lf 3422724115)) (node (lf 516151) (lf 1117024657037197356) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 891789698409218060) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 882782497342423052) (lf 3440927) (lf 3440927))) (node (node (lf 14698127515) (lf 9150368770466037219352) (lf 14698127515) (lf 14698127515)) (node (lf 58829979639883) (lf 1116992771199762486) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 93462716678186) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 107756703383590) (lf 3227987) (lf 3227987))) (node (node (lf 6509830161) (lf 963856087935975452) (lf 6509830161) (lf 6509830161)) (node (lf 120410953375891) (lf 9150666030031676768320) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121032761) (lf 122608700686404) (lf 8121032761) (lf 8121032761)) (node (lf 702645107102547992) (lf 107759119401016) (lf 702645107102547992) (lf 702645107102547992)))) (node (node (node (lf 11476787339) (lf 7379382255796850196496) (lf 11476787339) (lf 11476787339)) (node (lf 65424633258023) (lf 100061195714604) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 122610311200831) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050873) (lf 6979780616) (lf 17249050873) (lf 17249050873))) (node (node (lf 10182981046451145187346) (lf 1134986279256752144) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 565315) (lf 9297996778346138517550) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 1004396185324437524) (lf 7986798631) (lf 7986798631)) (node (lf 3359023) (lf 8707745985290935238668) (lf 3359023) (lf 3359023))) (node (node (lf 85835946946058649289785356) (lf 7379562404179991855128) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663117) (lf 7896107285733515526202) (lf 1663117) (lf 1663117)) (node (lf 7852679219) (lf 882803389875388466) (lf 7852679219) (lf 7852679219)) (node (lf 3490145) (lf 9002812842170206535722) (lf 3490145) (lf 3490145))) (node (node (lf 10846928735012479320070) (lf 819740899725983772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6241820741) (lf 8265105225299742343240) (lf 6241820741) (lf 6241820741)) (node (lf 16980598971) (lf 1004418179181199434) (lf 16980598971) (lf 16980598971)) (node (lf 900827138327379996) (lf 882808888037507132) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 9731940491) (lf 9297861653864642740240) (lf 9731940491) (lf 9731940491)) (node (lf 103916399648939) (lf 963875879145439276) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305051) (lf 107764957872136) (lf 15101305051) (lf 15101305051)) (node (lf 3285391) (lf 1062958370958917640) (lf 3285391) (lf 3285391))) (node (node (lf 10268893331) (lf 7084252369413516525592) (lf 10268893331) (lf 10268893331)) (node (lf 47834058006599) (lf 1080959575597416494) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255266891) (lf 945837291984273428) (lf 8255266891) (lf 8255266891)) (node (lf 3473723) (lf 801722101290909716) (lf 3473723) (lf 3473723))) (node (node (lf 8117414157133615890572) (lf 7896134288639582126104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1062970471896088716) (lf 8855446063959214129210) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 112434676557187077582389332) (lf 12818645048) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3260781) (lf 1062942977796407338) (lf 3260781) (lf 3260781))) (node (node (lf 1053944579064422538) (lf 8855301932278463594524) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 65426781003847) (lf 1008919572671791182) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672121417788) (lf 120953259155548) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (node (lf 927848738507571264) (lf 8707755023276515573828) (lf 927848738507571264) (lf 927848738507571264)))))))
set_option maxRecDepth 524288 in
private def p27959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c47808160a14f07cc14350a5886210a420b8996a1470b1c0818264a1434284851815b02ba3872851ce3502ae38a2850ce331c460564736509f9e4e0f44802509d9e5a401c1ed9010a13718bc31b8612a1330b7c01380e10daa0bda1e2c5750789425e8418a0113e20a444e35095894616ac186840e878b034c1e2509392d6256c1488928a1230bac28884caa107420c542829314e9423e24f81cf0cc612ba144c2c5051142360e784aea1173a8c0e1819b02f14066812901907563102844c0cd078d421e122801b03e2051414550858942128c1e0423783b208da841c297053a2d62840c2ed019a0f1283fc5df051141f633282dca0f70bb41e24e8789b600b427980470dbf1dd4348c7570d211a1e16181cd05660b722b1ce870dbd137e045821484bf137c2b1825f097a078c343876c85170b141455079827a05ea83bc51100c607f283ac4d109e541ce29e853909950bce16f82f2a0e3075c02681ee8da70814369506f91e201c451d506d88722f7a835c425083e108c5f85069921e21b40388928a0cf048408e8e88a0cb0cd426882f6a0c738fc08e8efaa0c318dc31685c8a0bf19342fe505d820a103282dc02520a541660c890578336049282ac2c50ad615bc143505389aa0be2369c4d509fa0b7c0eb804d004a07bc36982f88e371d5c38d50518322066c09546ad8eae1ab236ac71d0d5f1c1435746cb858619bc0e882dc8d43199430c459b837e196424b852f0582022c13b87590eba1ebc3c686bb0dbe1eb4350878b209e085405680af0a9a153c0f284dd0056013400e84fd099a07bc36c86d50eae1e6434087690d96004425e81e301f6166c0c7862b025e1734145504f8a5e0b040458212a09b1e8c3d2878885ab193c15d81c1053e0b52825c52f0a361532169c65105a5411e24b8659095140fe26985f30a410c8617484a509460c82375c11d07d20382096c79d0dd504a60948193025940e606983c884c30afc13050018b961c527cec02105e93e6e209841f13253d663d786de9eaf125c25481611eab1d6c359c7a50d653d4e0e68f39820a04aa792c659092e14b41c4854f1e473a1c39a4f1d8bb617642654f01830e02b2772c49703823b942548ef78e1a1d7e3b0875e9dcb070416b4ec18012006a0bfc103039a04aa0bec17d032205fa753c4bd1d4e148275bc3f1017e038a345c4e100660c1a2e5c79f0d15171e2e5862f0b8d3aa62f885209d4f1de43ce87649d4b05340714ea38386049a750c2f50a423a6e38b877d8f321df2747c5f30b091b4e74786d29d2f16bc08782688e571cac747c79d0e253a3626b802707e20be2376c3dd0182038a368c5af021e1032364c5fd015e1e8c3d2869e8d571e1435546c780f21a56395879d0d2919e602d808485f713ec290403d9e06094c788403b84a6091c7804009819603240d54007811a00ec01e808b00120bec1b78021003e001c33c83751e4919e6010825704960dd433c46838dd61e743c94679a01a3f047ce8f570b7640e230ec4f30c373a8436340078042007c79180070da10bee74686ed06da007400f8e9704ae3a9c3418ef08013022c01e808d00120bea182c4a50a7e0e420efc61b0c5a1872004c1df06de008400f800900060c141af8f1d09f60d1c39686790d923a3c77b46758206048a182c0210496094412b8009000619d47ac835f1d1e0c148004675899a002400186751e8a3cfc79c85f30b760d7c2af8eb71ea519d626680090006137474786c70d9219d433c876f0e5a13cc2dd835f1d823ee20efc1df06de008400f8f2300421b4612b900a83bf0dbc0ef46878d0e1b420efc021003e3c8c003c24b1f7e001c00280011f36077c7aa42fb811600f404682fb1d493a46315854f0f5a3a1e3d7878685f7007400f800900061bb417d8ea304ae0d647488e9b1d0d3a8e004800306b23aa47728e9b9d1e0c1627d83470d921e7c39642fb899a0b9c00e8e9b060a0bea74dc24b04a21a0c266800900063a7474f8e9b06b216ec2f9855f1d463ade2c084fb207d1c9e3ce872a8d07137474786c70d9e19d4341876f0e4e411c75b4ea580763a36010801d1d1a1bb238fc6750e3d3a3e003800109ba0782182c01d003e002400083391d1e3a1c27083050b721d02750c79d0edd3a367468ea08ddb1bb475250498f3a1b4a3a0c72709e61a0c3ba46f9820a06aa13ac6f904e919fe33f8740a08f002400084db06091dc633c8770a08b13cc25c857e9d4b007475246ef8cfe1bba390c6790e413b0627d83469d6f0b9c26784f30b763b0419c82fa9d1b008400e801f1d1a3afc75b8257207216ec7704eb98e5e1e6439f4e9585ce0bea376c01d003e001c00280011d723a5412b8ec91dde077e12d855f03be08dc364879f0dd9410e395879d0ef13ade746824b1d6d41063cf86c89d733ae41258e94a07f1e5c1a387338d061cca81ec36f1f7d40e6003800104b609d481c81dea0771e7436350398d8e1e7437c50378f321b5281ac4dd09e540ce3ae90318f1a1a82817c109021a006a816c10b020e006a815c10101fe006a0c5c18b030e174413e85ff0df61ebc3d0502985760b52813c0710151409621584290826266a811c8dd11b2107446a5021863e0e4c190501f8326066c0bd501d832a06740bd501b8c6a18b409e8288a033406421484171871406662584131875405e1e683df1e51) (ReplayFast.packedGroup 6 0x45ee1168268a2f31dc43b34135826a09ea8bbc07522eb1a6c38e517389e645c63b88714a2df0a748b4516d89ca0c7a874c5dd21d1440e0fd81f70a22440a8b5c1e5051545a6814816522cf1adc3865165811a02b289ac1312269158e2b1854ca2c704e409d801aa26b0a6c89a516187120cac2a7515f827e05ea8aec56d2101456e81886c0a2b31cd48abc7870a99455633784aea29314bc04587590eba3d64818878b209e452405651538c5e18dc30c47838d361e0a8a8c6630bbe18622d3c5a70c8d453e29a8386a29b14d4109514b838e41e28a4c2050a99451e2af8764a28b009403c51438bce0a2a8a0c08b0a5e4082878c2a121e1431686280aca27f022c056513d88ea44ee32784a8a2730a848875137826244d62e8827ca26714240fc46f989461be2898c651225f40a42ff912d8f2a1c22895c0e7003544a60f3827ca24f1ce43b55125807e02ba891c5dd224304fc874511f83823bda88ec33d070d446e0389118a20f196c88351198116079c056904f1eb21a7288bd02d04d544560498388a227146c810511188ea3d52887c1b308ea3bda886c5e908c13d560da8071210a3d543ae8187206202b286cc52d21b1442e0468389065e153a884d02921ba02b2883d0e3220b434c2a651038292117a880c6b30d7943fe2ff90fd8d721eaa87dc1370bae09f287cc165215342a405650f7820609aa87ac1e50425419683284a89e033c040b250f3a1ba40a2878c651205143be09f845ea1db04cc23784538b9e114a875c7050f5143a61a6845e9eab06d47aa50df8c9a437c84250d18ba21eb429781e70f0e3d6437d90d10425062e2e885ff03161e847ac8212a1cf0d34872c1490bd2117a2a8c0db02c5152e2a886210a95438e0d990e0a1bf1d6c3ae87950f16437a870c65b2051437e2ff86250a994376351870c841b40a410690db8dba1c2a7aad0851eaa059277bc65d20523bdc25450d9811a0e1a86bc78b0a9d435629682ff0711434e3878790a1a3061c13e50cf8266173c866c3ab08a1432e25490c98ebe1e3a863d019015d431639a869ca15b40642a750a9a0621ad2853c5cf08a1413682685fea13f068c09550658bfe1e543ad5053a10a40cc057504b8e361b0a822c6810d85409e0c7876aa04302b42a690198d4a1e427cec309081d3d5e04680ae9dcb1c0c3b14eb78bfa134c2ff459b858a166a754c1b121513a8616f8ea09d0f133c82247b5a14a406212fc1d504bd1ece1978e868f6306d47ab47afa16e427a375c01f0dd51eb6326904a8f4b134c75447a385763b923cfc1b1204d1e7624c90ac8f330b24853478d8042419226fc2c109bd0b4e15d82d28ec30b7c829475785be3e723a6c0271d6d00ee128803a8467076411942d785760b5a109c2c1042507be0eb81ee83db075c0f6434b85c60d2a254c49709510c061708300860f0b841834263857e098a0f1c1d503c507860ea81e0842b0b0410a434785c60d1a108c2c1042108e60ec8238846b076411a42d185760b42167c2bb059d1c46174902085eb0b7c17a42f185be0bc217cc2df05f10ede17283b686070b8418143b585ca0ed21ddc2e50775114e24c8452870f12741c346bf8e221afa387c7110e1d1c0e38887028def1c4437b46e98e221ba2352c7110d49063e3b0818e8d6f1d8435b47398ec21ce2382c7610e991a8e3b086a280231c14008469b8e0a1a6a349c7050d251bce38286f28d031d5c340478b8f1a1e2a39bc78d0e6d1b963c686e48dbb1e3436e47958f4a1e8a3a4c7a50e911bf63d286fc8db71e9436d47698f5e1da2342c7af0d091cd63d787348df71ebc37d47858f0a1e523aac7850ea91d1e3c287468ea71e643a9472f8f321cba34bc7990d2d1d163cf87448ecb1e743b246738f3a19ca39ec79d0e7918ae3da862a8edb1ec4315476b8f6618aa3b4c7ad0c5512f63b484bc8ecf1d9c25e47658eca12f2362c76d09791b0e3b584bc831f1b0c0c746c18d82063a35fc6c5031d1aee35f818e8d0b1aec0c740118d0a0042340c681002119f633e80108cf719ec00846778cee0042339c673002109ee15e827a84fb0af413e4451893211421c2c49d07090e2624e8388868b0b8c1a2434985c60d221a1c2e306850ee617283b8a02f0f9c80b50ab858a42aa83ec2c320f9423624f908ca0bb128c82e507f858a41fa844c2ed211142160df9046a07315d481c4e8d85be3a32345c2e10d15086e164821a872312941c84459894211621abc2eb06ad099e163826684d70b1c13543c185da0f02146c2c505190a1e1628286850b0b1414243c985da0f221e1c2ed07850c7e174831e8823128c208440f8946103a206c4a308190996163826484d30b1c134431d85d20c7218cc2e906310c6e174831a878f0bb41e3440989461022205c4a308150b7616182dc895f127c25744618942118222ec4a108b9116e250845a88bf128422f4f4385da4212368c4a30da13a5e1638e968f373a747a182051e651af635e818e8deb1e6c37a50c38b06430638d8796a17f3d3c79a82051d3d42f610b805f03f542ee35687968bb3177c2ec8244813b027404c801a85ef0b7c17b50b9858e16940818268a16f0f3c1f483e51e3d0f1617683c4a16b041484a50b38262058a858c3dd200542be0da876302c61ae638886b882c3058c1038160a15b04dc2eb83ab08a142ae2ef8286a153)) (q (ReplayFast.packedGroup 6 0x76c6b88ce51af235b453481ea83b709141238cd3049a092c9108b270de207540ed8cb91b6233c46c589b305ca15740f58d430f2613f43b284dd1b75076e37881d505be076c67e8c9f19d615741ec89b30be633742c284fd0f261d9426e8d0683b70b7c31a85130c7a18541638643004e0fc46618df30aba030457389b30b86354c6cf82030be607ac56787931586076c1378a6695cf03041f88027196a07ac3cb86ad1a2d2b3e16382c905862b9c8f88ace998718d4289863d0c2a190c2dd85c31a1a15746618d95136617cc6a58203158534361f8858314d329a43cb4245849a092c9108b271d1e344c6fd8d87048a0f6c7088c9b02364262669c24d1a1a385c6694d0d8496488459382c50c6a190c1618579244647dc6868df7004e0fc4060855d1b06091c6d185c3244a382a8fbc24b23ee32c41238197033e32d40ba8579058a18d432182c31996170c2dd9096a1330cd484c52258b76420c2c190bb01c5488e2bc81a5058a18d40cb86430586092c1238cf11b1635c46dd85c318fe048c2dd811b2125488691084cf09ae36ea910ce8f09a209347084e8f849a3712591c3d11a2d29a638d8e8c8a3f0be474d851e848b02e41224a5984e209cc59140418056046c02041eb87ba157474741db8de2075416282c70586296453481db03d61d9290fc5bb0b05385e8fb8e16a43b02dc8f2521b89fa1e9290cc04f088e0d2290bc5bf09e5485690a8021003a32e290acc7f004a318a909c26d11052c7e2b684ca8adf2c7c1388b94848b030416282c7164e09142b78dfaa42301340278d4303fe36aa907c0210e3a1c543498771008e09c483a520d84e209cc52c520b8dea1aea904d1f718c5481e2dc8bdaa40b1e142c15203805a011a0ffc2c50592144403181fea2f345e427946eb817e336485d86eaa40310dc61c4cd9899e33628ffc41f189547f6212843711c147ee472886d083e23c28fcc7210ced216642c826f10b933662af8cd8a3ef0b241618557016e08aa8b3d16702c534ee09080469a6f0fd4610430189b60c02699c0550a020d22692c04f00f1347e14982a116ed346e38d82f89a2f047c0704cd98b720fa42c14ca5853629a2637c56d0b212c9e16282c7136f034c2ba8244936b2efc1388b268de31bc44d98d171a3e0b1431a82c70c860b0c69989b519b2095c12582511a76170c68d8d250b76425c13c8b1d01da2d641369092936b1bc44d98d171a3e06941628197058e0b0c06b89b5136e09341298d1b1a4a09e463781230236250c48b826f053e424c2c7895c936f035c69986f11366345c68f81a5058a18d40cb8643059234ec2e185bb18de048c08d893f1252079c4ad49b581ae1bc44d98d171a3e0694162819705920b0c63781230236254449881e7123126ce16282c923d51bc668f81a50c6a065c32182c3136609441298cd91a761bc469985c30b7631bc091811b12d51bc66998ca51366094466c802304a634ec1238d1b1a3e133c1f486f09367329468f82c5032e067c16382c31a4a34dc8fb825719b205d40ab89b3136a26dc1378295212e163c4e451f7994a349469b8d1f058a18d40cb819f058e190c16191f719b205d40ab89b3136e09bc2e19096a3ef34ec6528d371a3e18d43218d330b8616ec16282c3212e47dc07689289a6f081c1008d36a3ef0b1c16191f5950a09b45324d379a6e345c8f9c2c5059244ca378c55f017e47c411b86f1025a1ab43c980e104e6160a8f8c26f04da038485d8582a3df013403c51ed86620bd28f5c05b03ed47a619784db005a0c1a8f3c32709b641d28f2c2c9058608aa8f1c55f0b054786297854ca3bf0af42e88768a3bb196c884c1bd2211476e2e885fea3b319cc35380e0a29f024c8a751d780560084023900105e5025e0a485e908b9025604a80970035475633491cea3a7437416b51d18262174413d51cf839212ba8b2c1bf22c9473615181e7226d43fe14d90fea39740b400d823d04d14726296854c9d83016c76051c788de11b4618517f836a45fa131c27101ee166413151c5a38a3f4c2de9014a38b16e42df8fd6a0db10942188c1ca0d741ac4d489750842265a835d06b20da31028ddcabb151e10e449251b5a36a26442138978a37346e48dd51c3886a10cc48751c188ce11d44e051b9886a46e28dfc52d0ed110460878410a37b119c48851bba3762f8c21b8972a377107420f8978a37310cc20d899a819f034406781aaa36f10d42158bdaa36b10cc2148970a36704f41558174a3630b1409e81aaa35f04f41454351827e0d4422f51ad838e41f28d5c29103ce43ea8d4c27d234a40a28d3c27d234b1bf43845173a2e60bd2891c4852245468e09e907ea2070d4c0a49103051545fe09885d708d209f48bf8164a2af1da48ab4f0183621a8c35b8f00a34302340d8913da27a40ce81980aca2b7456c056519f8056078a8cec1b52279466e2e785fea33345fc0b15197820e0992863c08b218e1eb239bc7370eb946563c7854ca327043c2075191820a103a8c7c47121bd1bde13086f70c55062e0f3818aa0cb193c832518d85da0bac22d518b83ce413c8be827ca313079c827435386a6051c22f51618a5a1a7435187350f1e45828c3c64d0362146c8c2c0712041460e35f873aa30343f40b2517f8d6e1c028bec6fd0dc143fe09885d121fe059286fc51b21bd411601584dd2089) (ReplayFast.packedGroup 6 0x18446df84fb02de127c2508373199e013c01285b7092605343c0922d1a16488c0b98df51b420eac10386c706911e0624f84a10b6e124c0a686111b7e0dcc66780251aaa379c02780c509461d8438e86af0d3601e41038da102e6342c92080dd1bea02e41e145b78c2236fc1b98ccf004a35546f3804f018a135427d816f18c212542f687810c1e385469a87610e261c6438b87270f0a1df41a48d4b0a3a14b46c08dd51bea1574226857f0b2e16dc7484dd58c2236fc69a80c509aa05bc176923b0b0934d61f883d9132f48f468547818bda18446df80251aaa379c02780c509aa13ec289816f0c7618cc6d08615040e48842908df50ef21e04393871b06920eac3b0461186d61ed46fa86111c2a03142898d551bce18ec31984a11c02184c1ea84470be230aa3dad2230f691846915816f07ea37541ffc3391d2903160628ccf06ea383a062ce0f1aaa379c06283711c020db46df92211bea111c1e984a1093e30940b786330c8210742e48c28875b019c0cc81a10942035c0ac8177088e0f5c50f40c59aaa379c0278e0f1c2a031470083ff244637d41d683771b7e0f6401284d705f2184438943ada44637d40b783ad07661bb624f84a1184a18cc32085c1083a30a2308cd3503aa35546f382e30ce600ac64943ff9c2a342c0118f251bea184435587191d1a0ffa308c0c1132e008c24f84a101ba1bb40a68da10c22124a792c997094612841e180b906ee03846df86ab0e323a324cbc3f107ff0ddc6df40c59c1e0314012836d1b7d03163da836d247a38546df83eb09ae0be4389873d0e4e35546f3804f0aba111c90c8345077213fc0628d551bce111c70a8dbf07d605bc630849f094230941ff841b17a90ffe24f84a1184a12541cf83a1184e235c32c81bf011a0ffc79247b5932e1ed2923d2231a15486e102921a9aab128c2508d551bea12949238357002e0f0a67eccfd0e39491e6aa8df5098a3d0a6aacd5506be333a91fc49f0942289c6158469186135569228d55247e342c1ae8e0f040a491c700924904ae38542f883d51551492691f8d0b06ba491c31d86331055491e3da923f1a160d7470792451aaa081427e82e5248e05cc92485ed0c1e385426983610a4236fc3c083d90e36416a924c49f0942124a923d247093e12840768492a48f18ec31982570c29491625084a52487018c2888356a47f48fc1ae8e0ea47f48fc51492418046030417283db2466416a91fc15906b63802200c5ed09250ffe20083ff07060e048135237802602123dad237245618cc32085c90f6948de3198641246e170468587b5247b488c6fa523b894612841d8855f1bea40e46b252398666324a84cc36b1b7d023e04780910ce51ed60b7849f094612843da9098a46f38540b78633093e19042e083e9213148be3ca85faa3f744b42fd514d894612848fd50bb894612842528319063612fc0098356a133263420e8990934b42ec2c24909921242644cf847513494266234846f13552656049914c868314941d3416f893e128c2508341213238044ca816f1872265c9118df5088e0f4c6f38a2986b236fa4cbc1a70332049a0b7ce010c7618cc25184a1246a11942398c3d1452265c1b783751b7e1864916816f1a15265e2518e0108ca12842398a29033206840bb9223079637d24cac49f094612844ca8465132d42661a0836b245e36fa1a0d099068236fc1b590998942128c60d849f183a18ec31981990342380491a8469187a287484c8de7088e37d47a192230ada05dc1ba8612a133380425184a11836127c60e8469143a48d461e863b0c6606640d0835f06ba05dc415c2570c250d061a0835b1bcd0d0623184a10946306c24f8c1d094a2fec41583412132307c296837106e6383c667905b004a1c7434d92250cb201cc0da91f7a3ee12a284cc5430946118c24f8c1d06e20dcc7078ccf004a4264103911f044e2e8a917d22f245a342a917d223245d48d625184a108ce11c460d4c3d894612846118465187948ce36a80dca46310f43a2c7450e2948be1e68df4a45b0fc41ed8e15245748846fa52298cb614b40de922798ce0b5a912c659210a47de864854ea1af196c1684c67a1ae1c2a3bacccf244a489c9148ccf18ce13448fb87750e360bc2914c3cd24463312913cccf1946009c63384d107ce0bdc38a877123ee48962df8cb2a447128c25091fca44315b47a151fd819a0f0a8fdc2ed207147de2688ca709ba13cc633c33518cd123e331848f239d47c651391bd88ce287a8b4c5e902920a2a897c6510b9e44ba84cc4fb0a3f135428f45658aca174411c4e8f855a41fa484c909237a242a70bc6670b9137ee8b884f09bef0cc46f9c4d1242d1bde8fe91fa8a6707840f185330b321bda6d1c4bb0771365635586988ddb055c3764d878bba116203ac04f00e935e626e802b03c1352e02784fb068d346e27e820520e1345e2ef86149a2713748cf4d0d89b60cbc2794cfd8d5e0382208c5af082133ae21c8a3a99cb19742544cdda1e2334e3428706998706cc8b44cb584b6360a64fc0c70ace0ee25bec11d008d2c9e007823895cf2df45c1846913e529de32b82d694d30a8453b479794d2038a028cd1b0f2d00be0ea8051005e0042567c4c50b2129a6355871905f11e4e25c82368c7b0a6c5aa42458ce61a9a0f5c61506fa185a0edccd3049648845938247048a))) (q (q (ReplayFast.packedGroup 6 0x31468885b5099e2ad22dac5b5003a32622dac0c5008634442da8c0b05ea370c55a85b506c2174c3b987851c0a488c6fc855d07aa1fbc2c14c0b9a2216d438a87710ba7174c2798d850b762ad612b8e1a8fdf16ec6c245d389ba34e22dac32321760cac6ec458786b233d22adc49f094211bc8e08ab28a670be48ba80788767127c25087ee81230cd43ab40438766321c2c380430a6616d42e984fb009e0dac1d98c830ab60314266849f094202443f7c71d0e2e1a6c3be80790a42053420043b38b0e010c29985b506d6156c2e99223018a302c171804f09f630a46da8257018a27042668633094619042508dc90aba35d42e185bb155e2ad43f783b30d8a00440158d28985303142da8587008614cc2e984fb009e156c266849f09420cd43ab8ea10e3a17b434d8079029a124a605c4cd181636bc19a87570e2a1dc46f98d768ba7095c6c280c50c66190470d85c30b76386c9118df9079e2a9a2dac5330b0e010c2e9855b06d603142da8dc301223614389903b1a72326468984dd00561d3619a920e8ba7161c1b58207018a13342c380430ab6488c12b85d31b1e36646d38d6f012215741ec85bb2185174e12880428b6f289403888dc8ab70dac2ad45b589a2133c2cac2571b91156e012801d190514ce1b8858689db37f42dd8d7a82c314240fe4091a3da0312021c58719f6010c04840fb848e094c6708d1503b2451a021c36b19ea009406284d1064e0bd4389872706e234446a58383009e13ec1a487170efa1c74349871f132e316c231849f092a128407d814d0266124c2f682fb00e231b40168043060e06bc07c910102c103ee1b88d1119ea009406284d1064e0bd438a87710e3a1a6c4cb807900e6081c05180fb0a8613b42df83af8b7200f207dc49f094a0e9c17e833a8123161c2db858719f603ec66d81d505c603144cb84d1004a0d1c17a871b06e2344427d86c30ab63d0c68083af0b0e33ec07d8cdb03aa03144cb802509a20be438d82e30d86174c0488347866a31b2048ccdb03aa265c01284d105f21c6c17186c30e261c9c02783470e2a1dc42788cdb132e316c24a85450a8e1c543b88713207613cc2ca876b0e720e24048809303c103ee1b58cf5018a31b401284d119b6075402782e3132e316c24a802b066a16d417a8d150e261c54910903b0e4e19cc3b88d0103c60d2407d80c709e613c490784ff0ca614ca2dbc36b19e916d6267802b003a013c19a82f50e261c5481d87270ee2078c0f08349068a13cc2788599012614bc27f85b5224e0e222c3c067033206842db85871a0a05dc3a6499789ba336a3a5c74b18511d3668a80c50c66127c32085c10b720f844cb874b985e11a451245878b6e1d2c2c38c3b0e9a488c3198641094217046498447079630a2649c63b0c66127c2508dfd07c230a46178467186e0db4309474d8e9616dc2c38c3b2446127c25184a1192637f41e5874c992716e40624c3b818a37bc63085b91875318631986410b8130ee6f792231bbe0f5406292231bbe30ec5ed8337190d30ee25183391a6e3732605c4dd1a5928a68c1838682ab00940aa80a700e5270626e8d288b0f1d2c2db80c50c6619042e085871b5e37242dc83e1132e111c9118db4932f128461448358896112481345878c8216dc31985c10e96031441a85b90b0d20d606286410c6617042c385bf1b111d362238c25083a306a2c3c5871bde0f7c91184a11bfa111c6144587804a134424f84a107d60be438c8785185230bc23385868e9716dc3a5801d19191d2e70492231be215740628781099e378c02782e30c66128c32084a10e9a381427d85c1079e16e46108c29106a0ecc362874b00211d363a6836d1b711d364cb92231be215743c084cf1bc6013c17183d905f21c4c39e87650e9a327c3da474da44637c417184a3094a1d3419f8bfa932f07643dac24b1ac11e0626e8d308b6f095c2db474d876619cc3a5cd310056323239fc5570ddb142429345b7a442019c0cc81a10942341467d81771a02111c2db86ed0796287a376ccfb1a0a4884680844700ce127c250815d00e233bc3768c2511ae11d4615860d06fe1c0e1d08e948ddb4884308c3cb1a0116de223849f09422a844e08473156515962ab852682df47bc8ba8760818b05bc0628d8104ae342c08d8c9287872f4c20f8bd6877310dc605416f8772379c0b78a288773324c1e18e01018a0ee408e8447132d0f0e0b790988643128c25083c31e860054260832082df385469a816f004e342c70a84d724720bc438c87851b0216f42c1855f049635920b7c0c5093e128c0b78263886e41b20b7ce1502de157426b90c305f105be0b78e1509ae0be438c87850e2604b438e80c518c2128c24a84a11bea0bb481c8d65248e00be2af86af09ae0b7c3a680bf0b0a160c0d781330aca08e411b846f08a20a6c07b874b0e9e1bd438186bf04c600bc89b43b9818a18cc24f84a30c8212842e083b923fe30ea1dcc49f09461284212920082df128c25086ed183503166aa8de7018a13ec3088dbf02de38043da8df5088e0f4c33f85b71c2a15741dc800f000a0d24363c72b0ec116de3da8df502de38046aa8de7088e18446df83d3018a19fc64f8d650b6e093c685467f89f61cfc33f872f0e320d2400187608b6f18446df816f1c021ed46fa83d3018a009c0608cfd0ec105be0628d551bce) (ReplayFast.packedGroup 6 0x1dd60df877499d313746fb4ce1804a0be261ed2351879337e26a82fa99b711a48e34cd9886e46da66bc2a32221333e0df8ef6998b11b486741ed840a07b265ec10b04d532ce14e90e2995b0a6c8e84351890e0d42653c2b12359328e0d990f0993312148744c93839e3ce2643c48722411e662f3879898e30b7c82d4c6d81ae03ea343c6650d0d0246268809083db013427e81ec98bb0ccc1f382f698b7135c19982f6987716bc8c94c298b3209821c4c4a90e6e0e22605c13f08b92d162f08b4497f700dc18d4bb78336064c0bb4b45827e0ef4243845c9647138c18e4ae7806a06aa1c2c08d07092ad65148bf3186210bc4d54a2994522f74215897a9453109c21a8992932f13740f047d18fa2132a46ac1b3037a06e442947cd961e022c47847a3a04a26a4812841918811e36296808d0e1a1c2c35187390f16442c05745378a6e132a3bac08b206642122e0c1b50cba45ba2b0c65d0f4514c628d864d0a99113e046852d071111360e89154876f016c0fe43b18c6218e430943ad8cbe17021c0c5df04760ab4144819b04c90dee0e382dc86ef09bc13689a886c7157c11b433fa3e22882190c5091055010e2238da3243100c604781a703320cac01883631a52010c06b833f18e20494190404380860dea1b1c0fb06c61344018808f0656128c19f82f70e321e141bb8d2f07ea2f4a1bbc4a309420eb21b1c02701f500c61bb8d2909a20d8c696808f0656128c2508031194e0dcc69883df05e21c643c283811a5e0fd42238c1a8703128c25082ed2072488468e838101f500c61bb8d2909a2023c1b18d2d06563174394849f0946125425084a50086008c8f6833f0e261c6438f873d0f0a00c469783ad85da40e49108d1d0703336469e403181820fd460e8c1b17f60c1c1db83a1073e113c2268383070200c42b088d5183e06fc32c902686ef0ddc1bdc36f194d0dde0d381990342019c02180d7067e0dac698817702b231c4092811d12090d8e1ad835f194e010c19f80d70c6606640d086411a6205641bb81770b820d8c51243779a62491468c808f06560cfc1ac8d2909a2009c17b835f0e3a329c34d804d068e094c69343638b7234f219fc33f06c60f9c1f48dc886c70f4419f922107ce36d219fc33f24420dac1f183d11be10cfe1f183e906d63822047c08f09a234a42678d3d099a34e407d837b07fe0ddc65383631ba2373491083ad1a5d023e0478d2a864304744b8408f81f61dd41908d2f05ca31c439483ff1a521e34389871d0d5e0b944cb8c71003e035c62e81a7093e128c0cc849509421294092811d131226344be898b0f9a03741d883f9011e1d9409981b5067e14c451449c1816e19e24cbc0c1017e265c69785751a391dd61f483d10ee9265e25184a1017203041e48d2e9057183429347b581822c8a3bacd3d244234ba354c5cb0d511ca607d81a70332035c09384dd1a42047c32086330b9216fc24f89a90946266c20989908c3740ec34445d3805613cc30d81e08b6b016c0fd44bd8d261ca207dc0fb06e612f2276c55b05e112f60218ca3018a069c3198641196609ac65382570b86335c2dd825719ae488c66283cf167e096c1258cac81f718ec31980fb097a20ac25e80fb09da095c12885b51c3638242fb8da68b6b16d42f885f504a236922dace050be609446ce44ed897a010c06286330c82095c2e184ed1c1235f42dd8d7d034e19041358d31169e096c3da44ed84a218cc32082570b86031424f85b50ba6488c3ba899709da315c2328c36932f111c062899706be37ba4cbc5bb07aa30da3bacd7b06be111c6bb45d3833218cc16e8257094231445db922309da174c6c483d51855174e0d38641094209bc1358b448b6b127c0cc81a10942335c659817b0b76315c62884691485161e6f584471bf112f668280fb1a2212f468a85f10c7618cc30980c50c82161c2da846519d2170c2dd8c368b6b345406286330c82128467485c30b7631422c3cd15018a18cc24f864119d2170c2dd8c56897b03ec68880431946341431d8633093e06640d084a1049a094c670828902f233bc30c85f715ce09e466f805b03ee0ece10f867881f7010c1ba877506da32f2021c04306ba03ea1a3c20102ba01e207dc043018a16d425e80fb248a337c266836119ea00941a383b305e903ee25e8043248a337c2da8d0501f634542e9858681f703142da84bd0086491466f8d050b0e488468082e509fa08144cb84cd004a0d1c1e980fa8fdf17c41f08c3681f7416c75087130bee03ec677478188de1dce23a8c24897b16d4021835b09790ece27e8205009a00941d9455ba2e241d225ec359018a1334922855b097a35446a382df244635341e9905b0e321c543c287710ee615742bf4773a48a03143f7907523ce0c8c85d8d488aff17c42bf4595866245ca25ec359018a488c3b98595018a0d6491187730fde13343c084bd04ae37f42b3824b1ad51fbe06284dd04ae34f225ec02505be13f410281d7097a1d9475386970e2647bc23b905a8f03095c704477389fa075c266877305be174c3c08df107b21574825905a8ee713f410281d7099a36d44e087731b71156e1ac855a8ee70b942f8855d1d4d156e06285b90ab5174e16f83eb24363a6c82d455b818a16fc6be80c5248a095c2668dc91aae009419882f5040a13f438e8ea10d3647bc0a6855a8b6b)) (q (ReplayFast.packedGroup 6 0x126441a498997a6494c5f8841317c50e361c68b228f4734d469b8d3884c71e8c131924d185d098e13189889c1f247c7078a8aa4a72f4c214925297a72f5c5ed841d17a5052e22b814aa4d3247c551841f153d42de209842b12411ebe3d790b707ce0f347954daf9b5e30b2933cba713f211a45d2526588f21d4e3a987169b5f36bc4c78999882626626d7c42b1b5d432e32c90cb0a99434e86982d6a4c713ec27e8f64a4c32a3c92fd11f14f140968128423085e2a7a920ca790ac22a3a8dcd2412371497686990e0a47b388419a8ebe9c4f389c1938e2aa1a7434c91e525b87a20f8c8084f2987d20f841e78f28a4b329f44de829314d9495e159907ca4a7105c5ef497597be10644ba51f78cb247da916c58f0759251e1378946a3a315d48e851b9a37227f28bad17513ea29e414b8b50a28f48b48a34e919d2224628d5c6fb2355319e32d8c6721c5486639b914ea3732d5c14b8a80a3272fd41378b2ea2eb45d414e829314d545d64dc829113d12c861388b20922b3a4448a8928a1a30ab414549e3a2ea278a37fc6ff0dca26526abcd5721a2494a8a3d193228d45d613991b88a9f13ac2a74d6f933635bc8ba8bdb08322f8a1bbc377243209cc4a552559e520f647904cd99a8e33644ba898d085a26a216bc65b05ad2d0e2cb8b42a4a7494c4b350c9a192152a5a3cb4704da269a771c3291dc5494e2148962a4a333646a38966a48349044f782911385493e08e8f02a49718c431f924aa49b308420f8990a497163c2e25249925210d45495247a1a64382920c29d052629c2852c263214a26264c4898c9afb42ac6be907ea47b196c2a6523b941a10dc4804d2da37610dc69652399236036c545523585d20b9c19d522da32606e40d9890aa45748ac14a82a113dd48ae5c182931479377e2e881311bbd487e2e7813308de11426efcddf0bfd278e4f1826d121d3b968ce8ee5226948661bb8b48a41f256c1368b1ca41b483414a82a113e148365218293170d2d3e4d8826d169d48062319078a3ff066c0d180652055154623b8550a3eb064c25751f1890643ba3bbc6af0eed47b60dc81af10e9479e1b9844ca3bf1e542fc51d181a60f1a878c4810c2522ae0768ea2914708ec878828890b322ac42c827304e2228a455c8bf10da09b445551c78c9e0e228e0c313007133660888d4719b210e42188bd69613107c5844425886e109458246f782221bda8dcc8ff04de23f28dbc95104de250a8dac9fd16ae0a6c5de51ad819a03ba8ccc6550cae2ee25a6c469176925364a6826f12d126d65a689b4a32707040da81bb11fd460e8c18331066e39928c1cfdf066639ba8bac431084a2f4a6b7c97112e6105c4bc499b9336108c21c842f1841266e6b78991082a266a8b9c46908e62f528b7c4e306314556009902d007141ae8dc906a9c033a84700514792ce06bc4fe51378cae196c5fa4aeb886610745754b438b322d0a893c05900ae06aa890c36d0675442e01a831c8a17142c0fd510380c206aa880c2470519422e076908a931310744c450f1833609a266cccd9185e10bc5f850e9802e03ba868c43708622e9a867c0130639430e099818ea177142c0fc43b18b1a0ec20f5c6390c6207aa857c2ab0486348270dc42b084e246a6fdc7390e190ef61de85768a83130426285409afb05140fd46bb9afa1aea6f3c4771bcd368e6fd89291b462aea6fdcdfb1c362a8a84cc5030a4d41d68ef85d105361e842fe506d893633142e787490ed9416e23b904b995a0a6c09891988a6f14ec29b503984860a22813c9c505422b02812c91f082a2482800c26d14cd3ffe5468a93082e2a2a7bfcf7f152624a42178aa69eff3dfc21c843115153dfe48d842d123d3dee20e8a7e9e8708fc1334f258c6218fc2c585c29def29e41368a5a9d430bb417484089d2348348fa4e4b85da15d42654e1b9bf6368c48f4e159c2a2aec20d8aae9c2b10cc2108aaa9c1f10d45514e01a05e103a6fdc431085224926fcc13f02ed37de14a85d11beb15f42fe4df3836a21d26f7c48508bd04262078109081137ae2e781331bcf17f46efd0fd02c5376615089c282cf036c0b34489891243ba6eac23b1d2d373685784a89b8730a45fa842f186530a621c843117b12d36139826d1699042608483c68cef03dc61445cb8b9619da6dfc45f08b2050c83d4daf883e307a6d1c42b086e2a9a6d0c5f70be63f422f7c5ef0ed136760a48141078d36261e3840c821f043c1354d859efe392c19a8f7a9a6f34dc69a4d818e921c220b4c1691cfe0c9473c416986660cb47ff416782ce06040b44d7d8dea30a26bdc461092535de6198ba904de2cf26b7c421085a26226b5cfd31cc20cd47e04d65890a184a6a4cd49135a30cc2158c529aaf25ac5dd842b175535560a4828c9a9b00ac6944d499a92269c214898e9a9310dc2188c2c9a8f33648da4d3d8b3203dc8134d39924a10744904d37886e10945554d3592522aec20f8aae9a5f1a4436c491584de2452696c433123534ae00b808480f7033c1e4407780f6000c03b4d2980420114693d0010ead348609e82888e371c6c0484245848a038a68ec61b008908e62af80bf047134666fd82f49a2302fc1b1459589a21652685c4d51d413406267921e868f01341a3457f89a615fa67dc02523d933d62f4910299df0a648684c5b87ca316a3d1d0a50f45) (ReplayFast.packedGroup 6 0xbea1b1c3eb19c1077609681d50abe02fc3b2867303ba0d8a2d3c4a30b4d02c64da89ac815702ac0c180b0958f0afc07b86be958b066c1444a658ca204cc2378cc293670dd430c46cd8526438c09891a68cdb1b3448f822510c619b44828071043a24dc532898d19ae1dd44c983d91365299610e8937044a218c336890500e206c436583d9227e255435182a90f1e1eb44c949b392aa118c23482a919ea262a496d0190a9d24562f190388d8b14d48e346a18bbe1a82336c6cd194e264c33689910cd6071c16e82a7123e255410e8cef126d19b6158891f194e264c32581c724f61b2c336898d131e087436289368feb432484247e9840a3db2377cffb040a3dd2366c227131d1b16362852f0a36022c0df8cef20424524254895500ce4802362c22510c516062488f7889df07dc02f910287bb163c2e343d98362446a172d1ab0e0d07860f08e90847b135426884d7202908d61e683e51dcd08ce11e826483ff458c0ba41e38de20b946ae8dbb18fe35c426e802b04b6078c36686ef03fe08cc11a80bf0abe33c412b8dc483ff07fc4d98d430de236ec26e82e51aba35c412d8c7f0056078c36686ef09de09e46c5825306c637120ffc6f11b7613741728d5d1ae2096c63f802b03c61b3c1ec81d5058e32e490a921107ba13bc34082e30fd236ac0f381ff1a8513be3788dbb09ba0b946ae8d7104b631fc01581e320761dbc366878507b218d41638643046202fc67882571b8a170c2dd84cf14ca160467784ee87bb32e490892150de236ec26e82e51aba35c412d8c7f0056078c36781d5058a18d416386430fea1a0405f8cf104ae37142e185bb16390b961728d7087b31bc416382c9058635c41ec82e51aba096c5638a450522362c1288c7f1ae206940cb82c7059233c4091811b12590b9637882c5058e26dc0ed824d049636c49088dc519e20b9406083dd004631fc0ea802b023647621eccd710de206941628197058e0b241618ac515a2096c1368d5d125e092c09142378046055c03c41e18596245208cc1b9037a21a2072c4fd0a41014e26e825b09e61dbc81d812d03c6003411b4011802236e402992d31919014e02980fb002236e41ec83db0d8a3822029cc8d002236e406284d101f6009c17a8713229a0b7c69880531bc649141af8d511992075c026867280a734c40088db9018a134407d802705ea1c4c81d914d0e520b7c62f849501ca07548eb81e10ce634a408981190116013c029915a8d8b48846f84011818a0044646431b9b2a0382008c36f199203ec011914d06da3814266872906b2378c27d804f05c6128c25084a51a6234146e8808f0672075418c831b0022130400a86c507924b346f88e090ace09346b04d0586de332407d802306da381463680fb099a069c24f84a30332047409290a50f650f661f883d925a23412698c02b1a614b4e19a80c4a5a3488c6f852cf816e02128a6c0c1017e4532966c55f0aba45366b0914d1be14a06328851b2502037a3cec46b0f394b2e045915aa5930b2429e8646a58f095409352c584923a5a961cbff0862304a95bc48506a5051e0a392b6a583041475152bf8ea611ea676cd9b1b1a0fb467652bb849a0a228c0d1810bf9302e74b91d10da10d562f084cb06aa117a2b5c56b0ada302a886c149221a0f1495d52bd82924aee2f48288a573073416e47ab8f561c3c8144f9d8b463e725a3cb4717714ade0a1801aa21b052488645e58932125c61245e18bc2179426552b5893a125c5ff4003893a126400152b3a53a4ac60ac8731255f1d5423d52ad8a0a141c22c52ab804a4a7439582f48aa7154c323434b893a126402a850106954aa624e84990936125c61c830918194a9e24d849716f22aac14c8c428ea34a843a88478a54b005407752a38932125c243848d17cd000e391871f0e5e1c4c1a2800305e94a7624e8499253911e624c84970be211e2950c49d093213ec1a14301893a126c180529f8e8e10f294ec04f06894a6e0ac847aa5330d143a8c7270ea14a5e0168302a52b16fc19b84f6a52713ec1a4474d89ba00ac389874d2076467a35dc0bd017602fc35d4f79856e077a7bbcf771ef20cbc72152918b56103a2b8c5730ae2191a947c56b0ad2191a946c1b1054601c40b2528b8b9e11ac2fc5289837a4a1e14f9028a50b06c48c2528381d602722cfc5a10b3e132a940c6250bf549fe335927aa4fb118c2b0527b85620dea93cc5a3081d46be15591aea4ef12fc26283c7002a0c7293ac4e50c8d04ee33484ae81cf039c164809d035604ec8955273a0ee086a938c1bd24b949be20b8be4a4db03b49294035806a0c6a935c52f0a9d494e82c8176a49b06f4814522b837a196c3c690288a9f194c2a751d3a3a602b28f6cacf0a4d47762b683c0a36b03b409451a9882a20da8d1c52d24b943ce87980b0a33302348ee51158ba209f2882c4bf0a4d1bf628285268dc30acc365427d8522079c32d852f04fa084c0c18187235109f63708f590dfa1c1c13e818121c1039601880c481bf196c88282d0800b039400280dea1a348ac8da50af8cb2193c5e049fb88e611944fd4c5d803e317267dc4d119f5010600f80409e87177c8684d39836e47b269bc653233134d62d48f428cef09c433b4c5b8a6a44525f1c02118b516be2f190ae89131774244410f8b5e043a1a8c5e506a12f4e15791a2906b)))) (q (q (q (ReplayFast.packedGroup 6 0x13243e883f700320b9c176882d01de036c80b8f210fc30f2c78f47cb8f963e4a3edc7db103e105c40747db884246a23e9c2a114c91ef6420843110591eee6dc83e5079a3f2a3dcc1c320ae05d21fbc3f70f721ef43dd87eb0f921f3e2158fee8f9340543e747bd8826107441b47bb905a10a442047b987ee129c86492350fb620b46a888108823129c26484c709863e4c416842b0fa10fe63a282f287ef1f843dc87c90f7a10443e58463091611fc1ce8839105e203c2e78133084220dc58e87dd074a0e8c1ca87b707f21eec4198823057606cc32d83f68f7310443e5848b073a091c3dc47c99e2e1ef62088f910822105c20a87bd073a207a3dec7bd082210543e5848b073a1f4c41087dd1db51ef617382ed04a2094c3d7441188221fac3de44118992131c261841121921fb44164411882246ac3e744118f92210420887e68f9310c4216839d0f911f864188d51246a20623efcee110951f7614782a1163a1eda2a7c2bb0582153c3f847db8836104c40742ff85fe316a3ecc52d0a5e209c81c87f08fa708b43dcc7b9082a108423188371072123423f90b90fa6204c3fc83a507460e5409985cf057e03f43dd8833104606c432683f7811a14b41fb47b98936122c246847f1042203c3e98813198a105c099874f103e42e43fb83a5072a0afc07e87b9101a06c404686be8fa71f7c20a87e08f970e743e587c9082a1f3a3e5c4190846203a3e2c431240510461748ea10c7e0bac176840b03460e440cd863708c2104415f85930fd643243fd8825107e1f2c3e9839f10021f14425884710a2213c3f984970b9e1dac3ebc75f1a751f160d782e905d60e4415f843704e221144138849109a1264099852d0b9e34f43b480930e0e1f143f847d3903210dc40f47cb8faa1f643e987cb0fba1f6c3e486550b9e0e7c69d87d7237e1d62412c7eb22ce0e7441287cea2cf43241ce882522cd1fee24587eb2192476c3ea87fb0fb1476e8ed9203a02a20c28b3c80f087220da7f7c4290fb120fe864883f086a10e4425483f8fd643243ea84330fb120968648825086210bc40f48258fd643243ec842d0f911ef63de848d0fc51fb63e8842f073a20423decfdb107a0e8c41f848b074a0e5442187bd104a023429691870fd93f6e4168427246a20427c9cf931062107c3e74f93882610643ea4f91891a1f8420a839d0fbd1f9e24687e6902720bc20a88129e2f12343f04ee1882e20c276dc2e705da459c78b8fdb1f223c4c1e7824f1fc508d611a8edb079e3b8278bc2ed22ce0f341f28f931e2e093c7f7516785ce0bb41e883e71fb53f9617382e905da3f6c1fa8fd887f30ba417683f907fa3f923a4d16724990fde24c818f0d7a1dac3a483f68ff710a43e747c594ee153a208c2e905da1fac86484110f8a1fec21887f8a3b74324218842b0916212a0b1c1b30266058a8ecc5cf0ca217f2661c071198546ae41b8439073a203a36ac6d505e5469e2d28266a2ef04f414243bb893612641dd4ac58476099c1328637158945363a68090a237169470b482989aa1d5a3f9c52f0a5a20a481c87f29a4f349c02351038c6e18b42e24d33888e34ca871c25304ae05f2402c5c30ffb18dc30a47b7a20620143db90e307421ff2881c3a521c7153c11583a3100a0e7c87150f7811643ce0df80ac87ef0fdc2285033837e40cc25450e38f6e1ff20c5c2990315435629790ca8a9f087c2a74d87837e432a3eec2e905da126c24e87cb0fba2092405c51b23b5201e0c882dc900320044258659109d200632986551091153e10e854e8fff0bac1768d868f8f1f1c23b847510611f1e3f084710fc91ede21388008a9f088481c87b70a9e1f1c91a83a68fd70ba417687dd820a102a3e3c39d20721ffc403852d011a1ff401f87c7236a1f74861880b230e1faa861c1cf1007198c24584ae8a9f201c3db88030cb2153c4024809839e04ea401c7b7100e40e43ff808d05ce0ba42a78805037e02bc8b0833b0ff9153e81c87ff0a5a023486180af073a1a7435187fd0e6a1e3c86a854f10062024864c5a31d41430e0d881b70fba46d43e350438536476a81cc53f05d20bac0508390a043066c0c981789aa30bb4213842f085a10543ea884b1aa220f280ac437083e405441b85a31059405620f8ea110590c1605083049ff7070c07681789fab119c2b04fbb827203ac0bc4f758ae60f026fcc1c31bf13b9e219842717553a4608281269c1311d40da90649c0b193c7024b1f85d20c3458f8d428a07140c28286469c0b024c29ac535071121fe14e887e9be318b42bb4de3885630fa6e8c56d078d371631f86310b9136ee2c484ca9a2f199468b4db99f760f3c7e14db19e4e0f847904dab83f607dc28782889b2b095c2e34d8b98e200948bb4d71804e0bd26b0c4d709a23f526aec4d109ba34624b1c66d12c52c9e13c8b2703dd35460828d438b46103269dc1b508d212a2029c55f00a5156e19a855b01211fa67eb87e91d9934c626e92169a0b00ac69d4cf58dbe13ca678c0630a2207ea664c571078d1c9694f8724897b12f49014387811a06cc15d849d05ae48a438690c3070d32e62d290f6870f1c2c3c5870d0e721a8c32d81bd239214b404684cd070e02b427d807100d214848219292991b06f414e807121e531fe86e80aa8cef03dc905867698bf04c414d8164963b19ac95c42fb8bee) (ReplayFast.packedGroup 6 0x12945ff8c25185a1124225852d04fa441c5d3427d893e09f424f80830f0248fc31d863308c6185c1548b7115461494616828f2316087457e427d844a23620d4c63b0c66118c0418781247e185c29286450352127c250880f15460acc1568a21184a30b45d38b710bae1b3413e81e504362bf23c0c083093e12843c091bd14411e0624f84a10f01203e29285130946128425288a308d2306c5fe8c27101e235c1d0841b22e5228e29285130106128c2528a23143a285440788790742106c503480f8a5a19648ac90d88c2300a41fb4587811a14b488940839146203c910808307c61842041c80f0b0e069c0cc92c7093e128c2508aa10106309460d841f13152a864078587034e066496382b7093e128c0d0cc311f36308a041c80f0b0e069c0cc92c70c82092413482ab0562118c0d088a302ee020c147849f09461254252846711b22e9c5b88bff183a2cec4c681b7057619449268137011a03f466949b388423072407c1991146069c319849f09461904093880e9147161c07682550c66127c2518641101f1714131467f857602343fc81bd19a5161e25088a30b0e19fc4078aa908ce2a82407c47108ca2ada33fc8a30b0e30f420981a108c606640bd81791146161c61e867f101e119c0d08ffb1f35203e31984a118560a7c93d8ba48cff488c2508d9906de0d7c1ba8d8f1b2636941e984470cfe30ac64f85f11ab6093c6d345878342118c0cc817b093e12842c38ec113660dbc1af8d8f101e364a760c49f094612845558ab307562a8a4d9c8a30b0e26cc31d849f053e0a6476d844708d63b045b89245235d3b6e319849f09423b6a2c3c8a308c606640d08179244605ec24f8d991dc20dbc1af83751b6a161c2fb8c3107d6095c6fe4ee18c66127c2508ab3189a0a7c76dd27b17653b0624f8aa30c66364c14c829f16e2130c5d349b3893e128c2508c43189a0eac61848ed91ae11c447648a388c606640d0817b0c7618cc4d9480f888e0f4c612408f805600b404747df891a47522aac7df114609a4316880e8aa715542a94ea18a46167a743c253257537de2c584ca9827304c49b84371601304e214842b127d25fe218842b18250ee61dc8985083a25fa1dcc41f07710bce01382f29bdf1c6438a87850ee23a1a6f5c2130c4a44a26efc071227937362ee8d649b77168c2e24b7d81162df26dcc48d08993546231844c9a7b1acc94646ff83ce1bfc8e64d2da4d242dc492841915552b9e01b8ae69a4f01c48844cdd813e006a662cd9d20fd2df60df90528003000400680e089ef177430a44f58c7e18c42e144b189ee12c427a4a65803e2df24f1c4e324e9006600c8dba86ab00641aa45e1803217820a3c019028d07fe00c81fe90a300648b1459f8032167a427c0192505039e00c80e6909b00648ff484b80324552424c019222d14de00c8536812b006404a48478032472a422c0192255210e00c8ec090830064839483f8032421a41ec0191e3920ee00c902c907300648154837803240ba00dc0190035132e00c84ca906744b430045c188d21702418c5b31a591fb632887ec8c3f0a6430f43cf87c20f3a417c02505e50d8e2ee8dee8467135c1b1411983820462083c107046520b632e90ae813b006404e402f893200ba413c29b1bbd20960da8dcc90470b2c4f14551835e1542410c6511bed207e1f4925a903314bc92e4813836a411a2b1c52f0cb2158c8274811804a47ba407c19305b920360e3915e90171ce462d4807839a41f2400c10524f11ffe32c852d215a45923fdc1c324d91fe632892888fef06f416b47f38346086a3f8c1bd23451fb614a924c848b02fc12247eb8a5a1f9e0e0925c8fcb193428d85fa8fc70e7474a461f8c9a202a301c53904351806301861f0c011f7e31b862f054a201c14445b585120a1428785b48fbb14b43e447db97e628342378be68fab009c3ea47d98b42139a3ead23305ed1f4623a8560879f0f941e7900287970f841ef83cb20091f3e236847708e631323e5c1b5036606c445e47c98cb6489a3e3c7c71cca0cbc7ef47c786520c9c73747c589ae0bda3dec48b10111ede1c883a68ccf18e430b45cb866a3df22a7c66b0cce08aa264c2bb02663372263c2ab038a020c83c44c3854e0dea208c0211a4d0fee31b861687ef172c02342ed83720b5a175c29b21650ba61428287032218b416e42e7a3be1d6a00cc0190fd60b9c3e482e700321fac86487ce85cf0ba417680190816064c1fb8ea10c5e12bc3f590c90faa1f14425401987ee006426488090986104441882e7109a1f1c26388490fb20bac326819107f6463442244c789860fdc00c84c9101220c42638415073e2062173c4c307ee00642648809106210443f284c705ce0bb43ff8845075611b480183e50b1e4042175c3f70032132440484c30fb220c420887e5098e0bac17687c70fba19341fd8845231a11640cd9103258e3f941e68fea87f7130c1fb8019099220242a784110fca131c17482ed075641b41fd900e8993131c3ed839d09861f7c26344c3898e106c20984c2898f20b420887e300320fdc26482eb05da3f6c41e844d039e12bc3db813b0c9218b433181b310821164421859110760a8423b857d24b637aa1e8d0171e420f4480144c3a46a203a208d1b500330fdc26484c7098610443e587d1107a00648ea87bc80331f2c3f184c70986)) (q (ReplayFast.packedGroup 6 0x81c1008f6a865f3ecc1028f6086530cbc194820502d13df61238d5493e70a4414f89f296b70a74151829716b5391601c8850966307e40fb84bf219d25164a28b9705322d424bcc6610c29251614f829116c915be2b78979128a09bc4af456f8ade09b41398b309c5f047c0908e2e84d316a41344e1d9c3a39127bbd10105713cb6128812883530fc40d44f2b880606aa790c93b084a2c3a2f3c6550c963152146c28d0bc6179a78fc7af0cd93c762d68f2c959309bc5644f178b4648b277ec11d1cb93bb628185268503143c1404d558bd23552771c247028a0a32202c66b0d0501ee202807a85030a040fc4e279b7e0f02197c32f1c4e0cd47714ee18b4a48b276cc37108990cbe76c8edd065e3892756c42b1d593b7e1f683d29db70f4c1f8909c8b4f169c2d584ca9d8322a413788bc9d5b10644704b2996522f0a751c30d09cd229e45388ba8c37186c02348a791ba09bc4534d8f964a363c5dd48ed91da119423388de9cff06ec42e4e6788e2419200cc01909e9179e2f384ca9c6f048408f8e369c3b419c08f8e1c877b17841de4e498ae2033c83d4e45a0ce3882716c5b91d9138565d4898f04da2cf26fecdfd07da0fbc7e14dfd9f7a0fc47e84df5985e30dc23a8a249bdf290c2388a3a9b93237421b88d88b5b0f9c1f483e3200d16a62d685a9099536d62f08da7828e117a6d2c5b10355020e0418b909b330cd47564d939dbe38b419a8eec974b3b4c5d28ece9b1f09c44b34843854625b2091c1950346210c0914d758a7221042d781fc98f7048463d4407806e101a6adce5306663eaa67accf50b7e16f47fc4c9f8b763f8a4d2c9a501c5172e09e8c9e86533ddc19485cb1c890ca619383291c913466741832b1cfd34565eb9173140d34462cf85c29a0301c44fa4c1b8f8e306c7ec4cfda47a3b2267acfb50b723ec2456c8ad05322302029c5bb099e014a674c28b0bce18ea669cefd02363d8a664cc610c6e48b264fc05b0b6a07da644c05901092ca6594827112d9320e5ac8299178530766ca812890ff21fc60e4c7b823e38ca636d24f1ca531862c7865f0c2931760f9863a987b06740ca8178967330f459c89f4987b0a7c14e8a1298430efc249487f853e21fa3eac3e7023a31743ea871d001a1a4c5324c1d90ea0a8c4604c1b9fce0cd47334ba5866a388a5b7c5b907ca37bc5f1487790ee0a8c4674b3985462e5a596c4d11a3102d605a80b3034d2b9e0ce81a301a92ade2f08356936b20e475148a5914a233413788b691072214441826f111d2536032801a816326d44a680b095432e7c1368b38943f2e441378b2c8d4f1d1c21d450d8846310a1abc50d06ad0c6e2f0845e808703040ac802300861a9c071407580460c6c03a4a0b9f1202fc78549e39c2a2a4c546841d151d25d623a8467141505160a281418282006a203c40722d925ce90c919c91af0aa46789168914745a48e840e7820a070c0738122908703a404e455584760a942aa480fa33643ac853438d8806115422b81ab00220e323f3c477033118062be84770c011e0615286ca8eef2104394c09d04351b561f1890487ab133c81a43d38daa0f4c79583eb1e3d0f4e1e983d51e4d1b5692a8f2c8d9b177c15486168d17071c09e82a702e91a0e2d185c88023004457346478022278a2a9c0110aa5140e00885028c8b004466444ef802213ba320c0112591039e00880e68c6700448934571802215c2251c011251d127e00891b0892b004442140cf8022033a004c011001106ae0088646834f00440d541998c9637d2093c1310ba24602092c1c324a501ee008857100f503ee0768126818b106c610408f92ea104c215897281072e3420f895e8063157c12d8d110d063402008c1a7093e128c0cc801118da048c131401198c2031407d8c6d0062020c008863318da03ec0188495024a020c0089221011e0dac6da408f81f6046c047801f008e1a3c35587b4892b0c8c74a8494824b03ec6368031010600441b58c82806300c4910864109a20492320c02718f6322467487770f6918ee48a84ca824b031419b808f0e52069c24f84a3033203ec0928a65214a33d2319c36b1ae905be102816e80871c9c39e80428baf3a34389812d017e157c68884d71d1a06a438c827124091296090890889432fcc13e897a892b0cdc64143fd804e1b5407143f587ea1a2a1c1c4d1004e0be213ec41f086a2f920d4ce8d004e33f2041c27d0106163c0d4427d834e127c25181990256098a13dca210447287420e8a24835318cc31d8463010606a430940838106088c3c0923e8447127c25087cf044611942358a3c8447128424f87cf146e11c451941a9835209f4111922307c234541f6827a84fb0f541e9827b86da3722111cdfd07d60db46da41a98a26020c231863b0c66127c25084a50f0248fc30b8525051e06a41118a21142a287c5118449089614b43f39267055227ac15e84a5142a14b424f8a210cb2128c50e81a7092a19042a691570f0e167437d89df22f609ea111c63b0c66118c0418781247e185c14785250a26127c25184950942129413e8469036a306c5fe8c270cb214b492e926705522dbc15e813104460e0c8ca83fd031d088e25084a517fa175c3c78739089e316c46b822315f5175e25084a517fa14b432c854c84fb18ec319846301061e0491f8617051e1494289849f0942) (ReplayFast.packedGroup 6 0x29828e5c027004238ca8e0c83d0c2946ee52f8aa704de29f276ec12304353b3e04088388c6718cc0424843908646ec47f4843853a210a58cc271163138ae7678e9f1da645cc7114e259dba38ac1988e249dbb0ccc19b8edc94d7251453c8a6b052a2a5259fcb392005168659f826d1755108e1d18422863f168418f51ab82f20dcc0ba4d019a0222da800c92b20022a1a7e7d1ab10a936866d08fd70bea3f3a8dfcb9712f609b45995067a0ce2ef28d8d1b1124946f655e8bbd05222e0a8ddc29f122146c6540826d14c146ae90988849def3bdc48d45cba3d6172c33c519592f60a7c4af45b5991216d44f34d939f623eac72983352329027e086809f2381276e03888239046276c47f827114012e965d28d991b2525c65ed897104e62e2a596cb2d1d91147e012851ea3530a8c14e8b28965b388475f80211d3a13747648b2d1d7d3b8e77182b8a34b05f412b81de916b3b3c7b782051fc122b6456829f11820a4445a4b5385320a7c5a951a39fee3f8473891731e9d46567d88e531f563cf40108d5ca1a306c44344965a0d2243c4d8886d12ca26a270dc297170d312e151829913e12ade2378c4a80c714440318ab70b4d25968d089848847089c1cf8cd90b8e385c2d18e1b0106094c2c7808f23060a7c55a40838106108c21a841b12c9408e1cf8cd892bb25744b6829912a123964728fbf066e3952472c3310666397a3f0c571078118f681188e511c2105c47843c38c7a434421487e0811f023c1e148e58852104c47247e1a41a1f82546c91b151a1064545518da33224728c0c36b089939d619b8e74a13f065484f517b861e00e20fac1f50435456629f8305014249ca272d1591e0a0fa47e14319821e0c645fd84e504d545ce26891728e3735e438d86cea2e71d343ab51678a7e459a18fc5a3063d101e133840704c945b65e78bf917e223348d08a10a2cf028410d5163919201c45064e358242047c71a50c983e643224aec29f052225720a5c40d04c5004e00980150296004221fc5a904cd0fe61fc843e8b5b45642d6515f8042009c718515987ca0f9c7884eaf9b6a4742077cf0f1df6081474440cb8a3626c2064c32f1d5e3b2a05ac0ef21d2032c06480b5010945564bb851b12f53bf677e8f0aa27b067410d512d8a362662895c2071c3944a628d8bf28d4f1c642dc86a6a24f30c42188c568d531aa40024f23a3923c8c22751178e161e2c8434e2d9c5a3b32889c42912c54316227808d2189441e10c850aa203168c69650eb8c4a48ba843c51b0a95405e72e85f11cc14016335837a82830a1c14481f1028134de69b8c52946f1f3c2388a368fc3421c5ac829b17850f4680b83d107c61f826c7cd8f0b59347e26285268c7b347c802863d17592e3e5cb8b9108ce2e3a68fcd1f2009433e420821aa193027430150b9882610ac4ce50b7988610644d550b39456106448550b194fa158455150afa34a43ea856d02f08562af48168a80a13b19643268c30a10f48345004f1d83363c7276dc5e108b90f5e4ba883c87a73b6c1e983ef07ad18d620f8af88b87190c31a85c29b5f140c3028526933326646d743c3878625c2839c625226141b632f8d10a007400c53c50658cbe185a084c10904c5175e1f885d69bc737dc27a49999bc626644d34de38832378a815c47308e2284a807c65f201d40164f58a27052a27e250eca21143a107c4824827835e036c23b88269e3b064c0ba47d586661f525b7c33516dd19fe24e867e9a4f0a7469344c983661322179c3ed05e505be012816e8de7178c83245e78ca6179a366c6650d9900be379802e8e9306c43a44b1f963e49e2264c499099119de15f86769dbf0a7c94046bb857e1aea661c29d198536c65348a8494ff40ac53f4d8f87be363a2d6c5ad1b61363e1f28f1c87af0f5c76f9004929f09cc137894e86ef0ddc6c75067935609b45a5506584860a1a4d9c9b3185d415e6188b71052a2e9a169c65123f60b4a211c96708462eba829c96b01b62eaa773cee7172a10a45c55039906e103276dd09d1db642c41e95035894e2624062c42708660312067c0cf0c890b9e32782e70951296e5498a7904de296a2d3c5a7035540be81789189bb33764540500f8b3e344430281aa80fb01f400d4fefa01e24627f2cc3b1c373fbc7f290351249383e7078e1b124a10bc5474fd99fb240e4547842d157540e62138429152529a64e382a115850a4e1498a68a06b3f942118aaaa05f24ac14a89169bb3376455e502d852a29c2815c9bf05422ac280ac0eb0035403e49582a111f1400e54a82a113713f967f7841b086a24827edc42b14f90b4632b82d0955f3f6c5578abb082e2aaa557cfe508262aba7edcaa71fb62a8a7fdc0e900353fbe48d8a8f083e2a327f5cf3913c520c641892492375355604b83c51aa93f962148fdb883a2a7a7ecca8b154e10cc5514b5596aa0a5c4fc4fcb9cca3eac08d8f129b6b0c341878db49f83051c22d49fb93f6499a021c3d700853e6e1e287ae931b11d4503498b931626342338992801300240774f9389461642751c5ab09cd25d62d58ea28fb71f6c4ba9173142528de2328a369f232ce409e89449d5f3aac1018ebc96b713042c849f38a1e07e24f3cb5b13e6279c14c8a029c8339041028e229c3f3f0475f82051ec5366610382031d5e366470f4eaf840e080c757432f865e))) (q (q (ReplayFast.packedGroup 6 0x259a6dac9c3157a0a6c5384da589a20bc26bac1bf1cfd214600d88510109230628188c09a2f01c452148d591aa23fa4a3c94712c133a6828909f00c9302624b849b093a302262ec5bf0b292d163178b44964338ac2494ae78cd21722515c21b15ce1ca220bc429082e28aa428c85101a92a865908aa08b0f19342c349cd854e452a29dc53b1399193e253864e946f19a434141f58ca24a1a04cc09903e926de1548d16805f009c017497f9fd620c24b2c1b121f1142e6ba850a91db317467444a59a3e1bf43388da4867f0cfc51b89b6881708047b343d791da0cfc66d807117fa30ac8d08c248487090c0a043c78e363eaa134c36d12fe3b6413483710a26087419d8fe307260d741ba8da304c635241eb838f1b6a129479a83c7049646b417483cb1e5a42742058cf50bea39021e3c3c70cda418c63682011c3912966d184a51b3225940908e291cda080472344a58b7e16f480984a51d0925fe1348513073a0e4c8a38da304c635246ab897f021e196c411885900e20a7410643c7879609647578f9a84d309a46538d1f06e2071c7dd852706a20f1c93d862f073a0dd480f814a8817103420583fb05fa0c246028f2311bd09a61ba836d06e205f4125901d1e422f4c291901f04d20e74289833b07260bf46a48d5712fe196c1bb88591e463dd42b984291e5525fe6a48e050a5a3dd44bf8985085226027f1d1330d9a1bb27bac97d17fe10dc6014ab7a1ca17741a98160946b2adc51d8a4308ce28d23f9d1a9104508fe11f85a904d621043f94b2184e62c8257ac52d15e93dce23a8aa293df33bc4f7438f8336068c1c74f71852227aa7b7c66721313db6777815d02b63a223bbc2430eed392e45185091c953cd67668fb504023db2796cb0116ea30dc6778c329e572a848494f219e4208aa628c7f304d52ade55b847508d231421ebc2c30a46199c33283d69e431bb484c821a9ddf3c0c7d781591d79327e64f8fde9dd30c141154d7d8a1235f48994e45910e2a5c53e8aa524b21fc20bdd01d203e39140bd46438c5e190a6f9c1bf1be519de045867693bf277c512826f13f13a8e08185a904d5099e13382650c5e47d2720cfd10b723f32354c11d0d5134362dc84cf1a1937668fe813f1b0923b64768dd887ab16e41ea44ed89a213b2715c147084538166a48e051aad2c260ca84ae9273105c43244259e42109449c893e884b3c842128b089c0b04648694df5909e3372354c6a9008d37be31290ca9bb3376446c4ab7956e315a6ecc8f308d623a26cccdf51b2737bc239847718ad0f5e1eb85a69273107421b8938879f15c41e74d85a10247f4260831a99bb06740ca8174988310c449d4ba597262fdc1508a0e8137026c1c8464f8bce193c32c8c588137026c66e46678c62199a5a2c63109cd0fee31783fa818b031481a842d082a31024e6c3111d452536321840c879f422422a8f2b079d0e3e032883686170c2c1c7838b129915ce4e68572965b20f430b4b2b8bba3dd250fc1571dd10f5e31c83d6879f15c484043cb87960f3a50dd095168927361ef83e11fc525e63178978850f45a48e88286879f0f3c80383cd202115ce7fa83e51fb90a1e14382850ae636724dbca3d08d628ca3dbc35d0f6d26ce3798285108244f23bbc2410eed25e631b863f0b4d25ce16092ca8fc30f042a087e08c8718dc31f86430b4d031606289b291cb11c42b048a3914626da460c6470995224e510807111b1108e2f08460859b0b3460e8422859b108c16680ed23b5198650f8bf0859b155c1668f2d084514967b882051fe50b3616683a3044e149433084230252460c12b86150bbe21d68dc87db8866425a2dacbcf04de2caa292c4231e5a0b343ed82270b6a0e8c211839f0a4a08a444991751c5621d472092609127177c4bc825720b23a1a3edc2cd0b6a089c21182290a8614941d18b2d073e1f6c43ac4630252095c8b647dba4823404720829d0ac22832166c55705991f1e7b98dd88d8b27741378a108a6b47141038cf4865f16f42df8eee859b0e8c1978227059a1b1421142cd8b6a0b341bf832f084608846788535051e36645d282011b090cbe2da82cd06fe0cf41cb83a3073e0cbc2118f35044e08843ed8cf10f8e239459c89731c551f1e15c85e91b250b361d18463065e108c1cf83971e6a089c16686c58a6a3764362843314d11b162198a848a6b3cb48c142cd88c60cbc79a82270b6a108c11482211e5a38943e3887f040e01c40b482fd059a3dbc4fe42cd837e1b1414f82cd1436276404685348f8f306c3e3831910ea41bc760807113fa09bc4f04875a23e21d403886c5837e280c4e686c513ed21d6460889310ea22e43e58e049ee73dbc5de82a313f93dbe14f829d14793cd62da84230452089c79a8a8f2006497a79acb391c823cb47154ddf837e377a720cd01223e458a6c9c25120b23dda4b9d1a31c8208147b98f6f22e63cd2472ca8f14922a244dc897315290cbe11082270b6a150c59691df06fe0e7c67891db04a2364c19788e52005477e1d184630a86089c1cf91db04a2364c4728b3924811b1604686c4965b33f459645b58aae0dcc8ed82570b6a45b612881de8b6b476c114822704420e8c1cf83971fb2094412b806722da460c12585b4a2db45b459c825119e9476e094842296772e9c59d826f185d2d161a88b4509952aee5408abb04de) (ReplayFast.packedGroup 6 0x2adc322850923e625e432a81f90432187232ac5df055a3a1c30b4645802e347474781608c3b198c322894d1add15de40186ec8a1f3db47778ec702ae3c2a271c1e7052e45fa262c8011fd63dcc55444c18982195432b8b9089832fc432e8b94892b008c11b8157001e03721ebc4dd18b90f0e79783d71e4e38e404883c31df10f5e71c83d706da3cc21ebcf111e5e0dbc74c84cd003a3be419b8d310dbe34121e1c74d1e210ef601691f923d1051601c8144850b06740ca817683d705f44004035a2ce00d47574171811a2592075cf49229a3eb204dc36f013602148748171039a073c02b8c890496094433c8285246e095c2e382cd04562bdc10d91670a7a18fc0f583d701d62c8c1de832309260f0c67a8d991fe90f5e19d83a682e3026c04290e904a2095c79c817107ae0cec2e386cb01890f5e04d808500ae322487482cd04ae3ce402e8679049608ac57b821b0c7e18e42bb83731b0905c604d808521d23ce4075c09b010a015c644805d0496094433c8285246e095c03385c7059a0dcc1ba87111b0a077c26084e31f820f2c57b821b0d9603141c980eb1e5a0f5c72085bd1d0103ae4008aa9152e221c8d08aa2813709446d0817102d605b4075849506de0b34115844d06f618c4040801b00220cec1d3835f01351256110825702da36840b5884f034e03ac125821d092a131431f8639108215dc28780810035143e0b8810d06be3762262c2570b8e05b46d0816b109e069c0b883751ef203b410d805b076e20ec41b84bf098a143c2d881ab0c3a19c2285c945151512560b6816b049609446d0917711da07c4144850b092a18dc00884e68217042c1324e85927626ac4ab8cef12492c6e5c0827116353a067408f5b202645348034e7b92ba40ba728c33309aa10426d0d21d06de0b3230ec39d1add17566d08fb51f5e17c47d944b9866e12e425a92168463187468941358baa08c409a4533804a14ca3cbc0270f2d35a622291d0950f04ac11491551235299e8068f3c938f4b0c4c049799b8a403a462c4cb10820262204c97908111a4646688c5083a2322277c01703e21ca2140c1571001068e1f1815b000900ee01d807b859a0e7c74a403b9d0a3aec7c78fa71ca23cec00e802b229a3e7c03d820f1af21b3c34881a30076046c68d80468347394473d8fa91f4e3cec03d821d1f1e3a1475d914d1f3e3e6412c820706d63e940ef85f702ba299c076880080f72a1c7d38f8f1ca239ec7d48e851d763cec8a68f9f003a1334115807b06d63aec7cc82071ad23e942fb815d138e20047af81c7202101ee543822b1f4e3e3c7288e7b1f523a1475d8f3b229a3e7c01d82d905620a9416d807b06d63e9203dcd6908c60564400820506b23d7c7d0828109de07dc85d80430356068c1a9807b1f452a1e7d38f8f1ca23cec8a687031f3d299e7c7892b150e09b41398a67234e2b0a742ce511f1e3e9c79d836f1d0939ee79d8fa71ca23e3c8a68e7a9d0b45347cf4e7b86da3e7a68dc3231d2901e602690370d2e1df468d807905360392721ce431d0a0cc473d4e4386660cdc8054c7f98fe1fda605cc0b04c5334e05690f31c091ff631787fc815306f405443059d5e0c1257bd0cf04552b9e1ca92428ea71d4c17c49c9a206184a4e3d1ef0f0603924e2c52d0a5e2bda4e1cc57230e28ea4dfccd31c8526f683d83ca9377171c66c49b9860a0e9a2cfc59f15cd23e609990cc90e3436c1054801937626e44de8801138644f447c8c9310e126ee4de8801229521c620a89be900344f447c812b10e206fc25384290826109c4e389bf1372168c40081051f3a0bf44dd808d1e2e27247f591c70a5a385c4e249a58abe02fc4d2513da27a458c1ce89b898770c6461d5163885e26f28a5c39d138544f64e1842b137944ce27e81ee968f04ac1148b468bff19442ff51018906473a87cc49102f9434e2ab91ec9cfb0c44207432586660c9473e50d197b22e2c5e287f11185427e331848b1659427691d8a10a06b41dc1bf50279e9e1c6c7f0501d8922077a6f8c62f1be134860fd81f70a1e3482808d01f20f213ba1d6c3ad1b4535f65c8829d141929a65348bc30546280268ec017048205821d6d1010759127e78e84ef1e3a127a652c12b074a2fee1d08cd89313409c541431b86c6441418d497f994a2a1a252cd1d1a250d5e6e683570c25072e31886390c2906963ec80991bed04ae25281cb034a04aa426cba305222db2252c0b7039604ac79c83a10e0612941cc8bfa894b0e941d082250396087c094812b02063ce4114824b04a2095c2e3897f094a35f4426497f931238948c18169040e25fa062c0c5131121361ae884ca01b00ac7294feb9fd611cc23889c8975b2eb45a0826f186d400e5fc8b9704de2cca7facfaf1f2a3d2c7fa80531fe13a6e2c78e9a9fd72af423b89c29fc73c9429b4fcd95162ba45ae8bd919de2f72146c249051911862f484609eeb09bc53d4e9b907a4192230c09706b6118211ec23d1d36402c26990089d371334267900c8a43134c2908e9b1d193cae8ba907f167d3c867e685f51f613abe10d916722dd36be31b862d1b5d39fe7e68f0d02b23b22723c5bf0f6529a6534829f053a290a6bac15908f9129684c910509492d365a68a008bdf15142f74119823235d2702c1191c0a06dc45e4e1b835e4342625cc4b1c36290a702c1191aea)) (q (ReplayFast.packedGroup 6 0x2516456839d15fa07345808f39083a2be2456c8ad128a2c04574843315f925165808ae90842324c57c4943853e0a74581848f13a1221610f888492670794104491b94be09b448f48c18596496414e8f70910b221446083a115d123060958435126d22b649b8b0108722ba2442c3a515f9214628d90ca909b043c161481f903e3ca41e146eb9fae3c3c7c68e610dd63f4a3f0ceb31d123b243758ecc8f9f078437cc9db10b1192658486488d5308ac324c53d0435191e628822a8b8320040d981b1110900c6018894c801300c400444098062102224fc031093d169e01887e08b4b00c446043cf80620f3a031c03100c5004e01880128aa700c4776450b806236ba067c031019d140e01885a6894700c47c9438d80620e32008c0310021112e018864687fb00c42a943b38062140a1c2c03109450a5601886f8835700c40d541a78062069a0fdc0311c91051609985c08167230c5458071140d023e018816b202a05b4008400d83f6246c02d806704a6095c2d2824d06de0b34830808f06460cec05b835f0cf2053493f87df076e0dcc1c990ef01660b2400683e307ce3f72006c14507fa003405f86a91c9d05167ee8fcb13150346554892b08562af2059d2a905fa39ec059814501a242b455441459fb62a02068c29514e210ac53640b39cf622b405980d1011a334c34e8735089e10ac8de829f177103465a98b6b05222e82059c8ad0232415c05982bf01ee03445a98c0481a304648b2808d0d3a456c39a83b3089e0e142258c2681672cf459a85871681023e1b782cd00b6441c12681fb0b16094c04787d9212202cc33c8d210fbe26e2059c05b043e02cc0fb8dab03360512047c03103f641841b782cd00b6441c126858b04ae094c48d806703ca02dc1af867924fe34843ef837302320e9c81090ef011e374406883c108060a240d586490a16460c70782090dba1c2c8148b93172222dc5cb8b8f21bd142e73d850b085e2514707450b9cf6415c21a850a811f093412b82531a86214400a83151bee43243e79183011d1f3e73d83d120ae107c4268a9e876f04f474343b39c6a3bf20fdc05b16b62b3c1db81fb04a618ec09e83b28ee709bc4ee433f867e336c3e787731855246e48d80fb83863b3c07d491b825619e246ac25105b915c64618bd916ba281c1ec8ae88a8300c42a085708f07475c74e46f1811a4a122ffc5ff152119d61db90348bff01c450745d7836e4492149c9e710020a4c4bf45c38a72378a2d0c22d0af20962284c58d099512ee0e7867485a709b416940d581aa117c8ee44a587ca0f9c1e144538be612ea228c207207d0a3614682b885933c6416482c71e36058c7898f03099a38cc1b783391d16048478a801d1c8d0b260b18e951e25058e71981631e310b1e7198f1906da3c4c0b1cf03229a3bd2060cb271f020804778407588de173c09981b30e1a1c2435b87050f2a058c0b2845308a217fc060851b00e90b168b080ae8463137411842c3858629644a4826f12c50b0e2d0899082eb16ec1e1403182ea3a540184279809e13ec82241db8abe076a0f1c55f2089076e2808782833f42748e18ceb1215065e5508947130905d61cf83a123c901062848d3911a900c60208c8f008205d40f18c7704a231a43788253048e326c63a83f1006101060ba81e30de200ac16691e50146067c8f280a30de235fc1288d070082065c3498d630e3a09347468e10832f175c1298e1082eb05d40f191f3059a4794051812b032e076c63e8c73040248220edc1e302ea0b348f280a30256065c8f981db1a8235b41008da11961076e0f1817523e60b348f280a302561bc40cb914d1b3e354c1008da11995065e8f986f1058a0b1c161819703b6367c6a98d7f03c2170c12b824d1a0e358c08d825b04f2250a0edc2c90de1067e268891a832f1bc416282c7058631f463b8c7303c2170c1268c7504b609e452b4175832e067c16382c31a0a0b348f280a30256076c2528c7d18ee078449985c300ce095c0ba828118d124ce25280b718c5129605186f103c60b26268893283b7078c3788cdd03b60b2464a8cb5004200ac19a84a48593134437882c5059224cc6318c7d23d6080c6394cdd89a21bc466e8207126631f2682ce0b1b3e065c0cf82c705860b346bf91e5025602dc665820703c2170c12b81750502341a66ec6f1192a45346c14cb58de232d46b346a9803e1aa2593c203040e3ac23c1c2e300aa411233bc20709f6013c81f8783046d13b6101827900aa44ca022c0910e3a1a4c389903b066a13740158d791a2613b48eb8677008929de19a8d5c943f287c0ad81591da5287e50f8ff08a4306cc53b44bb964e12ec29040398072006a593c4d30b0a4304638496f8be6134c27e80e50ef24124096855f164d24ce015891b866a34a224fccdd093d240648d893312de25ec48086ff12a52ade298851b0c9a41321abc35706fd0856297821492f3136c19584f2929b132c41e85030c3123e605b809a909f11b447c430581420c12322c6630c891a8615486a08b5716ac73e41199c0a129c08c4849836a386a04cc53901311d360e084a7228e04ac6f9402f87e200ba36fc485156d18ce6d08632816b368405a465590863fba322c5dd21e116962d288488c3b0cf487745778dbe2992284c1af036206cc42e41f98aee06443768193039e0dc4331835d073a) (ReplayFast.packedGroup 6 0xe54506434b86020d14648415b82b63284193c2570041031e2b380c707750c0e19884d105ed056e0ad8cc70936125c1f183031976009c66684d106620bdc38c8747087a0474632430382b6331c1f18c6506960ffc65f415b82b60dac65d415b87ce0dac65d802706e20d6c668843b1981008623c80210606056c2288cd1064e0dac1ac8cc70ea2330223cc45100420c0c193836b07c2331a228c36f00410d2e24d8497023a0cb43928345893a126c94b4021864e0d14010834b07c236da1a5c34b004317d43a283450d4e0084363809b068a1a9c2fa8021064e11440ad83271a0611e468746a7864e056c6e083451b6e1d446d6830306be32ea2fac3450606056c19386a7197637046db85f50ea20d7c6d645f58d4e0d142fa8db68d4f0c9c1f287530e8a0d14353877f0136340a3bfc15b068a380c013843b06be3782353c15b064e1a9c0138479192d1a9e3a98745064e1a9c04d8d088e8b1d1405b8753860631923a2c34506061d143a9447989ae11e23a2c021064e0f943a24753816e32ea3a2c0b70d8f0c9c26b830302b6334466384798ea611e211cc05d00b608e2322c021004e31aa228c3f10936125c5f1811d066648c221dc6c725410d16181815b064e0dcc1ad8cd11976330426992a10e4e1c4c1a582f900423192181c45106060c9c1a2843b06b6134c39586a71bc9179624e849717ae0e545e2443b804a134c17c87190eaa11e43538dfe860710ec1818dad08a20d140ad8327093a1d146db85f108f21d543bf921b1a8a17945738645069a30122f2c5e5069a4ad23a2c7c5060711441938345093a352c398875508f20c0c74a8db7093a12643a2847f129b0e545fe4745893a126424b8bff184a0e5c2428c2d1862146c551445186060c9c2fa845107ca3a546db4451868a0c9c1f2874506d611443e2c35b1b59114624e84fb1a961c9c3bc825108a236323a2c3e507d20dac67947418a3601c447745f587c20c9a26dc04f093a126494c81fc868b056c1a28dc108770c0c74a434582b60c9c01283451c190c0e3a2832302b60c9c1818dc10672375c7068301099e16e438f876f12f10c0e3a28323093a126c21d84db1b7a374c648802d06061c8c3978d4b06b2379226dc3391b7910ee3a28323064e127424d84970b7210ec19c8c810bea0f846db835b1b5a352c3988747088204846b9443b864e1d142dc8323093a126c24b84db1b521d0421d87430e4e352c1ac8dca8e830c9c1f0836b1b9d136e2dc84d306460c0426d87408e8b0c9c1f285f5893a125c1ce839317fd0d2e1f28326868b0f941a242399a8a0d2c6d6415b8472056c1b68375064e0dc42fa84d707ca1cac66686a78936125c2dc833108761d146d245f58932125c65d8cf31b6e0f8494e87310eaa11ec0ae82511b1908e60ad836d06ba0dd41938cc11b5a33e411c83711bc108e63e285f504a236420adc36d06ba0dd4193897f02b6008c11c8dad07e20d1624d84970d4d08e6193837506ba0db41f4897f099e056c4a6898a83fb126424b929a82b7127424c8497197633041f883711d1a331c3898719025a1c9c3aa834b068a0d0c23d8ca9009213e40ad81fd196e09dc13f8239195525fe66683e90932125c4c88dad06e23a346f0897f0e3126464c584d70e55262e24c849706e24a749588db692ff0564957494d87e21caa4a4c499092e32149598c8a8f8b126424b823307d64992395d29d0e563382353c3310d4e1f1249bc6691b750c9e64e83271c320dd41b6835d19aa371c6f6929d0e4e1c4c0488e12864f127424b8327129237b41ac838b1b8e24dc1ad839d1c0e0f7c5ff4937864e25246f6838b126e144c24e8499092e2f245e5864507462f445e6851b1511252649b89491b8e135495592a119aa1cbc38b8d71016e026c1e1494987fe0c9a49bce130646327419a8948864f376c49b83231c260c9c4a4ce951b8d251e0128942926f327424e849b005a0c0c391872f128e24dc66a4947893a126c01683030e3e1c4c391872f003a352c6f6894306b2371a4a1c4d505e924de950835f1bd922b639592a0912f3a8491646358a8e412c175855f0d621d9426c85ee8c3b1fdc6fd844e88cf06f48e9432588ce0cc4192446788ce0cb41958e7688cf39d47fe4151a22e1fe208bc15115c6119c57f865b022e251c49b826d1596221444b81b7115a3b845818a4b053e1fe428d861d0e1249742bc90ea8c3b171c456446782a22b8c4568947126e045c136911b159505460a883dd11590546113815124fe22b20a8c9d116062bfc4428897128e24dc0db815115fa292c038858708cd0546442889719ae292a08bc15115fa22b408b8ae30cd6251c49b841f0d062be20a8c11715c605443708b0282a3119c4428897011a251c49b839d15d2175c1d18aff0c9a458208bc885112e251c49b81b712860b3c38686a3022e0544574803f1eae119e1ca8af282a30e7408bc947126e2bf431a8947126e221444b8afd086a2ba40db8943059e1c3439c86a30e0e22b42d1911f022e0e4c579411788c6125c15d8885112e251c49b81b7115a02348b28f57022e1a1491681511606385c83089d108ce2bfc57d861d21b1250e14788ad14960a7c148894316062b5c57e858f0bbe49f48324947983a22b24a2c36f067522b64a2839f115925164a28885045525164a2894718262bf24a3c39d1159))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6440b0812b039e0254010801b019a031c74a836502c500860b083ff02c2008406382cd0ada42041878313074d016603e8161015e023c02c817702d60044422417780fa023c09580af00b220e431940c782ee008202cc0af0042015c02e8059052a093c8ae818906f208e46d980c71abd062624e84990936125c22d8c07072a30e2047c0af011e0204874408f82c2023c0c2c3ff004246b40bbcdb3049e357c063815a811f058404780ae82c7116c9544161800602bc09fc36f1b5101f609f807d02c102561b980ae80fb02bc010856d2102026c066812b235a05ac0b6807d012a04340d3416182c60e740b180af0726058495a416398d60ccc057849702c605845eb416398d60ccc0b1800319ee04fc24e8499030a2f245e28177095a12ac1c64185800633dc057838b19f20dd468788ad1051058e24e849b092e159a0b0c37302ed04fe1938d09064e31ac3228cff066204fc0908ce6827f126c24b83cd087a126424d87430e8e1cf438c83b5096a0bda001c13f05fa0c941a58163015e05841b9835f0005058e09f8dbd06560c04391872f02b5000e38f871302c61c8c397849d0932000c259834282c737a46f084d507be0bc20b0c375015d056e057837506be37049508dac827f0dbc057c16106b60c9c09f8d09015e06240b183310bc904fe0c4813f089a058c19380af02b618a424e8395074606141dd85e5142a2e640fe8c00830b04fc1d18395031206142268161015e056c314849d09322b9c5e48b9b181e06340fec1570662319a0c6c163015e056c63887190eaa126424b847b02de353a0c4c39d027d06160c2835d02c106160b1815b015e009424c84971c0638341a292bf0605058e1938177015d058619380af02c2058c0bbc3e705a5058e0ad816102c64a74398875502ed058e0b08327015e056c24c84971bc233e40b1815908f61d5438c83831bc905de057815b0e5613441938dff03fa34220b0c13f08fe058409f849d093225320b1c327015e0f9c67c4161864e02bc0ad817719f24a74393871319f6342209fc4970932058409f8a3302b61274606839911d201c45594161827e056c24e849702c22ffc1cc8893154505860b18327015e05841e68cfe82c305840b180af02b600840ab83db04a6365a0b0c16302c212141b8835b027e056c0578025093a125c50b8a21147a06141cb8a390a360d3c22883db1bb9058e0b0848506e20d6c09f80af093a125c0b18a17144228f41cb85ab1471058e0108161090a0dc41ad846302b602bc01285790c52189c311849702c64ad46188397185a06240ab85fd0f4e1e2c0c6843b0e5613442a4418d8042094c6c84189864e056c057802519f210ec687416382c2115422b8021090a0dc409f8327015e056c24b81771a1e094c7438163040e36d20b0c161045204fc0ad849d092e0e5c50b839f11a1058609f80af05de00841d9818d21ce0e4c1a6839906fe142c18d835308b206740b0856d0a6e0e442258189080647b42a9866b13ce0ae416341898c4e062424d849716f24a9c4708c3f060a462c582444b8c0e148c22584ca831b0ecc09f815b093a125c50b807111a204ac1d08981031a2f2a1d9c3b3093a125c1cc8a9a876704fc05782ef0042126c24b85f50d2a0e9c1a6837f10022aac285860f08b20b1c2b6860d0b22149c2d1866b07650b1e19380af05de056c6c882c719da136c6cd4695893a125c1c98a9a8c1f0c9c0ad815702ba340a2fac13f015e0bbc314849d092e2a6c55c8a811116439c1a691b906fe144c9384345864e056c68781591c0504fe1938021027e0e5c1a2837102fa17d41a8882a8beb00841a2832706e205f4306828f0a2604fc1cb85790c52189c24c8623092e312462685fb0f4e1e2c2988ab2868b04fc1cb814d015e126424b834506b6121c2488c49189a30942d5c3e7069f0c9c0ad80af004a33e4687851b08a10d1609f8327015e0bbc5db837f07160d141a7856b8c86103a0c2c327015e0f9c687413f892e1274193813f06b602bc5ff818505a70f7c6814185892e12745ff817787ce02ba09fc499092e1274606813f18120c9c05782ef004215e4313818509123054243837f02fa37e40bb8513051e26040e392c5173a0b4c59b40c79d72031a1cfc07115350d562d18e00868b126424d849718120d3461c418d885e4ad2057c0af1a3602bc64083371b7902be1aa83930ad6056c193834506aa0e7c679849d093206140c68623092e303409f85ab11a2121c0be8df902ee0a3c4c081c7173a493438686a3023a02ba2d5c327068a125c2b5849d19e604ac4c0811d190115ae1ce8354873f33cc1ce849d092e0e4c50b802102ae056424e84971b6e36343078c1506e20e7c1d08dc10e822a6a1aac49d0936125c1aa856797be0e545e343bb890604fc0e4817686ab0c9c1a28cf302b60d542b38db702b20eea2b3c49d0932159c1ca847f1791159e1aa849700420d141938cf302b628340ab82531b190d569518327093a12641aa81c902ee04fc2b34355864e2edc010849d0932125c5f38bcb0ad604fc2d583548acf0e545e44345864e0dac1a2802104a605f2228d29d0d2a34921a2c15b00420dac1a283bb02b2055c1298d9a8777127424b83bb073a0e4c50b434588a20d6467c929d0e5a1c841a2847987fe33da228cc6b06d60d6464583e312910eee24e8497140a) (ReplayFast.packedGroup 6 0x13c0eb802b048902f600180231ac21e5c00780bd017e282c7268f371f160554022403b8006008c2d686990d361aac38e80e3017e282c01d82331f0901561b88090805f02441b880911d560db475f81db1d9a135c76383eb06ba3b0c01780550e321e141258eb31d7e3b3426b8e2d23c5015675f8cfd05e100be28080551d8e3b3475f8caf00063a34389871d0e321c9c3c283491a66111476291d11d6602fc01781a883b70db475f83711d8e095c00183ed1c42095c70e83330f050246064809104a6091c12887e11c410246064809104a61fa2048c09103b6387a048c0c9048e135c01282df03c6081471f8f5d03b2157c7b480910e261e6c26e8a770a2e1d920f1cf8d0abe3dac0eb8e6109ae009417782df1fa635ac3cd871b09ba07a43b2871305e9076e064825306b2091c128879b0fd2000c0ea81db1d9638847648ec31d563acc93184d3003e0b8c02a80bf03c5076e0ea802303b608147b48e3f1eba3d9405f855f05c609e20edc1d51cc23f4c7b58f8d1f8e133c05f81da8767195c3298a82875f19443d591d882f307242468178871b073479c838c873f2fe45f88a1119ae2fd21c6c6cb163a031213cc01d099a09e20d1c1a324b106260c486e504250e2e303860d07260d741ca838b071a14dc1c8819505b90e3629185890ada1024062438b86ba3ba2181c3311a6245c41814385a2ce442a1c1c74d0f9627f21bccfab04023d8a17dcc270266330a130c08d03fb2f641cd8c0083df267420d89aa83d726b45fa803f11e9068e4608b54825b142c3038385089503be57a925c818729a46d8407f8046007c711405b87060de202bc07f00b6015c35440a79a5619e4394403da07604b43c9919e805b398c74a8003023a0ce47e2802d06d63f441f18323003e299434786ab01c2068c05f8fb5048e00ea001c03d00060dac782400380063c3c1b8803c8007000c74483730079000e7188f0d004a135416f8ce3066a0244389871d20761a4c1c680a7014a3bcc0ea84dd14ee00ac6898d790ab6011c07b8599041e000c0f28cf1209e3c2437186e7009e1bd40c2867301860982001cf0d066a3bcc26e855b01221c4c81d8d130b32009453b85450a8e075426a838d014e1c5c3be871d0d364124033851305be00f42318ce31df603bc27e804d03de2044072800303f900f617d8e8907163c3c01e8f03040e07aa01ec38b1e1e0bec744803d1e0a009478683b512861c543b884d5051e3bcc26e83af09e50e2e786835d1e1238c428982fb1d1200f47828f0b19c60ed4779825f809e024438e869b02aa1c4c393903b09a2009426e802b14ee353468989970ab6104432980a501ee166429782c7106a13fc1a4403d86da0bec7448f0b19c63c3c78684cd1c620e2c10282071e0600f41238ef30be23bfc0ea84dd0056157c1ac8f0905c6013c27d86c30ece1d9412f873320821de46a59293132e14744ca84490a5e151c0b5c6e902d50e2e1c58f0f1e1a38c40f5825307863c2c27d8e950f4a0ce43bd8f070ee234320f5c2fb03d50e2e1ac8f0883d7143c0f542fb9e160dbc78282fb06ea3c3c191835f1e123c3427d839f22be250c68587150ee20e2c1e183df07650bee1ba82fa876b0cd4718439f8be217dc01e42fb9e1a3c2c1b78f0507be3c3c26a833105e21c5c3be839f07660d7c1298f0905f63c0a1d9cf0f06de3c1426a82f1016e1c4c81d8253049a3c0c77982031c6235e477d820f0b950e7e1e185c7240d0e366a68ef287173c341ea8ef2860b39ec1828c82870746dc1398b1886f3483c5ac4305853e0a441398b86811f0c14291808f06cb163c83643058922023c0d5c58f0129023e24881ab091e0adc1828cbd108e023c6054305a2a60c141fd41ab994e123c0d59023016106ae653848f1aae329c247837704c60b0c66c842b08520de442c8543056e0d942488393203a26140d58bd32126333c8cc846500ce268c80f8a1a86f3123c5fd4365806209a21a7c13103ce37aa1a5c51b10010d161b886168687195c2334327864e0ccc1988e82864f402419b8e7886270adc0d541f7842e07da0d5c4910356093c0be41ab86be020424491530b1e123c84591d12072098a018c3050c1a182c1ba817d203e06ac30686050c0e182c2b690810b4a4a4401841ab860a183430583750356163c80f848f081a03120d5c60d0c0a181c18283fd074206ac1bd822a8357181430383050356163442043058b1e148c321848f04c61834305908a86033a840d542f7843242ea001c0030c690116001804485a7000c2f742cd800625ca163c00322ad0a560018ac68473000c35d41fd800641d20c7c00322b5063600186bc8313000c36041858006063a0bbc0030d0905b600186be82d7000c315416380061db20b0c0030ed5056e0018768827f1a0c69640c78b1a14da057c2b72115025632f89c8811f17741a9407d9a4e061c661405980422fcc506847717ad0086815898d17b9000e03e802100060f9c01380af0936125c0478333023a10f43a3871905ee135402c408f992201f6010807d023a047c63c407d8042000c1f380270936125c1989231060501661ba8e0c8007000c057813f07fe32041ff8dbd07fe0cdc0ad8021023a126c24b87310e8e11042df8d728043000c03e802108f233ca010c07d015e01640b6802121d204ac04d4021815e05b40b08185015e)) (q (ReplayFast.packedGroup 6 0x1a7401d878116e50bee097826106a6288c22488db045a01c40d887f90e1a1a8c1ca8301015909861a98a23045a112446d82ed185904be61983531446112446d822d00e206c461a82610d0e2ea414e8657249a1c3435b86a305f630b420d9165184e300464c812f02be035c82c42fb85f6423a130cc351866263c6a482610dc22ea2130c3531446112446d822d00e206c414e8657249a1c3435180ad0872098217dc3531446112446d846309020bea20dcc2d0ebe0d4c20d8a2286a711441a98bd9086a30b43ef843918650d4e1a98451a36a263a1a9c353073a30b21a9c353094e04446a4840513310d4e2538111086e30cc1a98998824b03b4228812485c7112446d866b24fe0b74511822d051e0a943cf82e316e5115615186871869059622488db0362059435a9031227e017a228c08113691126095898f07422f641d284351859111e14f911e86a746d44c78f17186a171c5d483531c2a047c1168e97258a0a7c12782c886a7171c78b8a37185a30d47ea8c27090e0d4458f883720c20d4a054cba901520e54180444188722eaa1ead239100109f61ea921f088e44ba0f7c4a103de09f4286443d81b60b2221dd1b90fb645d21fac65f100903061fa80c11dad10be7be82b887eb030437740058d5e0f9c0024275865a12f41fa403d84b600f413a416788ee01c40b342ed88ea0bb220dc1b308d23392139c2731731105e46e886304e622ea161d1bb020a01ec6bb4105858604ac4538105039e46d44ef41cf837a01c4659829d0e1a1adc35180ad030e057c06b8128820b0414161812b114e2cec5d591bb0836277c66b8bad082e073a20dd1b50585105e1c98b99081601c44fc8415856e1244845440b8b7e1ffa0e7c1051dce2cea082c2c3039e200c5d5865323760b0c09588a7175a146c082840b167646d41ca89df0de22e62205d1bb058604ac4538cd7236a27e2082d1bb175a2eac161812b114e14b45cc83951676335c4fc88ab020a10745d144099502328c55e43ff94ba3dd454e43fd882e28ec2098a2e87f73b341038fb487bf31ec6364329914646b412c42f785562b1211dc48721cd08b611d822d155a2a942098ab884772a941168aad073a1054548422d84762ae41168c93124d08ee11d8aa5065248b417b43298b460bda11dcac1047611c4552423b954a0bdc11d84051506262488f42f788522afa11dc22d079a249a116caa5045a10ac55c422d954a08b43ef83fa845b20041ef8ac1045a2a0c11d8a6304da1f4455c8aa5085e0e74548423b87be2b04400822d1506328c38487950e0e1bec38686b7154a375411d422d85ee0f7c56088010d960a3c1528a7302620ca4531822d0e021adc2a88aa48653200417b86cb054a29cc09883df1582174414781af06522afc49b8aa5044a15e412a80db0aa2416c4468de700061ac412d8621043a3d6426f8a50845b08b474b43df87be0bdc2c7893687f710c455f43df957e0ca62188aa485ef2ae42158aa4847720045608477150619444c481b314e60ae42e882eb195a17f406b85a0845b08b411d8cad14e50b6616c822a819f0dc47b740cb935a032c494405f843a045a02ad0190a61004e0e8866f11aa04a40e8866f11aa074433784af0dc2123436582a5073a074433784af0d96094c2e3847f072a3dfc33781d1044e1b2c10e839d2302094c02f8225095e479c76c8055019e240478f83290b4e49dc2a08013164617ac28140cf9c3a0f7c1028e3680bf017c17b8b31019e0c943d78fcc87bf171c4df84a50ae210e479643d59946360487643cd81da4b021dec0ed0f710eee10082070ac50ed62188116875f25141d3439f83ca459a1bcc36b0675058e3ca8162869f07040df88be80a73a7c0298eb48503081c14041f79d2a0f2a086c10d22f5017e02f81f6862700c4189433585c20ef203cc20300f10cae0a4846086070a3c79542d38a8e0b4a121c5e304850c060468c0085f308ec13242f5873e2332178d07324b90bb66ef919d030e34f43ad41b5854606d423a851b10a218947044181a25e060440742e380761a7213cc57d075d097e6c08ca283d314bc0dc82ed0f921c34195880a83c7047400141db87ce000a0ebc91f12c60a7c148829d132625545e9890483531344181415588e2447a0a7c59b210903760e4848d20f102f60de81b712d1024681490e11a6d01ce25f843e80db197c18040458cbe3a846e6403b9eb21bec1a7402fa5820312000c00104a6000412b800301220db402a802f06ba144c03681a90a1e0de41f6803b1ec2075c0268a67008a02fc1268f82808b0b7c011867b0cfa19cc34b86ab0e2601cc06e803f105d00ee03682011eca00ec1008d3f017a3da2000c09106da00bc0008379005e0244000806d003a01540d48f350aae0d74289804507d6000c1258155007607642af814e8353102c7d7414f89ae0b7c17c87130e321e142c285ed0a4e13e43b284dd1e410116000802f008a01b671f82011ca501160008f3500aa035c28784d70fa900ee79982011e790006048836d00aa00bc12880030b5a008c01d8159029e01b40a98fbd1ece39747e881d71d1a1c4c38e86af000208b473f80451e81000616f8003141619cc08e800082ab35647268f871f123e2c79b80bd866a097a01dc02f01220944001802306da01542d6835d048e00ec05e8e551f723d8c79f8f8505c6) (ReplayFast.packedGroup 6 0x146c70740b7838a02dc0c1812b0902023c114837109360e641d08513044a087c0f7818b045a08d421a82111ded08d61d2812b0452115425284568317087c0f7812b0902023c11481830a4e0d441d28225038a02dc1b8849b03160e64289823508aa06e425280ef20522c345bf82e5189108d610f81ef025612040478183038a02dc1b8849b093d07be0e280b7030604ac240808f06e2126c2898225092e127424c84588307060c0958481011e08d41d08a87073208941d282291c1e07bc55a8c3b0a3609ec1004235830608940958481011e0e9411483a10732383c0f78ab51876146c100842b008908461d2812b07420e6418c8fe4840304ac22d91b0831720b422a86510cb631520c1c4a108c6062c0c181bb085608a402290d51109062e10f84a108c6060c112812b0902023c1d28229031611541558201024239c2100c3a5044a128423182290306062c0958481011e115405b81c5055604f48d982010b9a092c1444201844a0e94114812b0902023c5de845515ca2ee454087ad0f121e5405b82ab174e0bdc59287871eb214bc160864d0e060b1c2fc825d0af208440f28201050e08d20c5c2250256120404783a5037209b40c584a509560a7c17b8b4a89570bdc8d8418b844a04ac240808f074a12ac0c5881905e22c420c5c12b011e08a45a38b0d18aa0bdc328913116fe18940c544a18902060c095808f038a02dc24d84a1044a087c1d2822908aa12940dc83a5045212ac2568b0d18aa2dfc0fa81e710e112b61d2839901dd12ae1d28229045a206452744a5a37a0a7c816445588aa2ee2250c1c5016e126c0c1812b0902023c10f849f885608a421a83a11f99060e05b82250256120404781c5092e060c231849b093a087c24c4183843e04ac240808f044a02dc24b84a508b20e94114849f12d224c44b6852f0f5a21443c381831aae3d6483084a0893f04ac114849e894b04ac240808f044a02dc24b83a50452269c4d58967093a087c14f893b05e214bc3d68183156e1e1c2e68f59094343d48d7449f8382447c14f89af21aa250222cc225025608a44ae911f043e11644b4449d874a04ac11489a71356259c4ab821f222a24ea24dc2ab20f112660958481011e08a424c89af08e2011224cc12b038a12040478225016e125c24c849b126225b467784c712a1126e09581c110321fac1cc893489330a3c83c895c892f07141d2812b045208b448c8925043e0704489852f1032432c14792011cf5120624083a5025602dc00083a11c1d120610f80b7038a120424f8d95194912061d2812b17f611ee12985c682df398472a816f1c4111e614890ae847b095c11e44619822146c60a445b82562d1c28d906683df04ac1148e0f225a07ba22cc93112da33bc4a8445788aa03bc0dc8e8481df2064077445595022ef45728cef16ad06860d090b9216d0ece32d83b31509114e076808e80bf089402f4451a35a4a9459043f187e2114a224d0d90e6e421220dc493103d04b613689e4818f031c096838a86a704ac50888cd172a2fd40e78a928153197c05443018ab219c217dc93910d90b8e63785910ad21032166c5dd256d0b164b68919036a23fa13dc42700890986238896284630ff413d41fd9ef62a1202ec05d010907464c280db143105be0b78e3e82cb394c0ac8251000504be4de83cb019a363a036c23109bd017e02f812f02ca07f451081d1008a01b4618808b0a5e461c55141fd83a201140978c1d02ca07f4202805f0cd604fc045852f0cb20b2c4b18cd7250a0f640d08513083e2db42c789b683fb101450e41d1910e059443c812f11b201b446f81b5008905c615485df0b1e3184067c3710d9901b6159858f1992440c067806c82cb04bc60e8165008a401415382b50596258c335821d080a045c20f813f034233bc5b64165825e0114551866b043a130c653811716e233bc618412f8fbe1b8402286cb054a059446f8887025e22c20b2c1650d960a3c15286e103a207f45548b7717ba01c4098839b089a3014231817083fb07441658c1d12c605940d786cb054a01140fe80710b0e09845ae839b16cd09860228165059630744b181af03fa146c3268d5121fd07f61ce8a8a83a30b2c60e896302ca06bc36582a50dc2011401f839503fa19340e88a97011a0b120fecaa916ee0f6402f41d18c9a01c428d914100bd059636582a50dc20114513880113d604be677805e815313d42e2910300da426a022c045073a02a45b981d1175205944c7812f008a19a41a98a230892236c1168bd9007e07f461a8651191907f62c785df055a0d1463040a9845a07440b2898f025e011405483dd186907460b2898f008a04bc11683531446112446d81d10d961b8410e82a5186a045c5b9808b05c61bfc01f81fc82cb04bc02283531446112446d822d00e22024231826117521e0422a8b7302620592130c045025e2024231822d06a6288c22488db00fa19443de8c34808b098461a83531446112446d822d00e230b41668ba9028a309c097858f008a48b2166c21d04c230d409784050d0e263c60f80f906a6288c22488db045a01c40d88117059a04c40998b73184e235c154910c8153112446d8ba90ff21c3435186b706a6288c03882a3036204c40af80a9072a044c33f8c00825f0d4c511822d025e0a8c22488db00e206c413082fb1752087408b808b227e))) (q (q (ReplayFast.packedGroup 6 0x2342ff90a902cd03c65078be902662f340c68977025a03c45c9874f0d72154413ac28f0d950636507846f02662f342f6812b119602340c685ff12c906361478b1d174903c65078be9243e0ea42e78bcd008a213c5f080f1054608b2078c1af0b9e04cc2a886b30d6e1ea43f38bf5074a1b446a188cb165e03c404682bf031904b650781af08de04cc32882a11946024c38688cb0d4602343a48f5702261322051c0a3022230a43ef81ea823f155c1ca87b6810b04b45014051820e006a024c20312dd009e28985790be2077c51340059f62021402482c900a23f7c013800507ce1d8438e86af0f6a3fb408f80e1017e3e5c2ba80b919ea41ec1f9918307f1021602482c9000a01447ef802707ce1d8438e86af023e038405f824d1f2d00160288fdf00920b2408f8ff706e20dd47f88a1f000a1c748c182f280a339bc02481290592046c1b782c906d63fc450f817d0da901260498e6f01363b4c00e80491fee3d3401580851fd2013c028812104f60c8c19c80471fce1a2427082750e3e1c9c1838fed25260fcc22291fc84f73a54028c0491fee39bc7a6802b00a1021673780491fee3d34015835900a33f7c0908e5080930db47ef8e6f0126026c769801d0496095c7cb8ff9009215e467a83e500a2478a024c4d709a63f7c1b68ff6801f003c0248ea5010909766c782c2846b369c87792368387070c507823517de447c231847517ee02a62c780a883872fbc07681c31d222f842098044846b0a741164221812622da0c4c2c10311042e00d824b021502be05782208453092c21f42018036091c08540af815e08040878d6e8403428c12584ba820702bc08784a720d602bc100810321460be4455835322ea09341238cf4844302bc08780c4843f10a408b42018402087c114822115d62bba114c21f07460884576421f84520e8c26082350116080410f80af0206097469388ab1422282420e8a0c84bb2e545c6841d172108d61d1820113c508a61d1820104521a4210fc3a320d608060578397187502be100856f015e46d436240af846a15bc09588a50402097410f848b040215bc10f80af0d8a04ac452827b072a16d41d1808d051109ee100856f043e02bc36282350256229412ec4c104f508d610f82010ade118c11a80af0d8908d6100856f0256229411a808b04ba08848c981cf14b508d614682350cc10a36100856f025622941d18289a26e349c52d421f8402400c10f86c5051211dc1614289a00615bc09588a50402087c362865104f701f452d425d95922bba112c395179d084632881bd20521c3439c86a30a5a46643f88f57089e319c03785190f6508061088ae104ba15bc09588a5044a400c10f81e913ea09ec5c88b9514b6080413ec587072a2e2213dc1b514f108962b791b5044909761108b92844b15bc095821115c2088412e827b17120e54112427b97262e542b7812b114a102c8618b9084bb340453c4211843e15bc09588a501162e544fa8a5b040208442608661206608d623982c2842308441d18b92843f46d42b742118ade46d453c89f50ade04ac45281e9172a080410890030b0e335c5c48395172108462b7812b114a022c2978b950ca608445a889f50bbe0ab410f82259dce198210fc663091618642899284842327d42b7812b114a0f6452d42019a0201c43b941ef8aae18341909105051907a60d881bd13e907160de87f921ba3d5a07ac3e5088503ce07980f50d01061609881848317043c1e2919720f5060e6f782e682d3251c3ab8e2081270e8409583a501263362077d2470a9502de0008da281270f74112818b074a08a40498c55016e04ac8a3822d17720e6460881f50e0e3d6407781e5132a05a2077c3a5016e04ac8a3818303161f1c0498229045a315451c8bb903ea1c34382827d18921c1c37d80ef16fe47340b4c21f161903be217916881270e641d083a5016e062c3e381830256451c38180ef13fa2ef45c88b9d12ce1934296854d0f1e1e4439c821f046a2b94049914f18b60bfc19e82fd175e3754592829502662ecc872837102d103be1d2821f01dd062e0c180b702560e948a3818b038a0e841cc81ef03d2200414f87eb120610d450241ef83de08044218435167d08063f58987086a2f420f7c92b086a2a520f4c47505420bc20e2c12b058a0e840e281e9036a10d45cb41e9886a29e20e2c43513e9062e05b81ef045202dc0c54183816e08a40f4818303de062e100818b07422fda0c5c229045a062c1d081c4840308a41d08b9283df07bc21a818a83df04ac1148435135d060e0f7832302560e940c141ef83d202dc100880107422cfc0f7910f14f1080628d83a103df07a405b83a5167e2e5c02c911e83d30e941d081ef03d244a454741e983de08a41d28399074202dc3e3821f0e0607a418c820108c2146c51e8b11177a32cc3868c1b0e720ae417f8dd5188508063e38801149e102454d870d0e72306c17f82b91baa2aaa0f4c1ef074a0e6410f812b040208445278a81124a07a454d4211874a08040f782290732087c09584610a362c444d581e9177907be11483a507320e8410f80b7045a2c3462a8a3918222ee45f78ca30dfe1c343838b7f0e723d648a782ff132a0cf461f81e5040a37543e98201189243941b98000838b0a7c88f843508ea283a0c5c3a5025608a432a890d134e443c4b44183956a) (ReplayFast.packedGroup 6 0x274286403180620e4c0188143018905165ed80b3065d050e291838b20d900c62ab80310b1a142c225836d06760e9a018c523028a3a8c0a1880700620dc41b280c706da0dd409491fd07960b0c5578231074a01c4763832f0e950516291836504c500c61b8852302860d942ab908b006209a483541438aae0a3c15982b7112e047c0fe822d0286031c2ab819d20521c343af820d028a155c1398a3e841b40a4386875f018e155c0a28a38823f12ec08f41fd851e0acc15b889703fa031c10682c5059a10bc4fb8b9b08d23d52166c0c70a2614b44fd90ca858b144c5dd89fd173a0b14329852d011a4612106c28f05660adc44b81fd0a26196c870870b0f160b348e482b7051e144c50b844500e20832166c5130fd60ee41d281cf046107f606385570a26200429b83b303fa4974870852d0e1a2a643eb8a9a83fb07f45404273883a28b20a2c14504e634ec1d0414580e2349c0468c0f028a30420cec6570cba314a0a1cbbf177210745d840c786e2031c0a182cd0a46155c1ae83630dbe06440ce907d0ab6142474d905104d1050e1ae831b0c1a148c1b1906d20a2098a063c37102860e0c18d85570bba199430b80c706810e0e0a182b306370dc4166c5571a3e159428285071b7d050e1b8831b0aae08ac1ae82cd06c61b7c0cd819d028600d401c431b8aae347c376850d0a4e0674283831a823f1d3408f83828b57017c53e45a78aae07e2021c603032a010a2d2c5bf0009168616d82688b37155c1d34589871a33622c2c66b0aa515fe29d83a687db2bc45768a4907da335c4e7436786ce35ea142c2850a1915c63dc808e865f0cbc716456f9c8216fc2de901287a30f4402f45698f62061c819438b8aae1624302844b0715159e29e85c2812714fc05080928ab30c3c81c8c21003505d60ba800282db0b04045816c85cf1564255411f837a0b9a049c093023d003e049800e8ab7024c3544235812608d2063c093018d0bee04982fa8ab3024c6e442f581260bd202ec09300b9105e0498416869f024c1a743af81260eba059c09301650b6604982d88aa3024c760454f812621da1c1c0930705152604985b6814f024c053438b81260e2a0f5c09303d5150604987b68a6f024c2e0452181261be228ec0930f9d145e04986468083024c020450d81262bda280c09321a10d0604983408233024c08c44ff8126212227cc0931c8909a6049826889eb024c75644e1812634aa26fc0931a01136e049888289b3024c7e744c9812641ba263c093246d1306049887e897b024c64444bb81261f2a25cc0930a9d12de04986f6896b024c42c44b381261f32256c09320d108ae049822a874f024c1d341d38126074a255c09310c51296049886a8943024c448449f8126222a24ec09310a9126e049888e8933024c4594497812622ba240c09310b51186049887288b7024c44044598126228222bc0931135115604988d2888b024c468444381262182217c0931171102e049886e8813024c47844018126230a1fcc093119d0fce049885e87df024c46343ed812622521f3c09311910f5e04988e0878b024c46f43a9812623721d2c0930c790e8e04988e28743024c4774399812622a21cbc09311990d4e04988988693024c42b43218126227a18ac09311110c4e0498868860f024c43242ff812621b217cc09311ed0bce049885285e3024c43e42e7812621ea172c09311e90b4e049889c858f024c42e42c5812622f2157c093117d0a3604988f28513024c4734273812623aa12dc09310cd07a641990d683670c5400d418b854e406c2614185980609cc4be413b857a061204dd0251519010e1b8813a804f06cc732802706da39c2013c04304ae009a021ce53000a16fc0f48e6d0a2639cc0ef85c70fdd009e0f48e6d01360b240be90a1008639cc1f780268087026c71181b31cca0d6473481e91cda0b240218e6b1c7a42840be8e53049a15b4727818b0252096c1ef88fc83d306cc1b58e648387013c692814d09f61c4c38b87270efa0d2466f8445080106ce72980050136388c01283d71c7906a628d80a281370014729809301360b241b9836f1cda39941f691cb035238f2051c07b014503d626682ef2306251c38a877101ea394c6988e3c81eb0bbc8c181110252251c38a87710e321d1c3c2871d0d3600942668411001600ac79e8d23097216fc62e9295096e13640d991451a1603d412b8f508367146c12b8b6f1ea103d61f280f50afe0b4c3ac8812805f03b4017418d88523452096c1b703d246d44af412b9dce2e42093c58f1b9903c62398116814703c4093812d141e49fc4bb8b93045a06345fb812b074a0e544658bcd01460712096c22d031a2fdc0788977025601140a6812c831b04ac24580a9024d03c60958127236a2024022818d17ee0e5423f80f0831b04ac3de812682572fbc022828d17de01140958f5308262f82095c12703862e4a093c04517ea0a241578127015e2fd41628a0f024e2e4c290870d0d4604ac46581b3072a2f3404685ff0159049e5fa8045055e049c3708bf6824f0b145078bf5008a192c2be8477058e06343658977051e04ac46581b10bfe049c1528b62858f2fd41578044858b46d414442af88522fba146c42b12ed0a266e1897684f73a4c763811b1c5106be5e982af0626077a0c6c045141e2a44096c2a3035e0e941ca88cb179a)) (q (ReplayFast.packedGroup 6 0x4540c4899680c338ec72f84dd0e2a1dc472a84d5066213c2024c0d703b63952019ce550092035c0ed80491caa388471f820509fa00cc72f804d09aa144c638851f0da605bc6c587130e2e151c0ab815302b241243be81ed01ca022c2e886c88093000c01982571cc500ce71d8e211c7e013427e8e55004a135416f803300c23a34013871303ba07f2019ce3f0006092c1288e4d0092009a011ce21099a07e400180231d2a0dac19c83591cba395c72c815907c60b84019804f041a398c12680b91c99083672e81590046144c80b8677134a009c0fec2471c9907e626e84cd06d607542898e9504960ce41ac8e4d1cae396417084fb04ae09442ea8e63004e157c1038ea6813f0dac0fc809f04ae000c0be828083f3027c28981df0baa171c19b8207152a2b0c554839d08522af204fc36b03f2144c12b85c703be175467a809f186d07e67d7817d0a1e000c09483df0da907de03880ac81b303641fb40f3852a05dc68980f30d9d04d6015807989fa013400e804707ee1a2434690490eca01e409a9132812b00c404a41ef8b1e197c6b241d9808a258c915897c835f163c32f83f522060d120c8d07d209e06448b541a380e219642b4419da166104c215890680bf089c02f40c5818a46920a3ce2f20c505162a183b280cb155c032414380623322097d09f0029033e06789b6825b06f40964109818a1602073c5572131035606281ae81a7155c88240cd9db20052062c48f002901d61508074817307641224093847e10fa01dc297007501960fc801480c3081c1f8403d81da26d2018c39d0029005e506807107cd005600a8031002e155c37685270a0e0dd41c7403186ea005c032801501260c3c018873f02523fec1ae8ce8806300c401e91ad002a155c6a18d49002e155c1b6852706e24ab400b8557002a350c8f680310796067201ec01700ca155c00a803d1a8647b4049830f212a00c4293850700c20114715841a80c3019400b85570a4e141c00a8d4323da024c1879095006238ac249881f033900f604980170aae019468f8031002a100c2a980cd0ce2171c01e806103dd00f600b855700ca005404984030aa619c42d986ed2132145c1158d1f212a00c472582870526031401383df118a02e41df8559067e3e547a5803d1f5d03362ab80cd080a1682066c5571a3e16142c84093a242019600b80150aae019493c840f0c5e18fc251859b0a82024c0ca822b11aa00c41b8836d06ea0c946c7814480cb005c00a80cd05c6005408780cd002e155c68f91050dda3a5429380d3081a18bc03280d504a21ebc1b88557008a00c400b92ad0339035600b85570a4e141c37e803105ba03540c887af06ce117c0fe406580ca08aa06ac0170aae149c28386fd220a00c400a82dd1ea60644228845f03ed034e0188017002a155c20185530ce23d4c16d8328819b171c00a85a3002e162c2e4866b0aae1bb488284b900cb0e1428640619b3a0ae2018c557006208ac158837b0c5a18bc0e380171a3e0054030836906fa020411a8fbb106e3622030c0170aae347c018822b05620dec31781c7002a0dc47dd901f101a3622018c37100620dd43fd80170e7e155c68f90e300c237d4134927f0a1901862ab82b104a20a12018c0170e7e459c2cd40178aae005c31c8015107a25d42bf40178a4600543218557006208ac032810f06e2035432f8609002e0e4c134908b025242d48c884cb061e090c47c8061019a0db42b940cd80620054291810f0c86155c115806501aa197c304801707260dc4134908b23220c3c09490b50996090c47c8061212e10a48dc409f9f6a0f847d740618aae144c16181a309f23af467a8548802f005c06a8523002a190c2ab803104560194030809f0996092c6f8409f802a155c2bf4061802e035406686090c62005429180310aae08ac125872901a6018404f83a680c3155c018822b019a005412588f91d2a182432f801b0486018408480e719b10426304865f0a4600543218557006208ac032810f06e204242b988750605042616181450346356a069c4cb211233145a28317028e41dc1b1401781aa182429180150c86155c018822b00ca043c12c801701a6392c2ba8b45062e20fa069c523002a190c2ab80310456019482e89ba802f148c00a8643002e034c81c40d58aae00c41158523002a140c1b8864300ca185c15b82ad0aae00c411582190a7e148c00a864300ca043c1b8836d06ea492c063c2510aae144c6c7825d000213e2032c6070c0a19042844031856641f40ca8557112e1a1c3328371002a00c4596866704d2150418883a6806300542918643056641f40c8835d06c6225c2c686870c0a112c08440158286005493f837106ea1fec13140158aae00c4882852700ca050c68f80c701aa095c1b683710e2200541e483d1159d03561b683710aae00c468f80c7025e07f2032c20d049a00c42ab825304ae149c28386fd0dda050c0638acf0cd649fc16e84930322064c0ca80d500720dd4032420d8286083415881c706ea0dc40bd420da242155c1d380310aae149c2838d1f0dfa031c1c983711c4e07de0fb81fd808a06762e3833f0ade289461b83a9154e335c61741438aae08ac0a185c70062155c68f80c7078221043768257049a28aa0a1c0310aae19c468f91050e7e06742d88107028506762ab85528287155c68f80c58aae) (ReplayFast.packedGroup 6 0x7446014135891e0a3c370839d072a1f8c1ea813705de02cc09a413784a637f2056c78d087210b44be405b851e010441180b1096a065c156852d2456023428e805b015a24b409b41f786663efa0a4c61316560f4a09bc2af150a01c402a8bb5026e08c42368f5512ca2eec0468395173d01560a48bc3055e01545dd81f714020bb454241f782922f0c157823100aa2eec5d58471210a1d743c581f70a5a0d120fbc05517760abc118814917862eac23890850eb61e542438b9f21ce2d6430f8a84829301545dd834f055e08c424281491402448c2448b9f067a023486c873b0d4a02b403387fb1aad052602a8bbb055e08c41a3823100aa2eec1578149150a420c0fb8f54868f0d8c64c833d173e11240fbc4731755015611882af072a2e7c046852d03ee2f0c1a3896b073a2e541578231150a01542eb434784620e545cf852d055e46d450081f7178602348c38a8483ef07dc5ac848f140204c415781b10cc60e545cf808d08fe420c5428071015a1a7c359815f211a414a0fbc2af046217a40a4839508fe2e7c22f808d067a436439d86a5068e123c5008a85036207da1a3c231072a2e7c15781490bd211fc22f833d21b21cd43c3852d17860d162988a8486832ca44a78b4e86630564038820c8353000c2de83c282db0d7c15b835b018904d6022807d08022f1437091991715049606e807101e5008e018802281e7244428d822681bb102c28d82c480fb06a401040499326146c022403381620ddc4118f550969008605183f900422fcc019897b236a284c0248b970cb60374404846300f9037602480af00922e5c0108bf3006625ec8da8a1307f2028c06e8bf9197228dc1ca8b3317ca2f4407e838681bb00845f9803312f62f74649926e809300845f9803312f646d450983f901462a5410e8af10f020f645b240338066044402491bf17ba043c20c8be4806700cc024c21d00922bc2019cb9700422fcc1fc80a3152a00cc5098b3900e204d2019ca9501e60fe40518b970fee1c2c3c5865b036e00cc0b68bd1011a4724233820701ba0cc2079c3f9172e06dc0108bf3051e03cc155803306620234092433196ca2a541fc80a30fee1c1c32d82bb00422fcc0bb813717da440431691f1221241dc033800081e7284c1fc80a3172e1fdc38686b7036e2a540388331030e013c07943318146196c69383f882db00841ca8bf281bb00845f980dd00422fcc05183f900ce04d68cc8125872a2f42024c02117e60fe404586cb152a0a94158804881f7083c115408780d6021c2334021804228a2079ca13167e057a03ec07d152901e62318124804301e407980fb004103ce03c8463094e1fec02c407987f206fc05190470eba40c43ad86b3236a04a450980d71d522a52026c135042900a632c8d3b0eba1e2c81887590df63d643b1813308d206fc160852f011605b410a904f21ee2df48f0922500521374026806f099a03cc03c43298852100203dc07b0b55076603d81d8863701ec2ad42f580f60bd2022c07b00890c5e03d83ae85b301ec16c40cb80f6032a116c07b0459024603d8090817b01ec05e405780f6015a0f5c07b03d50c0e03d850c85df01ec28042e580f63cb2171c07b0c9d0b8603d85e6816301ec05842df80f63522169c07b133108ae03d822a859b01ec1d342c580f6129215ec07b12b10a5603d8b84850f01ec49e428580f6305a139c07b130509a603d89ac848b01ec51c424380f6269a11fc07b160d08de03d83a2846b01ec1d0423380f627fa118c07b177d089e03d890c843701ec589420d80f60b92102c07b05a507f603d8ada83f301ec62241dd80f62c320edc07b13a9075603d89a0831f01ec627418980f6314a0b7c07b12d1059603d8a2c82bb01ec520415980f628fa0abc07b135d054e03d8bc0822b01ec62340f980f62c5207bc07b18b1039e5618d1705f1039619b84dd005615dc27940e39076099205cd0550b22093485540958bc211741b0842280ef163c04a406188a615c2027c11d0015012e2dc8ede809306dc5098b6500e20af4098818f006703e407b8be5021e2cca011c36d06ea171c06680150aae0e5439f80e7000208ac06680af01a60c94885821a801f047c8da81188017002c72a800f06da3982007c00b1caa003c0058e5500ce397c0118e3a801f0dbc710400b801639841b88e5d0066398c0058e61001e0dd471082330e3a1a6c1ae8e59009e00941f584d70e7e38fc000834702ca14ca007c0331cc639741f5800b1cc2005425385ed0092388411987190eaa11f46ba815d001e000a019c03304ae076a019c0331cba002c1b88e60806700cc024c00b06ea3982019ce5f09a2388467087190eaa1c7434d800b1cc200542538257000635d40ac85ed0e7e38fc0008810801f0944013400b85de38ec72f84dd03aa395426a82df001623e48af835f1cb213ec0ed87610e261c7482487650d5e00cc731855f0aba393472d87610e3a1abc38987270006003c6b49292806723e40018253049a009c72680bf09da038c71f814d1381002e71d8e5f09ba075472a84d505be388400580490006095c1258e631c9a0fac2af8e5d04a2009c10385f31d4e13ec1ad8e58801739547108c710e3a1a6c35787132076397c71d80250066079426e80610a8a16542dc8e6304ae000c1298027040e055c11b849500ee002c043804b036e)))) (q (q (q (ReplayFast.packedGroup 6 0x16c17280430a620e544e240438f1e1e243ca804319de187c23b89d6808727c424c807108ee3c0201ac05b01ee1e0409b40118086004c115804300b60084069828f167e0a7c5358f9103922e542d788ed146e19a442084bf0fb2344401a801104ae00340ff40d38086016c03e802301a6009c0028f4f0106134474a8fe081a7028c021805b00fa11ec1cb8b950fe20892021c04307ba00f2066d1670599020e115820f09ba174a02cc0df21c9010e5ed805900862fc41cb81bf01461964842914915de08745ca81030ac101665f88397037e207440d80a300fa008423887f510a2060c2958529099e15ec8bc404397e211942398beb1422177464382cc807b0b34021822b22ce079401e80a30042193403e8b9107ce0a7c438924c807b010c115916703ca016429f8021019a0a3c5358f91053e13bc476803d0a76020a066c0a30042193403e820b0dba1b6c3d3870b0f120b542a6854b0c4a1f942bc85b90b8e2e5202cc02100fa028c08f8b3f04161b7438581f513ea06d45c840438086016406680d28087033403e821d0042028c06983ed00861eb405e87870f123d6436d813d092645a40f2904f0a9e082a09ec07d0146008c7f98eeb0a9e0eec00b40d3a00a1622066c47b05b601f4011927b04a6471417a4043814633bc5b081b513d1008e01180cd0455008e00a805b027a005402d80d3004637dc39f8042827b434c0114137962e290c5c383d905f104ce25a81970162161c1a04023802a016c01140df869a0b3206ec64d0a363c8a05ec2a5017a04f40e388f9235502f636584e1138245a417484bd049a0a2c8a186370c5a18e42f1910305ba064c0e6863b09ce052c1e48311061a0b32054c22d00ea03740ab80a9044e01c405e80df03aa1f4c009816e81bf02f406e8157045a02a411382a300ea01c406f839508fe09cc0468f0112ca1c3409887f9057a05bc87282a506be3b4205ec0dd02ae08b4054822700ea0bb412140a981be03740ab822d017a090c054844702dd02a605e80a9080a0b4a054c0bd048602a402240bd891a113424680df01ba055c022822d00ea02f40b781f5053e1c3438487390f2a04cc0ea85cf033247541344133853e12340228075072a09cc04687df04d220840cc82bd0c4a447487240df81ba055c022847708e2089c12187df01ba055c022847104860e740518045085a09a206ec04500b6090c06e847308ca089c09b81d481bb016c12180450152016c12181af051e447c159816e815310a413440979362016c4d4407582aa096c03a84ab015219a404b83ab0d060c1a04bc0a900b6102c06e82c7012e037c0aa825b05e604cc12f90a681530c4c03a80dd058e037c04b82f32272447c054840a80eb0bfc06e80750816016c0c04075858a0b1c04b815504b60bcc0ad80751945056e04b82f3058e0a840aa825b05fe010406f827881bb037424e40df82aa096c04b82f308d211bc189805b0815037625580dd06260b1404b82f3036a102c15981af02b5037602d840b01ba0b14326809705e60a8c0aa825b08de466c3d3878b01bd05560aa8013058a05541ca84430a5a025c179849d00b6102c15180dd058e010492e415582aa17742558313002a07bc0ad4155812e0bcc189849d058a06d420540df8f5a08741a4409783a20b1c24e81d908160a7c04b81550955025e06f87df03b2102c0e884b5021e025a06fc2c5072a110c29681d1058e12740ec840b053e037406f41d980b60424189858f02b612aa0e8d27f05fe0ac43658181862610a42554097812e12aa0adc42905fd025e2f6809701ba127204bc0970af20c1c2e3815a812f0c1c0ad8669012e12042e881d1058a19342fd87a90e0a1e74880825a82b7025c24085d103a20b1c15d82c50c9a0bfc2be85970bf61e840ad84210a5a0fcc1cd8442812f0744163822b02aa07240c0846308d6096c1a8809703b2355485e821903f619a417d41d9858a0604235825b0476110c29682c703a212740aa851b0fbe076408784b483b3037c1624181858e07440aa81d9146e0b1c0e8822b02aa076433481c9060e060412d848321ca355404b8511217a08640fd4181893a0b1428d83ab03010766162849d0a36074416382ff0afa07a417b84b482ab055418941d1858e0a7c24e4181858a19340c082c683230b2c11540e1885a011205fd0850eb61e5435987590df606fc32c85d118be410c1758ee5195a0a6c75b905f00de02fc0f6822f0db21b5c356878501c210dc2c1416d835e0ad440041498826011209dc429008904de0b68488826b10ac022412f9eb2177c0c840c79e021e3a05ac1b1027502b612691a681530a3c0d740659af200ac30d405b8916016c33186cb00ca18648a885db107a1f8c33a84af032a0c6a032c05b0d96198c11580650b4e1922032c5230a1204ba02dc05b0fc60ab4032848f06ea198c2578195089a183416c83dd0c06459c04980c680b7198c8468663091e1f8c1ca80b5015204d41ca839d0dc202b4247813700b602ba09bc1350fc6198c08781490492099a09ac395073a1f8c37080ad035625c41618319064902b6331848f0fc60e5405a81ab0fc604dc02287e3000604d409b80ad095610e41d44137826e000a056c003026a0a3c37083950fc602b409b844103b102d612a80b521d20d5a056c65b051e123c3708041059e0e5409a878d015a) (ReplayFast.packedGroup 6 0x1cc0718d351189003610e88f90b1e159c2c5800d014e0c0c1b98c3c80b3001c19d82fd043a23e40948067016212d402b89c10082459c862819680af12d4058808f00960d043268f230726065a01fc21d11f2171c01f837304b9010e0258e36807f008447c8259021e3e6c003833b0b8e0bf410e812900ce0e741c98045082e046486281848043087447c82530b8e0dbc1b9825d048e005a003c21d0022001c01088f9025216cc21c842d015213ac1b78059109a266a010c0070042002c19983371d2a3efa010c021048e087401080110b66008c12882530252005c8e2832f00961472010c011000e010c01084eb11f204a421c80a88043001c10e8021008600442d9802311f20934094803f064a0c9c20380590096270496784c722ce015c18e405983ee002a025c0b1011e146c1a0403f800e0dbc0214021800e00440118cf5238a081c197802100160ccc19b903c8043004400385bd1d2a390a00bc1070402026421f4007843a00442d980af000e00fc14f802100b600442d9804b087635f400b818d0ac1012e02d841519b100fe0038011007e2cfc8da804b232900fe00885b300b604aa00bc05b090a0162003c03f002216cc05780070112016c5c882cd22ce079400b808713e9005e02d82cd17220044248912301aa005a044c007007e028c01080891722463c5c540898042001c01f812d0146022426f827c811346d44af8011009710c45c540078096008402d80a3002216cc057803f0fee1c2436d8007059a459c0f2820a8097001c05180110b6602bc025403f800e00442d980af0146088401f83e700b60084025c29f05a21c2c3c587090f2a012c2a5403f86520042003c0110b6602bc051807d00b60b348b381e5000e124489180d5007e0f9c11083ef092e0704044403f80fa035402d80a3025a00fc5c88be716c2022623c82d6807f01f406a8011083a005c01f84370522254c1e68b5e807f00442d98ee6802f04b42d98ee701460b5c38384290df600fa003c07d00b600440038a0d0852281a003c0110b6602bc03e808d00b6005c0038087053a3b9a043c011014616cc7aa84731716073c6a34007823e004405186530b662e4440b88151afa02445eb8c7f0686021c38681870112001c35b843101b2057a046c05b06520f9a00bc07d00b6004400b806709221fec02d805d802216cc66c4017802e10a4059403f97aa43ec5ae40398546054a01bc293158a1fca017c28d0a3608d2008c02f04a60042017c5c7005d004674a802f0072004c8028011059a0174263866b05ba06547f18391063e1722008c03f0021006e11587770506090427788ed042e069c00d80370fb100e601c801100873a5401fc0231c4a460c1038326807308ac01781af1b8a171c053800d0fbe0332017c03f025200bc0088e9504a2460a017c03f005e010c01f91b5005e032c118805b177619641578055051e00fc115909714022d34038856902460e0481980d70142023482c8b9f20fe3d0c12081f111da06cc01c40cb807e00bc14e804300b600fc8da8a3b0022109c51240a18bbe066c07f810120fe245441f4043851e030c4558ecf077900fe0178011008603bc05080ab007e0abc14f82f8815725ac14f89b0814302840028011066e010a040c29d12d5010e07780a1004e00bc0058305005e0284013800b0086020414f925081032b141a04043872a0284013802f01ba030c166848d0392002c021817b004e030c040848d11f205e461e9021027200e2050c0a101ba0284065802f01560a3c00880e700463462073c0e701e2083411881c501ed03c628d8bc324560be2073c2850a363062050c0cb01560a3c017822b0a7e02848b39159072209fc0788e97072a0d6c1a682ab055a28d40198e5c819700bc147801103d6032c07380f1872a41aa065c0f1055e01d422a81b90a5a4974065843500b61022078c03f12d648ac4c240e7805e08ac05580110a7e02848b39159072209fc0f98e9701e200fc1ac8333065a0cdc0738fb681e301d421a8395081102ae055800b03d6004401180ef01963a546b540cb8a36032c01f82f881df016c66c40ab8156091c20340ab85fa0a3c017822b002202c40558521011e010c1a09167072a146c0f2837704161b7438582d524a102ae25a80b1045603bc055803f12d6196c0de922b2052065c38491670db624ca077c4b5016208ac34e869f0e6a1b6c2278209073e065a073c4b501620a3c115802312d606f407781512456032c04b8197055a333c8b384630ce9037602d82cc80870bf418c80b1068212d406e8196805f087401740358a36039a017c011006a010c01780f108120bc408181cd086a01d2081c1b524ae0be2078c02f002200d402180f10a5e022c08189c30cb206fc8a48d990951040e0088035005e03c40218103099228ec0d883d9227e2e0434e82a9025d040e0088035005e03c40218427004606fc32c91490952118c3508b750a924462078c043161e275c0da8435162e24fc403828f01bf03c47aa40d398ae33bc5c04079817a1a2a017c03519b200d401740438312083410d808b0086329c1718435015203b403c80670d16109c172407980f240ca021c20d01160cc40ac90f305da1a7407b803b052a0aa44038435015100d66dc803504360cc40ac820d0362022c89f869d00761e0414a40359b7200d4365828f0f02)) (q (ReplayFast.packedGroup 6 0x5c48028b1d0cb2295422c89d9128201c408b847301b615a2063c0bf043e031a05fc19115ca045c06f80eb023602fc0638807188103ae06f811703222b9401181dd002a293c28d80eb0546274c80280790aaa031c076818b159a15f449d824f04e23f5a075c0df022e0644572802308ae077400a851b017a3b5403889d3200a01e406380ed1881037e0c88ae5054a008a063cb0f01be03c205fc0f1162101fe1158023818e01fc01180eb122604040098f53197229345228a4f045a295422d80bf236a200205fc475082602fa080c07f004603ac0788a4f14a60e7408b842d149103c610f810081d71a1c489402380fe031c0758687194e016c0118075050e24ec47d8c13052e3d5423181aa81d701fc063801301d646d403a8287127625040df851b022e174414c8e6681d7004c03f80eb00ea0a1c49d894119ae23ea075c01301d630740808b0e81d7004c063821f01e22c4422b81dd13a606c4038851b01d643fa03fc12500fe044c08d83b5162d0496089805b00fe046c1da8b0e823f032400588f901cd046e00983dd162103e61ee80f88227044460983dd080a01fc085c41f161501fe07f80c70226004c085807f023649fc4e9411b8a361934413811680ff004c22b81130216146c587811b13a601fc08b411b80262c3c06381130532042c28d801502220ac47d9842504e2043c5664113802603fc527410b83ba03d4202841f047d031e0898add018e272c8da83b5125d031e25081fd02362b7c0638ad10542044c56e821f02162b62063c0c715a6044c56e821f073a2b62063c11f02262b7408d821f15b22b7c0fe84a109d6291c13a8071018e421a08fc11b01d62b7a08dc11315ba016c10f8ad88227044c60e892e8227044c07f8ad88227016c0098adf02261f7c4e5411395a207f425082a102170e74569922b072a2b52080c0f5162d037e115821b182604048da880713ae0a3c06f8a5281eb03d4080c321020208aa081c205036a1182080c41d086e0d4c7a9807481eb087c07a91b5127e03fe215811681eb03d44eb81db037e045c2be84710696060a07ac21f0436335c52940f18ca6192c07c40ef837e06ec03a40eb88ee045a073c12103c503762d980111c1d03663f6826d14ad035648b829b1255033e2668410804b00547eb8fc31d9a3f240b4871d0d3600940e1407b923601ea065c0cf0646032c06691b500b6030c649842114fd033e68d9182819b001c11540cb86460e3205dc2bf0b3a058205cc0a502ee044c05d8610816728842188a3a8037001400d8026815f3b2474e8ecd099e020a050c173000a3cf41b583c6812b0c0425140938456003401b8ebc80cb008c0058ecd1d923a7403284d31d950196115820f0106019400f81748123129c03a80a91212068a02cc02300b1023e0ac8331052a086c271818e811b01d41ec80a8811314bc160864d0ba205ac8c44087a2d233c48864085881206bc146407f8546180487e8166807324ec01c80a900ea01c427f858707b244fc4d589570d3a033c1548f59209e079405c405987f63f5a020c5a909cd00fe0548f5500e900e61c98980806f00340038323041e008c00280270042007401c8f4f006e019201cc027001a0014010801d000e0c8c10784cd007200fc38d808300ca327c12b8fca807f00e40068005004e008400c81af1e8a00dc07a85bf095900e600284cd001a009c010801d000e0c8c107803700ca16943d983391e8d00de0068005004e008400c81af0222046c02c851c8043001c19180231daa3a7c26685bf0105006e011902680330064020801b004200e40138005001a001c191820f0b7e12c43b7903b1af23a7c1988071006e08d201cc245006e04ec0ac4037983a04d40544021804208cc14f815c80430a7401c401b80820064000802113ce006c60e83010186128c094824b257a124c01ac33f0add006e020802113ce2b1426080190f8e047c000800d03a600dc32a801b13664af410b8493067e002413d8259040e01c42bc8183010900860208005006a008401f805980660b2201ac041004e001400c8001001a001c191820f0222307418084a3006a3b5c7a88055803a019201ac0230b76133c0418f4f006a3a7a01fc041004e001400c800d000e0c8c01181d3007e00842d982c904ae002410b80c1099e020c85f4041848e005c1288253003204a42e3803f904612d4058834119ae0dda019c107045202640854021804e00340038323041e008c03f811b00ca3d3c0928e9e80330e740034001800e0e7400c80210002118c10c85390a7a14fc00680070646008c42080931e4a00fc02086f309260b0c1498005004e00cc06085bb099e015404180591d3d00ce013802304ae15b482c82c9012a22d41ed80ea8033016c29e8539003200840008463043218c401180930a1247041478251025200ca02cd11f099209bc2a8807113c1000610c800d004621041d8800110823c9410c8539012614f429f8631001a001c1918023008200fc379908d0526001401380590182095c2b6808720b23b6c19f4087804614947684059899e16ec0418d991e95010610c853f0c7218fc7bb82511dc6416465e803f80821474099402184320004006c8f900ce001c094821d001a002c001811d015201d41b7833b073a0bf41c98119218a25844c0856107c625f2006c36f004200fc126800d00b2) (ReplayFast.packedGroup 6 0x29420e92290c3a08e419a403580b60eb2016c04f22ce02dc033800d009900061158247002e094c128828f0b8e04a40168001001a0dcc0f08d8f009e247a000c33b05fa00d403a839d0726368c000804300ae1bac2728048808701a407991c4806b01dc027805703c100b6128812904a6171c1158247002e0a3c038839d006a368c0168043009d00b603a80a9005a0ddc1a0918f020900b6375802d00de000a01ac25304a20a3c15c807706b20dac1c990e5006a01a203bce1d0a3a013e027800280e3019c00681e10016000c08e8393009901be1f4804880db1334072406980ea243c13489b112d608444c2405d819a3ffa029c0cd1efd013603a80a9231a246201dc5c71b8a069201cc66b24fe017c20284f5027e001c0ce402b81ba0334418401d865e02ba003c02b00e206c40298001001a008c115913f007602f434e8735062e0bf462d8b6905da2daa000c02b000e0c8c0388015029a0074115800100323b2c74e800b1d92133404185b3012a0cba00ec007005601c410e801d0046387412b824b0b8e0cbc128802b00e2053401c82a31896315c07b92bd146a1dd201cc02702423af2015c039051e00ac115804d000e01c40068251007d014e1c98006807f0cbc2e381291c3a02a44b591990726261201cc02b009a01c40d78039045605340068093065e387409480808073053400a8071009a00ac0e581df08c606bc11580d7014e024c197829d0462068c5dd402b8566013400a89b7000e00e401f82970d0e255c10e802a807f077c23181af0bda201c67a803f012d00e60268665002a18544db8007064601c401c800507be087447c824b13e6030402980c88073013400a81df08c6199430a87fd09ee06bc4db8071029a0a5c16e821d0326008c4f9826b023e00e458d832f0eea023a026c00700e200540a68257009a08740148e1d1382094c0a3811f07be080c71b404d84ae04a4038814d04a6024c2c7829d1aad011e10e8022807701c40d8808b227e00ec34e4007800e033415980cd000e201c02e403991f213842ec8258800f00441708007004601c40d8913f00721a8c3c7926b01c100e60038023014601f48a04029803a1a1c00e839d002a008c014802b194e242c046803902e2255a015c0a900ea0b2c01180ef0cb2452484284630d4201dc88980a900ea008c4ad83d92232243c03382b5018900a605480750cca005419189250f821f0c015892902da049c014892280572494214891e803b0e741918023005601d4054801d008e249449587c10f8624a4036852f1b0e01343ba40478596008c0238069222626c2034c0750152008c32c80ef229242141658260808f02a4297807501160b044d589a90c9a146c852810f129616640448957017a01bc4e684870cda267c2be85cf02c64a2a00ec023005602a4297807501160e743358405008e00742e4859300d226ac326851b0112255c261806fa50a242a034c405034201d4054828f0596463c4b1401d851e16cc054807506462484492892b0f821f0c077801d10020a9c48b85d100d201b6238891e80d319642978d8716fa42148fb85190eb21d7c7ac80bb00d9007632c808b058211d48ce801d16fa01a481940478cd602a4011807501160e7419182c105ba0dec0d680471002249449587c10f86196423a814f208e00745be903301aa01a63ac813100de01a405c8824808f19ac1bd82cb008e06744b140478cd617242c980a900ea00540118071008e26ac28d82a301123b5405e8956808f01d466b81a08057307401591b51ea60e74023824502b210740b2404780563d4c023807f01ee107408a407f9ea601fc0a481f880ff08b47a982ed083a08da023c02b045a04a412b88f9073a08d40c48071065d00ae1ce807f017a00ac0238087147a0a3462b8abd00e204a412b832e810f011c011852f010e04a412b80b5081212cc4e140b58a3600548e2404781da01e2015c07f04ee3d4c1ce8323004602d405f91b5100211d400e849b083a0c5200ec52f0116361c5be8775210a145400e87591eb20854109802b20e234bc02340bf9ea60e948da8cd707fa088a05ac6591ea6031c8da80b5037e452484280bf1b2630da05fc41d0852308a05ac289083a0be203fc0231ea60e7403f80b5017e031e558841d158502fe0118f53017e46d4063841d026d031e51883d9051102fe5c3841d16f502d6011839d00fe3d4c05a80bf14de107453a40bf816a3d4c8da81b513e210744f640b5804633bc043cf53155d01fe0bf8f53002a021c03f8a711702146c094809184ae471203fc087012201fc5308b491686022203fcaaf03ce02248da807f0b3228ea048c08719de127a043c28d18862d2c5c18abd011603f48c486e7236a02d451e404d811614bc842922516fa1d6426684e91eb21bec026904e80ff413c8be9134804701fc1158781004501fe115807f017e008c06382a9010e30744a084050215021e0638c1d010e01fc01182a7051e02fc48988fb050e444403a408781fe02fa03fc07f01be03c406b822b017e036c07a80ef0bda40140758405022e021c07c842b012103e62098a4c81e302fc06d80df0456045c07780f5200a03ac07c80f10206116a07cc22d01520a8c21e40f199ae10ac48940eb81ea076c400851b0b8e045c2bc84710305037e05f80db01ea2c7411540db80fe08ac05f80c701f2))) (q (q (ReplayFast.packedGroup 5 0x33d42b7829309260f3c195402385fa08b40a28abb09b612a42b4875900ce1cd4185844f07fd00860668fd900373074001400d950a44e4561400980ae0c0c2c681ca800b008c707400380560e74001802b064603ec00a80050002006c00680c9007e002412b824d009e01d400f8007012a43e40eb890b0852243a004c015000a00ac000801b01f60034001800b02320c8c02c800903be118c00e82631aae0b7c1b5856106760c244e381090fba16e42644009802a00140158001003603ec0068003019200d4180802104c6355c004810d004e40541b58339009a407c2b5400983a60022013c0fb002a000400680c9007e25d401a810d00160cec184806306fe114423183cf014240542b087bb00d6415a010c323009e019400f8207238a02aa00dc0031b4500160018015005603ec0008005001a006c126802100c21634016807300de038a010c24d04ae15e407d800d023200648718f1d08c60994058804b06ee060c1a0401b800603ec002800d002a00ac000801b00c200dc0168ac50066425c0d491c505020cba00dc00301f6001400a8019003602c40258377096a0d048e282c3231e10ac055401b800a03ec00c800d002a00ac0008ac5006601040be82fd08c6006a002c00303c2043c3d14003805603ec2d980310002050c010800b004e171c2cf8257049a010c02780031cf600147d9806d1e79009e0158021001600c40008143064603ec2e3906104ae039c013800d003e25741db8654804f0344492891911ca247a010c02b073a00ac0188001028603ec01d800d0032171c83083b721c6095c231837905fa006e19c8119003601244ae80750152001401383930a36151c2a28021130e26ac0528388809344ac1ef401b803638dc4ae403b823200ac0188001028603ec2e39061015a01ec80091b108e244ec3ac87630e6a1c3c024803b06aa34b2024d00109b2093411680fb05fa113c696830f0612015453d80d91239010608380491a6a01c44258051009a0104037402b80a603340158023946e026a00fc00b000a007c75e809f1f65006600c8022801b003401140338066008a014c20f005100de01b802280430084011403b8076008a038c841004501be462802280d713bc01140698246008a02dc20f05c9015e76e802280ab0504011404d8132008a024c09d0045010e3cc8022807f08640114035842e008a00fc00b000a3ecc7d58a67019d005e75f8fbf00aa3cfa000c00107ba08ac02d828f056e09441298247002e04a400f81e1005b12d40038822803f04a402d800f07ba08ac0058003009e007c03a80a9005a27041c98035000e00fc48788ff0f7e242c48188fd00d6) (ReplayFast.packedGroup 4 0x1c00a800f0016016a007c437036e0564521851b218e158c073812103ca094408f400d800200a4003800d194e02ca006c0010052044416f800f0016005c00a9127036e003200bc0d30311003e0db8007002a091451e8a3b001b431c28d809101cd002e00080790496062a001c0010012001400380470022000c219803d194e1a1c0cf40038002001c2c480010566000415882a5000628f2004c001000a001c60e866b24fe017c341819c800b00040238005005204446d18001008e00140148111007100167ec80010b8e00141298b1c800727bc12240018006000400d812919260944065839d00b9000600180fb00d2044400a80210646000482891b50252006c12b88f904960034004907f03be41dc1bc82fd001e005c005801f003a14d484b4017806e425c8e28207065d003e001812911f2095c019836b08c6000c0948323002a044411e800f001642c400b83e50049003e1168abb09b642143ac8735089e0e4c1ff400d8006008409488f904ae006c8da801500020c8c07d8111001a0064005801f003a14d4061400d8036000c010812911f2095c07d803301d2003c8da9051002a00041918801098a009c55d800d0ade008c1bc4027898a00540018111003e42c43e384290185008e26288010602035c00a800101f62aec011800d007e)) (q (ReplayFast.packedGroup 2 0x171c17340099c6e013a003c001000e17b41ee82b30d0e021403a843105cd001e0008015005e001c20491c500120f9c01484b7021e0e641388257009d00260008439084201d47a983d6800f000460e803900e9000e0008005008e001c00480030052003421b842b0016329c512400b800200a4006842b086e) (q (ReplayFast.packedGroup 1 0x1c00483dd0d0e01d421582e68013000402380050006001c0048437086610a40148400801300040038015002200a4088842b008a0f1428d800904ae) (ReplayFast.packedGroup 0 0x10026000402380050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27959 : (runProg 6 (evenMask 217) (s27959,get4 s27959 0) p27959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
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
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h44 h82 h84 h86 h88 h90 h102 h104 h106
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s27959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4528 u106 106),Z7747,(R u1 Z3 1)⟩,⟨Z1084,Z5146,Z1084,Z1084⟩,⟨Z2204,(R Z5820 u106 106),Z2204,Z2204⟩,⟨Z3202,(R Z6692 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u102 Z282 102),(R Z4784 u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1482,(R Z5369 u86 86),Z1482,Z1482⟩,⟨Z2377,(R Z5991 u68 68),Z2377,Z2377⟩,⟨Z3325,(R Z6880 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z543 79),Z4911,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1786,(R Z5492 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2719 49),Z6148,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,Z7106,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z726 15),Z5032,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1989,Z5703,Z1989,Z1989⟩,⟨(R Z2987 u26 26),(R (R Z6484 u92 92) u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3816,Z7488,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4588,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5174 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 Z2250 44),(R Z5841 u106 106),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u63 Z3234 63),(R (R Z6719 u68 68) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4812,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1516,(R (R Z5398 u86 86) u106 106),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6031,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3395,(R Z6922 u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u44 Z585 44),(R Z4946 u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1817,Z5600,Z1817,Z1817⟩,⟨(R Z2778 u38 38),(R (R Z6248 u83 83) u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3644,Z7133,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z750 79),Z5048,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5731,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u127 Z3049 127),(R Z6524 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3873,Z7611,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4688,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u90 Z1267 90),Z5191,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2267 44),Z5858,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u127 Z3258 127),(R Z6782 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4858,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5416 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6071,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3464,(R Z6973 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z656 79),Z4965,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1886,(R Z5637 u106 106),Z1886,Z1886⟩,⟨Z2855,(R Z6302 u92 92),Z2855,Z2855⟩,⟨Z3703,(R (R Z7339 u83 83) u92 92),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z768 15),(R Z5083 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2130 u106 106),Z5751,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6563,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,⟨(R Z4057 u86 86),(R Z7650 u92 92),(R Z4057 u86 86),(R Z4057 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4743,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1364,(R Z5348 u86 86),Z1364,Z1364⟩,⟨Z2347,(R Z5942 u116 116),Z2347,Z2347⟩,⟨(R u127 Z3292 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4890,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5454,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6120,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3538,Z7000,Z3538,Z3538⟩⟩,⟨⟨Z693,Z5004,Z693,Z693⟩,⟨(R u102 Z1955 102),Z5668,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2926 49),Z6436,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3763,(R Z7423 u92 92),Z3763,Z3763⟩⟩,⟨⟨(R Z940 u20 20),Z5123,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z2148 44),Z5776,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3162 127),Z6615,(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z4164 u106 106),Z7695,(R Z4164 u106 106),(R Z4164 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4548,(R Z7766 u116 116),(R u1 Z7 1)⟩,⟨(R (R Z1097 u18 18) u24 24),Z5151,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2236 u108 108),Z5824,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3218,Z6700,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z305 15),(R Z4793 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1496,(R Z5374 u86 86),Z1496,Z1496⟩,⟨Z2384,(R Z6008 u68 68),Z2384,Z2384⟩,⟨Z3351,(R Z6889 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z551 79),Z4916,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1796,Z5497,Z1796,Z1796⟩,⟨(R u113 Z2733 113),(R Z6159 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3615,(R Z7110 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z734 15),(R Z5036 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2002 u40 40),Z5709,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2992,(R Z6492 u92 92),Z2992,Z2992⟩,⟨Z3827,(R Z7574 u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5178,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u44 Z2254 44),(R Z5845 u106 106),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3244 63),(R Z6727 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4834,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1530,(R (R Z5402 u86 86) u106 106),Z1530,Z1530⟩,⟨(R Z2478 u40 40),Z6043,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3413,(R Z6931 u83 83),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R Z4950 u86 86),(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨Z1822,Z5607,Z1822,Z1822⟩,⟨(R u63 Z2808 63),(R Z6256 u83 83),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3651,Z7159,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z755 79),Z5052,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2083,(R Z5735 u106 106),Z2083,Z2083⟩,⟨(R u127 Z3057 127),Z6535,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3878,Z7632,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z194,Z4712,Z194,Z194⟩,⟨(R u90 Z1321 90),(R Z5317 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2303,Z5863,Z2303,Z2303⟩,⟨Z3264,(R (R Z6790 u68 68) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z434 65),Z4864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5433,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6088,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R (R Z6979 u92 92) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z660 79),(R Z4984 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1896 u38 38),Z5648,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2880 u40 40),Z6316,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3735,(R Z7347 u83 83),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z788 79),(R Z5087 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2135,Z5763,Z2135,Z2135⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),Z6568,(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩,⟨Z4084,(R Z7666 u92 92),Z4084,Z4084⟩⟩⟩,⟨⟨⟨Z249,Z4747,Z249,Z249⟩,⟨(R Z1390 u92 92),(R Z5352 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2352,(R Z5958 u68 68),Z2352,Z2352⟩,⟨(R u127 Z3296 127),(R Z6831 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4894,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5466 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,(R Z6124 u92 92),Z2652,Z2652⟩,⟨Z3543,(R Z7031 u116 116),Z3543,Z3543⟩⟩,⟨⟨Z697,Z5009,Z697,Z697⟩,⟨(R u102 Z1960 102),Z5683,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2940 113),Z6446,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3769,(R (R Z7431 u92 92) u116 116),Z3769,Z3769⟩⟩,⟨⟨Z1027,Z5128,Z1027,Z1027⟩,⟨(R u44 Z2152 44),Z5780,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3166 127),Z6623,(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z4263 u86 86),(R Z7709 u116 116),(R Z4263 u86 86),(R Z4263 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4568,Z7839,(R u1 Z18 1)⟩,⟨(R Z1151 u24 24),Z5155,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2241,Z5832,Z2241,Z2241⟩,⟨Z3223,(R Z6706 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z318 15),Z4801,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1502,(R Z5379 u86 86),Z1502,Z1502⟩,⟨(R u102 Z2394 102),(R (R Z6019 u68 68) u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3357,Z6893,Z3357,Z3357⟩⟩,⟨⟨Z565,Z4920,Z565,Z565⟩,⟨Z1808,Z5505,Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z6164,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,(R Z7117 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z742 79),(R Z5040 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2029,Z5713,Z2029,Z2029⟩,⟨(R (R Z3012 u106 106) u114 114),Z6503,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,⟨Z3832,Z7578,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4660 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1254,Z5182,Z1254,Z1254⟩,⟨(R u44 Z2258 44),(R Z5849 u106 106),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3250 127),(R (R Z6736 u68 68) u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4842 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1538 90),(R Z5407 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2509 49),(R Z6054 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,Z6945,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z621 15),Z4955,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u44 Z1832 44),Z5615,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u63 Z2820 63),(R Z6280 u83 83),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3666,Z7172,Z3666,Z3666⟩⟩,⟨⟨(R u15 Z760 15),Z5056,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2095,Z5740,Z2095,Z2095⟩,⟨Z3068,Z6546,Z3068,Z3068⟩,⟨Z3882,(R (R Z7640 u92 92) u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4732,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5324 u86 86),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2318,Z5868,Z2318,Z2318⟩,⟨(R u63 Z3268 63),(R Z6817 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4879,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1628 u24 24),Z5443,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2544 49),Z6095,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3506,Z6988,Z3506,Z3506⟩⟩,⟨⟨Z680,Z4991,Z680,Z680⟩,⟨(R u102 Z1905 102),Z5653,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6336,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3742,(R Z7352 u83 83),Z3742,Z3742⟩⟩,⟨⟨(R u79 Z794 79),(R Z5095 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u44 Z2140 44),Z5767,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3128 63),Z6588,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4100,(R Z7684 u92 92),Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z261,(R Z4752 u86 86),Z261,Z261⟩,⟨Z1404,(R Z5359 u86 86),Z1404,Z1404⟩,⟨Z2360,(R (R Z5968 u68 68) u83 83),Z2360,Z2360⟩,⟨Z3316,(R Z6837 u68 68),Z3316,Z3316⟩⟩,⟨⟨Z512,Z4899,Z512,Z512⟩,⟨(R Z1733 u38 38),Z5472,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2670 u20 20),Z6130,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3560,Z7036,Z3560,Z3560⟩⟩,⟨⟨Z715,(R Z5014 u106 106),Z715,Z715⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5689 u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6454 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3794,Z7440,Z3794,Z3794⟩⟩,⟨⟨Z1063,Z5136,Z1063,Z1063⟩,⟨Z2156,Z5784,Z2156,Z2156⟩,⟨Z3194,Z6660,Z3194,Z3194⟩,⟨Z4356,(R Z7727 u116 116),Z4356,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4576,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1159 88),Z5170,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2246 44),Z5837,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3227,Z6711,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z340 79),Z4807,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1509,(R Z5392 u86 86),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6024 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3376,Z6900,Z3376,Z3376⟩⟩,⟨⟨Z576,(R Z4941 u86 86),Z576,Z576⟩,⟨Z1812,Z5587,Z1812,Z1812⟩,⟨Z2764,(R Z6236 u83 83),Z2764,Z2764⟩,⟨Z3637,(R Z7125 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z746 79),Z5044,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5725 u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z3025 63),Z6512,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3854,Z7587,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4672 u106 106),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1260 u26 26),Z5187,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2262 44),Z5853,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u127 Z3254 127),(R Z6747 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z406,Z4851,Z406,Z406⟩,⟨(R Z1550 u86 86),(R Z5412 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2515 49),Z6062,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,(R Z6968 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z645 79),Z4960,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 Z1845 104),Z5630,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2847 127),(R Z6288 u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3686,(R Z7322 u83 83),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z764 15),(R Z5078 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2108,Z5747,Z2108,Z2108⟩,⟨(R u44 Z3085 44),Z6556,(R u44 Z3085 44),(R u44 Z3085 44)⟩,⟨Z4012,(R Z7644 u92 92),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4738,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5341 u86 86),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2342,Z5872,Z2342,Z2342⟩,⟨(R u63 Z3272 63),(R (R Z6821 u68 68) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z466,(R Z4885 u106 106),Z466,Z466⟩,⟨(R u88 Z1646 88),Z5450,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2596 49),(R Z6106 u83 83),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3524,Z6992,Z3524,Z3524⟩⟩,⟨⟨Z689,Z4999,Z689,Z689⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5661,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6401 u92 92),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3758,(R Z7361 u83 83),Z3758,Z3758⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5101,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2144,(R Z5771 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3151 127),Z6596,(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z4116,Z7688,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4761 u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1452,(R Z5363 u86 86),Z1452,Z1452⟩,⟨(R Z2369 u38 38),(R (R Z5983 u68 68) u92 92),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3320,(R Z6846 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z519 15),(R Z4905 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1737 u38 38),(R Z5488 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2700,Z6139,Z2700,Z2700⟩,⟨Z3581,(R Z7067 u83 83),Z3581,Z3581⟩⟩,⟨⟨Z720,Z5019,Z720,Z720⟩,⟨(R u102 Z1968 102),Z5694,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2965,(R Z6470 u92 92),Z2965,Z2965⟩,⟨Z3810,(R Z7450 u116 116),Z3810,Z3810⟩⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z5141 u106 106),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u44 Z2193 44),Z5788,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3198,Z6668,Z3198,Z3198⟩,⟨(R Z4444 u106 106),(R Z7731 u116 116),(R Z4444 u106 106),(R Z4444 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4532,Z7755,(R u1 Z4 1)⟩,⟨Z1085,Z5147,Z1085,Z1085⟩,⟨Z2229,(R Z5821 u106 106),Z2229,Z2229⟩,⟨Z3203,Z6695,Z3203,Z3203⟩⟩,⟨⟨(R u102 Z288 102),(R Z4786 u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1490,(R Z5370 u86 86),Z1490,Z1490⟩,⟨Z2378,(R Z5992 u68 68),Z2378,Z2378⟩,⟨Z3326,(R (R Z6881 u68 68) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z544 79),Z4913,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1787,(R Z5493 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2727 113),Z6155,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3596,(R Z7107 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z728 15),Z5033,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1990,Z5704,Z1990,Z1990⟩,⟨(R Z2989 u26 26),(R Z6486 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3817,(R Z7567 u92 92),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4624 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1216 88),(R Z5175 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u44 Z2251 44),(R Z5842 u106 106),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u63 Z3235 63),(R Z6720 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z353,Z4827,Z353,Z353⟩,⟨Z1520,(R (R Z5399 u86 86) u106 106),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6032,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3397,(R Z6924 u83 83),Z3397,Z3397⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4947 u86 86),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1818,(R Z5601 u106 106),Z1818,Z1818⟩,⟨(R u102 Z2787 102),(R Z6249 u83 83),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3645,(R Z7134 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z751 79),Z5049,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5732 u106 106),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z3050 127),Z6526,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3874,Z7622,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z163,Z4692,Z163,Z163⟩,⟨(R u90 Z1268 90),Z5192,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2268 44),Z5859,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨(R u127 Z3259 127),(R Z6783 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4861 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5417 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),Z6078,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,(R Z6974 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z657 79),Z4979,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1892 u38 38),Z5639,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2859,Z6310,Z2859,Z2859⟩,⟨Z3725,(R (R Z7341 u83 83) u92 92),Z3725,Z3725⟩⟩,⟨⟨(R u79 Z785 79),(R Z5084 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2131 u106 106),Z5752,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6564,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,⟨(R Z4059 u86 86),(R Z7651 u92 92),(R Z4059 u86 86),(R Z4059 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4744 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1366,(R Z5349 u86 86),Z1366,Z1366⟩,⟨Z2348,(R Z5954 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3293 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4891,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6121 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,(R Z7006 u116 116),Z3539,Z3539⟩⟩,⟨⟨Z694,(R Z5005 u106 106),Z694,Z694⟩,⟨(R u102 Z1956 102),Z5669,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2927 49),(R Z6438 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3764,(R Z7424 u92 92),Z3764,Z3764⟩⟩,⟨⟨(R Z941 u20 20),Z5125,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u44 Z2149 44),Z5777,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3163 127),Z6616,(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4168,Z7696,Z4168,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4552,(R Z7767 u116 116),(R u1 Z8 1)⟩,⟨(R (R Z1098 u18 18) u24 24),Z5152,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2237 u108 108),Z5826,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3220,(R Z6702 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z308 15),(R Z4795 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1497,(R (R Z5375 u86 86) u106 106),Z1497,Z1497⟩,⟨(R u102 Z2388 102),(R Z6015 u68 68),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3352,Z6890,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z555 79),Z4917,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1798,Z5498,Z1798,Z1798⟩,⟨(R u113 Z2739 113),(R Z6160 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,(R Z7114 u92 92),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z738 15),(R Z5037 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 Z2004 104),(R Z5710 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u90 Z2995 90),Z6494,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3829,(R (R Z7575 u92 92) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4651 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5179,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u44 Z2255 44),(R Z5846 u106 106),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3247 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4836,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1532 90),(R Z5404 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u104 Z2494 104),Z6051,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3417,(R Z6934 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R Z4951 u86 86),(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R u44 Z1826 44),Z5609,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u63 Z2811 63),(R Z6260 u83 83),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3661,Z7162,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z757 79),Z5053,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2084,(R Z5736 u106 106),Z2084,Z2084⟩,⟨(R u127 Z3061 127),Z6538,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3879,(R Z7633 u92 92),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4716,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5320 u86 86) u106 106),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2304,Z5864,Z2304,Z2304⟩,⟨(R u63 Z3265 63),(R Z6791 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4865,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1606,(R Z5436 u106 106),Z1606,Z1606⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6090 u116 116),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3501,(R Z6980 u92 92),Z3501,Z3501⟩⟩,⟨⟨Z669,Z4987,Z669,Z669⟩,⟨Z1897,Z5649,Z1897,Z1897⟩,⟨(R (R Z2882 u24 24) u40 40),Z6326,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3737,(R Z7349 u83 83),Z3737,Z3737⟩⟩,⟨⟨(R u79 Z789 79),Z5090,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u44 Z2137 44),Z5764,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),Z6571,(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩,⟨Z4092,(R Z7677 u92 92),Z4092,Z4092⟩⟩⟩,⟨⟨⟨Z250,Z4748,Z250,Z250⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5353 u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2354,(R Z5959 u68 68),Z2354,Z2354⟩,⟨(R u127 Z3297 127),(R Z6833 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4895,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5467,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,Z6126,Z2664,Z2664⟩,⟨Z3553,Z7032,Z3553,Z3553⟩⟩,⟨⟨Z702,Z5010,Z702,Z702⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5686,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2943 113),Z6448,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3773,(R Z7432 u92 92),Z3773,Z3773⟩⟩,⟨⟨Z1038,(R Z5131 u106 106),Z1038,Z1038⟩,⟨Z2153,Z5781,Z2153,Z2153⟩,⟨Z3175,Z6624,Z3175,Z3175⟩,⟨(R Z4272 u86 86),Z7719,(R Z4272 u86 86),(R Z4272 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4572,(R Z7850 u116 116),(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),Z5156,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2243 44),Z5833,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3224,(R Z6707 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z320 15),Z4802,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1503,(R Z5380 u86 86),Z1503,Z1503⟩,⟨(R Z2397 u106 106),(R (R Z6020 u68 68) u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3359,Z6897,Z3359,Z3359⟩⟩,⟨⟨Z567,(R Z4937 u86 86),Z567,Z567⟩,⟨Z1809,Z5506,Z1809,Z1809⟩,⟨Z2753,Z6166,Z2753,Z2753⟩,⟨Z3632,Z7118,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z743 79),(R Z5041 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5714,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z3018,Z6504,Z3018,Z3018⟩,⟨Z3842,Z7582,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4664 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1256 u26 26),Z5183,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2259 44),(R Z5850 u106 106),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u127 Z3251 127),(R Z6737 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4847,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1539 90),(R Z5408 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2510 49),(R Z6056 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,(R Z6959 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z622 15),Z4956,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u44 Z1833 44),Z5616,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u63 Z2821 63),(R (R Z6282 u83 83) u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3668,(R (R Z7295 u83 83) u92 92),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z761 15),(R Z5075 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2096,Z5743,Z2096,Z2096⟩,⟨Z3071,Z6547,Z3071,Z3071⟩,⟨Z3885,(R Z7641 u92 92),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4733,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5325 u86 86),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2319,Z5869,Z2319,Z2319⟩,⟨(R u63 Z3269 63),(R (R Z6818 u68 68) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4881,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1629,Z5444,Z1629,Z1629⟩,⟨(R u49 Z2546 49),Z6098,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R Z6989 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z682,Z4992,Z682,Z682⟩,⟨(R u102 Z1906 102),Z5655,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u88 Z2889 88),(R Z6338 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3745,(R Z7354 u83 83),Z3745,Z3745⟩⟩,⟨⟨Z810,Z5098,Z810,Z810⟩,⟨Z2141,(R Z5768 u106 106),Z2141,Z2141⟩,⟨(R u63 Z3136 63),(R Z6591 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩,⟨Z4104,(R (R Z7685 u92 92) u116 116),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4753,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1413,(R Z5360 u86 86),Z1413,Z1413⟩,⟨Z2361,(R Z5970 u68 68),Z2361,Z2361⟩,⟨Z3317,(R Z6838 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z513 15),Z4900,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1734 u38 38),(R Z5481 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2671 u20 20),Z6131,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3561,(R (R Z7056 u83 83) u92 92),Z3561,Z3561⟩⟩,⟨⟨Z716,Z5015,Z716,Z716⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5690 u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6455 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3797,(R Z7441 u116 116),Z3797,Z3797⟩⟩,⟨⟨Z1064,Z5137,Z1064,Z1064⟩,⟨Z2189,Z5785,Z2189,Z2189⟩,⟨Z3195,(R Z6662 u116 116),Z3195,Z3195⟩,⟨Z4364,Z7728,Z4364,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4581,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1181 u83 83),Z5171,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u44 Z2247 44),(R Z5838 u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3228,Z6712,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z341 79),Z4809,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1510,(R Z5393 u86 86),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6026 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,(R Z6919 u83 83),Z3380,Z3380⟩⟩,⟨⟨Z579,(R Z4942 u86 86),Z579,Z579⟩,⟨Z1813,Z5594,Z1813,Z1813⟩,⟨Z2768,(R Z6242 u83 83),Z2768,Z2768⟩,⟨Z3639,Z7126,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z747 79),Z5045,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2061 104),Z5727,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3031 63),Z6519,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3861,(R Z7594 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z152,Z4676,Z152,Z152⟩,⟨(R u90 Z1262 90),Z5188,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2263 44),Z5855,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u127 Z3255 127),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4852 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5413 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z6063,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3460,Z6970,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z646 79),Z4962,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z5634 u106 106),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u127 Z2849 127),(R Z6290 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3688,(R Z7331 u83 83),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z765 15),(R Z5080 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2109,Z5748,Z2109,Z2109⟩,⟨Z3086,(R Z6558 u116 116),Z3086,Z3086⟩,⟨(R Z4024 u106 106),(R Z7646 u92 92),(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4739,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,(R Z5342 u86 86),Z1343,Z1343⟩,⟨Z2343,Z5882,Z2343,Z2343⟩,⟨(R u63 Z3273 63),(R (R Z6823 u68 68) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z472,(R Z4886 u106 106),Z472,Z472⟩,⟨(R u88 Z1647 88),Z5451,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2597 49),(R Z6108 u83 83),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3528,Z6995,Z3528,Z3528⟩⟩,⟨⟨Z690,Z5000,Z690,Z690⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5662,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2912,Z6408,Z2912,Z2912⟩,⟨Z3759,(R Z7394 u83 83),Z3759,Z3759⟩⟩,⟨⟨Z935,Z5116,Z935,Z935⟩,⟨Z2145,(R Z5772 u106 106),Z2145,Z2145⟩,⟨(R u127 Z3152 127),Z6599,(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z4120,Z7691,Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R Z273 u38 38),Z4764,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1470,(R Z5365 u86 86),Z1470,Z1470⟩,⟨(R Z2370 u38 38),(R (R Z5984 u68 68) u92 92),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3321,(R Z6847 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z524 15),Z4906,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R Z5489 u106 106),(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,⟨(R u49 Z2706 49),Z6140,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R Z7070 u92 92),Z3589,Z3589⟩⟩,⟨⟨Z721,Z5020,Z721,Z721⟩,⟨(R u102 Z1969 102),Z5697,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2971,(R Z6472 u92 92),Z2971,Z2971⟩,⟨Z3811,Z7451,Z3811,Z3811⟩⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z5143,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u44 Z2197 44),(R Z5817 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3199,Z6670,Z3199,Z3199⟩,⟨Z4464,Z7732,Z4464,Z4464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4540,Z7758,(R u1 Z5 1)⟩,⟨Z1086,Z5149,Z1086,Z1086⟩,⟨Z2231,(R Z5822 u106 106),Z2231,Z2231⟩,⟨Z3208,Z6696,Z3208,Z3208⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R Z4788 u86 86),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1494,(R Z5371 u86 86),Z1494,Z1494⟩,⟨(R u102 Z2382 102),(R Z5999 u68 68),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3327,(R (R Z6882 u68 68) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z545 79),(R Z4914 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1788,Z5495,Z1788,Z1788⟩,⟨(R u113 Z2731 113),Z6156,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,(R Z7108 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z730 15),Z5034,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1999 u40 40),Z5705,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2990 u26 26),(R Z6488 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3823,(R Z7568 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4628,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5176 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u44 Z2252 44),(R Z5843 u106 106),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3238 63),(R Z6721 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z354,Z4828,Z354,Z354⟩,⟨(R u90 Z1527 90),(R (R Z5400 u86 86) u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6038 u83 83),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3399,(R (R Z6929 u83 83) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4948 u86 86),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u44 Z1820 44),Z5604,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u102 Z2793 102),(R Z6250 u83 83),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3647,Z7135,Z3647,Z3647⟩⟩,⟨⟨(R u79 Z752 79),Z5050,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5733 u106 106),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z3051 127),Z6528,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3875,Z7629,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4696,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1287 u81 81),(R Z5314 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2295,Z5860,Z2295,Z2295⟩,⟨(R u127 Z3260 127),(R Z6784 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4862,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5431,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6080,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R Z6976 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z658 79),Z4981,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1893 u38 38),Z5646,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2860,Z6311,Z2860,Z2860⟩,⟨Z3726,(R Z7343 u83 83),Z3726,Z3726⟩⟩,⟨⟨(R u79 Z786 79),(R Z5085 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2133 u106 106),(R Z5761 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6566,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,⟨Z4072,(R Z7659 u92 92),Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z244,Z4745,Z244,Z244⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5350 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2349,(R Z5955 u68 68),Z2349,Z2349⟩,⟨(R u127 Z3294 127),(R Z6829 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4892,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5460,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6122 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3540,Z7015,Z3540,Z3540⟩⟩,⟨⟨Z695,Z5006,Z695,Z695⟩,⟨(R u102 Z1957 102),Z5671,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2930 49),(R Z6440 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3765,(R Z7426 u92 92),Z3765,Z3765⟩⟩,⟨⟨Z1023,Z5126,Z1023,Z1023⟩,⟨(R u44 Z2150 44),Z5778,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3164 127),(R Z6619 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4176,Z7699,Z4176,Z4176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4560,Z7768,(R u1 Z9 1)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5153,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2238 u108 108),Z5828,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3221,(R Z6703 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z309 15),(R Z4796 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1499,(R Z5376 u86 86),Z1499,Z1499⟩,⟨(R u102 Z2389 102),(R Z6016 u68 68),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3353,Z6891,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z556 79),Z4918,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1799,Z5503,Z1799,Z1799⟩,⟨(R u113 Z2743 113),Z6162,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,(R (R Z7115 u92 92) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z739 15),(R Z5038 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2009 104),Z5711,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u90 Z2998 90),Z6495,(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3830,(R Z7576 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4652 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,Z5180,Z1235,Z1235⟩,⟨(R u44 Z2256 44),(R Z5847 u106 106),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u127 Z3248 127),(R Z6729 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4838,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1533 90),(R Z5405 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u104 Z2495 104),Z6052,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3418,Z6936,Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z4953,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u44 Z1827 44),Z5613,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u63 Z2814 63),(R Z6264 u83 83),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3663,Z7169,Z3663,Z3663⟩⟩,⟨⟨Z758,Z5054,Z758,Z758⟩,⟨Z2087,(R Z5737 u106 106),Z2087,Z2087⟩,⟨(R u127 Z3062 127),Z6539,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3880,(R Z7637 u92 92),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4720,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5321 u86 86),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2312,Z5865,Z2312,Z2312⟩,⟨(R u63 Z3266 63),(R (R Z6806 u68 68) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4866,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1619,Z5439,Z1619,Z1619⟩,⟨(R u49 Z2542 49),(R Z6091 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3503,(R Z6981 u92 92),Z3503,Z3503⟩⟩,⟨⟨Z671,Z4988,Z671,Z671⟩,⟨(R u102 Z1899 102),Z5650,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6328,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3739,(R (R Z7350 u83 83) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z790 79),Z5091,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u44 Z2138 44),Z5765,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3124,Z6572,Z3124,Z3124⟩,⟨(R Z4093 u106 106),(R (R Z7682 u92 92) u116 116),(R Z4093 u106 106),(R Z4093 u106 106)⟩⟩⟩,⟨⟨⟨Z255,Z4749,Z255,Z255⟩,⟨Z1400,(R (R Z5356 u86 86) u106 106),Z1400,Z1400⟩,⟨Z2355,(R Z5960 u68 68),Z2355,Z2355⟩,⟨(R u127 Z3299 127),(R Z6835 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4897,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5469,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2668,Z6127,Z2668,Z2668⟩,⟨Z3555,(R Z7034 u116 116),Z3555,Z3555⟩⟩,⟨⟨Z708,Z5011,Z708,Z708⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5687 u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6450 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3774,(R Z7433 u92 92),Z3774,Z3774⟩⟩,⟨⟨Z1046,Z5132,Z1046,Z1046⟩,⟨Z2154,Z5782,Z2154,Z2154⟩,⟨Z3177,Z6627,Z3177,Z3177⟩,⟨(R Z4292 u86 86),(R Z7720 u116 116),(R Z4292 u86 86),(R Z4292 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4573,(R Z7852 u116 116),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),(R Z5165 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2244 44),Z5834,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3225,(R Z6708 u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z328 79),Z4803,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1504,(R Z5381 u86 86),Z1504,Z1504⟩,⟨Z2401,(R Z6022 u68 68),Z2401,Z2401⟩,⟨Z3372,(R Z6898 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u44 Z569 44),(R Z4939 u86 86),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1810,Z5507,Z1810,Z1810⟩,⟨Z2755,Z6168,Z2755,Z2755⟩,⟨Z3633,Z7119,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z744 79),Z5042,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5715,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z3019 63),Z6510,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3847,Z7584,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4665 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1257 u26 26),Z5185,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 Z2260 44),(R Z5851 u106 106),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u127 Z3252 127),(R Z6744 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4848,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1542,(R Z5410 u86 86),Z1542,Z1542⟩,⟨(R u49 Z2511 49),Z6058,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3455,Z6960,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z630 15),Z4958,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1834,(R Z5625 u106 106),Z1834,Z1834⟩,⟨(R u63 Z2826 63),(R (R Z6284 u83 83) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3680,(R Z7296 u83 83),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z762 15),(R Z5076 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2104,Z5745,Z2104,Z2104⟩,⟨Z3082,Z6548,Z3082,Z3082⟩,⟨Z3886,(R Z7642 u92 92),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4735 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1333 90),(R Z5326 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2327,Z5870,Z2327,Z2327⟩,⟨(R u63 Z3270 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z455,(R Z4883 u106 106),Z455,Z455⟩,⟨(R Z1630 u24 24),Z5446,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2547 49),Z6099,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3521,Z6990,Z3521,Z3521⟩⟩,⟨⟨Z686,(R Z4995 u106 106),Z686,Z686⟩,⟨Z1911,(R Z5656 u106 106),Z1911,Z1911⟩,⟨(R u88 Z2900 88),(R Z6340 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3746,(R (R Z7359 u83 83) u116 116),Z3746,Z3746⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5099,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2142,(R Z5769 u106 106),Z2142,Z2142⟩,⟨(R u63 Z3137 63),(R Z6592 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨Z4108,(R (R Z7686 u92 92) u116 116),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4757,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5361 u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2364,(R Z5978 u68 68),Z2364,Z2364⟩,⟨Z3318,(R Z6839 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z517 15),Z4901,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1735 u38 38),Z5484,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2672 u20 20),Z6132,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3575,(R Z7057 u83 83),Z3575,Z3575⟩⟩,⟨⟨Z718,Z5017,Z718,Z718⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5691 u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2958 113),(R Z6456 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3799,Z7443,Z3799,Z3799⟩⟩,⟨⟨Z1065,Z5138,Z1065,Z1065⟩,⟨(R u44 Z2191 44),Z5786,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3196,(R Z6664 u116 116),Z3196,Z3196⟩,⟨Z4423,Z7729,Z4423,Z4423⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4583,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5172 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 Z2248 44),(R Z5839 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3229,(R Z6713 u68 68),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z343 79),Z4810,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1514,(R Z5395 u86 86),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6027 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,(R (R Z6920 u83 83) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u44 Z580 44),(R Z4944 u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1814,Z5596,Z1814,Z1814⟩,⟨(R Z2774 u38 38),(R Z6244 u83 83),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3641,Z7129,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z748 79),Z5046,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5728,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u63 Z3037 63),Z6520,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3866,Z7595,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z154,Z4680,Z154,Z154⟩,⟨(R u90 Z1264 90),Z5189,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2264 44),Z5856,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u127 Z3256 127),(R (R Z6768 u68 68) u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4855,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5414 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z6064,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,(R Z6971 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z647 79),Z4963,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1871,(R Z5635 u106 106),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z6292 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3697,(R (R Z7332 u83 83) u92 92),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5081 u86 86) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2121,Z5749,Z2121,Z2121⟩,⟨(R u44 Z3087 44),(R Z6559 u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩,⟨Z4028,(R Z7648 u92 92),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4740,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1350,(R Z5344 u86 86),Z1350,Z1350⟩,⟨Z2344,(R Z5890 u83 83),Z2344,Z2344⟩,⟨(R u63 Z3274 63),(R (R Z6825 u68 68) u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z481,(R Z4887 u106 106),Z481,Z481⟩,⟨(R Z1655 u92 92),Z5452,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2598 49),Z6110,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3531,(R Z6998 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z691,Z5001,Z691,Z691⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5665 u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2920 49),Z6410,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3761,(R Z7411 u92 92),Z3761,Z3761⟩⟩,⟨⟨Z937,Z5117,Z937,Z937⟩,⟨Z2146,(R Z5773 u106 106),Z2146,Z2146⟩,⟨(R u127 Z3153 127),Z6607,(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4148,Z7693,Z4148,Z4148⟩⟩⟩,⟨⟨⟨Z275,Z4766,Z275,Z275⟩,⟨Z1471,(R (R Z5366 u86 86) u106 106),Z1471,Z1471⟩,⟨(R Z2374 u38 38),(R Z5986 u68 68),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3323,(R (R Z6853 u68 68) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z531 15),Z4908,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,(R Z5490 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z6146,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,Z7072,Z3591,Z3591⟩⟩,⟨⟨Z722,(R Z5029 u106 106),Z722,Z722⟩,⟨(R u102 Z1970 102),Z5701,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2977,(R Z6480 u92 92),Z2977,Z2977⟩,⟨Z3813,(R Z7458 u116 116),Z3813,Z3813⟩⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z5144,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u44 Z2198 44),(R Z5818 u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3200,Z6672,Z3200,Z3200⟩,⟨Z4516,(R Z7738 u116 116),Z4516,Z4516⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4544,Z7765,(R u1 Z6 1)⟩,⟨Z1096,(R Z5150 u106 106),Z1096,Z1096⟩,⟨Z2235,Z5823,Z2235,Z2235⟩,⟨Z3214,Z6699,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4792 u86 86) u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1495,(R Z5372 u86 86),Z1495,Z1495⟩,⟨(R u102 Z2383 102),(R Z6000 u68 68),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3328,(R Z6885 u83 83),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z550 79),Z4915,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1789,Z5496,Z1789,Z1789⟩,⟨(R u113 Z2732 113),(R Z6158 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3614,(R Z7109 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z732 15),Z5035,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2001 u40 40),Z5707,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2991 u26 26),(R Z6490 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3826,(R Z7570 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4636,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5177 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u44 Z2253 44),(R Z5844 u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u63 Z3239 63),(R Z6722 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z364,(R Z4831 u106 106),Z364,Z364⟩,⟨Z1529,(R (R Z5401 u86 86) u106 106),Z1529,Z1529⟩,⟨Z2454,(R Z6040 u83 83),Z2454,Z2454⟩,⟨Z3412,(R Z6930 u83 83),Z3412,Z3412⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4949 u86 86),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1821,Z5605,Z1821,Z1821⟩,⟨(R (R Z2801 u86 86) u114 114),(R Z6252 u83 83),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3649,Z7136,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z753 79),Z5051,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2081 104),(R Z5734 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z3056 127),Z6532,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3877,(R Z7631 u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4704,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5315 u86 86),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2300,Z5861,Z2300,Z2300⟩,⟨(R u127 Z3263 127),(R Z6789 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4863,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5432,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6087,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R Z6978 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z659 79),Z4983,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1894 u38 38),Z5647,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2870,Z6312,Z2870,Z2870⟩,⟨Z3729,(R Z7344 u83 83),Z3729,Z3729⟩⟩,⟨⟨(R u79 Z787 79),(R Z5086 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2134 u106 106),Z5762,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),Z6567,(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩,⟨Z4080,(R Z7665 u92 92),Z4080,Z4080⟩⟩⟩,⟨⟨⟨Z247,Z4746,Z247,Z247⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5351 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2351,(R Z5956 u68 68),Z2351,Z2351⟩,⟨(R u127 Z3295 127),(R Z6830 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z486,Z4893,Z486,Z486⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5463,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6123 u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3542,Z7026,Z3542,Z3542⟩⟩,⟨⟨Z696,Z5008,Z696,Z696⟩,⟨(R u102 Z1958 102),(R Z5680 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2932 49),Z6442,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3767,(R Z7430 u92 92),Z3767,Z3767⟩⟩,⟨⟨Z1025,Z5127,Z1025,Z1025⟩,⟨(R u44 Z2151 44),Z5779,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3165 127),(R Z6620 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨Z4184,(R Z7702 u116 116),Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4564 u106 106),Z7783,(R u1 Z12 1)⟩,⟨Z1129,Z5154,Z1129,Z1129⟩,⟨(R Z2240 u108 108),Z5829,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3222,(R Z6704 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z315 15),(R Z4797 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1500,(R Z5378 u86 86),Z1500,Z1500⟩,⟨Z2390,(R (R Z6018 u68 68) u116 116),Z2390,Z2390⟩,⟨Z3355,Z6892,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z557 79),Z4919,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1800,Z5504,Z1800,Z1800⟩,⟨(R u113 Z2744 113),Z6163,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3619,(R Z7116 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z741 15),(R Z5039 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2010 104),Z5712,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u90 Z3004 90),Z6496,(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3831,(R Z7577 u92 92),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4656 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1248,Z5181,Z1248,Z1248⟩,⟨(R u44 Z2257 44),(R Z5848 u106 106),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u127 Z3249 127),(R Z6733 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4839,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1536,(R Z5406 u86 86),Z1536,Z1536⟩,⟨(R Z2503 u108 108),(R Z6053 u92 92),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3420,(R Z6943 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z618,Z4954,Z618,Z618⟩,⟨Z1828,Z5614,Z1828,Z1828⟩,⟨(R u63 Z2815 63),(R Z6272 u83 83),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3665,(R Z7171 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z759 15),Z5055,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2089,Z5739,Z2089,Z2089⟩,⟨(R u127 Z3063 127),Z6540,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3881,(R Z7639 u92 92),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4724,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1324 90),(R Z5323 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2313,Z5866,Z2313,Z2313⟩,⟨(R u63 Z3267 63),(R Z6807 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4867,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1627 u24 24),Z5442,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),(R Z6092 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3505,Z6982,Z3505,Z3505⟩⟩,⟨⟨Z676,Z4990,Z676,Z676⟩,⟨(R u102 Z1900 102),Z5652,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6335,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3741,(R Z7351 u83 83),Z3741,Z3741⟩⟩,⟨⟨(R u79 Z791 79),Z5092,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u44 Z2139 44),Z5766,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3127 63),Z6587,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4096 u106 106),(R Z7683 u92 92),(R Z4096 u106 106),(R Z4096 u106 106)⟩⟩⟩,⟨⟨⟨Z258,Z4750,Z258,Z258⟩,⟨Z1401,(R Z5357 u86 86),Z1401,Z1401⟩,⟨Z2358,(R (R Z5966 u68 68) u83 83),Z2358,Z2358⟩,⟨(R u127 Z3300 127),(R (R Z6836 u68 68) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),Z4898,(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨(R Z2669 u20 20),Z6128,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3559,(R Z7035 u116 116),Z3559,Z3559⟩⟩,⟨⟨Z714,Z5013,Z714,Z714⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5688 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2947 113),(R Z6452 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3793,Z7434,Z3793,Z3793⟩⟩,⟨⟨Z1048,Z5134,Z1048,Z1048⟩,⟨Z2155,Z5783,Z2155,Z2155⟩,⟨Z3182,Z6628,Z3182,Z3182⟩,⟨(R Z4305 u86 86),Z7722,(R Z4305 u86 86),(R Z4305 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4575,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),Z5168,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2245 44),Z5835,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3226,Z6710,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z331 79),(R Z4806 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1508,(R (R Z5390 u86 86) u106 106),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6023 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3375,Z6899,Z3375,Z3375⟩⟩,⟨⟨(R u44 Z574 44),(R Z4940 u86 86),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1811,Z5508,Z1811,Z1811⟩,⟨Z2757,(R Z6234 u83 83),Z2757,Z2757⟩,⟨Z3635,Z7122,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z745 79),Z5043,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5716,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3024 63),Z6511,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3848,(R Z7585 u116 116),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4668 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1259 u26 26),Z5186,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2261 44),(R Z5852 u106 106),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3253 127),(R Z6746 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4849,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1545 90),(R Z5411 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2514 49),Z6059,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,Z6961,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z634 15),(R Z4959 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u44 Z1838 44),Z5628,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u127 Z2846 127),(R Z6286 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3684,(R (R Z7320 u83 83) u92 92),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z763 15),(R Z5077 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2107,Z5746,Z2107,Z2107⟩,⟨Z3084,Z6555,Z3084,Z3084⟩,⟨Z4008,(R Z7643 u92 92),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4736,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5340 u86 86),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2328,Z5871,Z2328,Z2328⟩,⟨(R u63 Z3271 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z459,(R Z4884 u106 106),Z459,Z459⟩,⟨(R Z1631 u24 24),(R Z5447 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2549 49),Z6100,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3522,Z6991,Z3522,Z3522⟩⟩,⟨⟨Z688,Z4998,Z688,Z688⟩,⟨Z1923,Z5659,Z1923,Z1923⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6348,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3756,(R Z7360 u83 83),Z3756,Z3756⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5100,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2143,(R Z5770 u106 106),Z2143,Z2143⟩,⟨(R u63 Z3140 63),Z6595,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4112,(R Z7687 u92 92),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4758,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1447,(R Z5362 u86 86),Z1447,Z1447⟩,⟨Z2367,(R (R Z5982 u68 68) u92 92),Z2367,Z2367⟩,⟨Z3319,(R (R Z6845 u68 68) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z518 15),Z4903,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1736,Z5486,Z1736,Z1736⟩,⟨(R Z2673 u20 20),Z6135,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3579,(R Z7058 u83 83),Z3579,Z3579⟩⟩,⟨⟨Z719,Z5018,Z719,Z719⟩,⟨(R u102 Z1967 102),(R Z5692 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2961,(R Z6464 u92 92),Z2961,Z2961⟩,⟨Z3800,Z7444,Z3800,Z3800⟩⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z5140,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u44 Z2192 44),Z5787,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3197,Z6666,Z3197,Z3197⟩,⟨Z4432,(R Z7730 u116 116),Z4432,Z4432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4584,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5173 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2249 44),(R Z5840 u106 106),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3232 63),(R Z6716 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4811,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1515,(R (R Z5397 u86 86) u106 106),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6030,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3393,(R Z6921 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4945 u86 86) u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1815,Z5598,Z1815,Z1815⟩,⟨(R Z2776 u38 38),(R (R Z6246 u83 83) u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3642,Z7131,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z749 79),Z5047,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5730,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u127 Z3045 127),(R Z6522 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3868,Z7596,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z159,Z4684,Z159,Z159⟩,⟨(R u90 Z1265 90),Z5190,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2266 44),Z5857,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R u127 Z3257 127),(R (R Z6781 u68 68) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4857,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5415 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6067,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,(R Z6972 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z648 79),Z4964,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1885,(R Z5636 u106 106),Z1885,Z1885⟩,⟨(R u127 Z2852 127),(R Z6301 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,(R (R Z7333 u83 83) u92 92),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z767 15),(R Z5082 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2122,Z5750,Z2122,Z2122⟩,⟨(R u44 Z3091 44),(R Z6560 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩,⟨Z4049,(R (R Z7649 u92 92) u116 116),Z4049,Z4049⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4741,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1356,(R (R Z5345 u86 86) u106 106),Z1356,Z1356⟩,⟨Z2345,Z5938,Z2345,Z2345⟩,⟨(R u127 Z3291 127),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4888 u106 106),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5453,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2609 49),Z6112,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3536,Z6999,Z3536,Z3536⟩⟩,⟨⟨Z692,Z5002,Z692,Z692⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5666,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2921 49),Z6411,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3762,Z7422,Z3762,Z3762⟩⟩,⟨⟨(R Z938 u20 20),(R Z5120 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z2147 44),Z5775,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3154 127),Z6608,(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4152,(R Z7694 u116 116),Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4767,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1478,(R Z5367 u86 86),Z1478,Z1478⟩,⟨(R u102 Z2376 102),(R Z5990 u68 68),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3324,(R Z6854 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z539 79),Z4910,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1770,(R Z5491 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2717 49),Z6147,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3594,(R Z7095 u92 92),Z3594,Z3594⟩⟩,⟨⟨Z723,Z5030,Z723,Z723⟩,⟨(R u102 Z1975 102),Z5702,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2986,(R (R Z6482 u92 92) u116 116),Z2986,Z2986⟩,⟨Z3814,(R Z7486 u116 116),Z3814,Z3814⟩⟩,⟨⟨(R Z1075 u81 81),Z5145,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2203,(R Z5819 u106 106),Z2203,Z2203⟩,⟨Z3201,(R Z6691 u116 116),Z3201,Z3201⟩,⟨Z4524,Z7739,Z4524,Z4524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27959 ok27959)
