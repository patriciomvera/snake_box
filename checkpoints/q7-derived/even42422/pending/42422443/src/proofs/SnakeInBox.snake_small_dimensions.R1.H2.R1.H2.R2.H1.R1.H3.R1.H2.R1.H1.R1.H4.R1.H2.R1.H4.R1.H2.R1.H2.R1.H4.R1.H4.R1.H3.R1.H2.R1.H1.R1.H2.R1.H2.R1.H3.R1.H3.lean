import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s29589 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 10805780625) (lf 9150666008041444212760) (lf 10805780625) (lf 10805780625)) (node (lf 12322920481182758551566) (lf 8707493781512778776584) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577880243) (lf 107764488110136) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559947) (lf 878307490654584856) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225878470707) (lf 864791188308672552) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206597) (lf 134149546344456) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615723) (lf 127556637229126) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161207443) (lf 1080980466318344259) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 7822284274044454305838) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 9003074034455920082956) (lf 876645) (lf 876645)) (lf 8658034753)) (node (node (lf 10537361555) (lf 8855364976076177129488) (lf 10537361555) (lf 10537361555)) (node (lf 1614018) (lf 954868679756578880) (lf 1614018) (lf 1614018)) (node (lf 9224444023324234301610) (lf 107764488110136) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260715))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 783712102170083356) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434573) (lf 8117333079141820743688) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905641320661) (lf 134152767569976) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1140973575) (lf 107215269134376) (lf 1140973575) (lf 1140973575)) (node (lf 1466517) (lf 105557948629032) (lf 1466517) (lf 1466517)) (node (lf 135254360342678) (lf 107761535320076) (lf 135254360342678) (lf 135254360342678)) (node (lf 70926889558125) (lf 8707854109065387671632) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 86321931657363) (lf 8855121781696298680336) (lf 86321931657363) (lf 86321931657363)) (node (lf 68723839311931) (lf 9298113871936450363438) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 103364025614356) (lf 7852564549) (lf 7852564549)) (lf 3227907)) (node (node (lf 51129237020685) (lf 819738698689347608) (lf 51129237020685) (lf 51129237020685)) (node (lf 40136939708425) (lf 9298276011418640646208) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554573168874) (lf 120958896275516) (lf 138554573168874) (lf 138554573168874)) (lf 3506491))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550791339) (lf 7822284264148849655836) (lf 12550791339) (lf 12550791339)) (node (lf 47834460741651) (lf 101164197019656) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130803) (lf 120958896275516) (lf 16712130803) (lf 16712130803))) (node (node (lf 9346855575561) (lf 1135014320159031342) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512781245968597014) (lf 138546787188776) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 990912328639266970) (lf 8560117989505461846028) (lf 990912328639266970) (lf 990912328639266970)) (lf 141304224719085)) (node (node (lf 10268893319) (lf 963849490866176016) (lf 10268893319) (lf 10268893319)) (node (lf 16980123837) (lf 1116992771199696950) (lf 16980123837) (lf 16980123837)) (node (lf 1908841) (lf 115459861659686) (lf 1908841) (lf 1908841)) (lf 3457297)) (node (node (lf 121506840682637) (lf 7084369463003828371480) (lf 121506840682637) (lf 121506840682637)) (node (lf 129206509461643) (lf 1080981565829988424) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 1654858) (lf 16040714415) (lf 16040714415)) (lf 3342661))) (node (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 129754989936780) (lf 1080949679992700956) (lf 129754989936780) (lf 129754989936780)) (node (lf 51132995625029) (lf 8707745983091911983112) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872496543863466164280) (lf 8707800059272789360708) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 114909770817673) (lf 1080971125838446656) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524279136297) (lf 1135023662652096552) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 7674755338759085572108) (lf 16980353243) (lf 16980353243)) (lf 1056879)) (node (node (lf 10330428900450345582600) (lf 9297996761853464100880) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 565315) (lf 1080966172667117626) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 134151828045866) (lf 1925227) (lf 1925227)) (lf 3440925)) (node (node (lf 1319063) (lf 9298023787849274884120) (lf 1319063) (lf 1319063)) (node (lf 59928820162629) (lf 9150666041026793046100) (lf 59928820162629) (lf 59928820162629)) (node (lf 141303419347153) (lf 129757136912476) (lf 141303419347153) (lf 141303419347153)) (lf 3359055)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319057) (lf 837755296490520604) (lf 1319057) (lf 1319057)) (node (lf 114912858300559) (lf 7748299118475156291592) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224480056519836713138) (lf 9002893914660080746552) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143932933) (lf 107212853018652) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282388627) (lf 981884780365135912) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 9003074032256896827400) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599027) (lf 114362765934666) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 5756068777307456864272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104750433446281242) (lf 1080959575597318190) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1925351) (lf 101165002326036) (lf 1925351) (lf 1925351)) (lf 2105597)) (node (node (lf 12550627475) (lf 9150666003643397701648) (lf 12550627475) (lf 12550627475)) (node (lf 43435608825863) (lf 1116998268757835840) (lf 43435608825863) (lf 43435608825863)) (node (lf 68727060930661) (lf 115461069619256) (lf 68727060930661) (lf 68727060930661)) (lf 3506479))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 126455515504774) (lf 9297942725255005323292) (lf 126455515504774) (lf 126455515504774)) (node (lf 62127843434513) (lf 103363220307976) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662549) (lf 9003074058645175894072) (lf 16443662549) (lf 16443662549))) (node (node (lf 5301985295) (lf 13086851112) (lf 5301985295) (lf 5301985295)) (node (lf 12685090965) (lf 963875879145439272) (lf 12685090965) (lf 12685090965)) (node (lf 51133398278219) (lf 1146892) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 129756465823826) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 117108525670547) (lf 6862891436130552741904) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559227) (lf 864791188845625398) (lf 12953559227) (lf 12953559227)) (node (lf 7449927719) (lf 111060607123476) (lf 7449927719) (lf 7449927719)) (lf 3318163)) (node (node (lf 85837127537679366701088780) (lf 83567984312344) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729796874309) (lf 119852807848008) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584211023) (lf 108864805060676) (lf 7584211023) (lf 7584211023)) (lf 3375425))) (node (node (node (lf 40133852209157) (lf 3473785) (lf 40133852209157) (lf 40133852209157)) (node (lf 15772115115) (lf 9298023790048298139676) (lf 15772115115) (lf 15772115115)) (node (lf 102158438002440724053245970) (lf 7453331357280361742344) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 7453376426261984362564) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035172900632860393480) (lf 878307492936286266) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 119852807847976) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 7674692288364302270476) (lf 1810525) (lf 1810525)) (lf 141304224522429)) (node (node (lf 14429642899) (lf 1134986279256391696) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 864793388137316410) (lf 1581121) (lf 1581121)) (node (lf 66528037642313) (lf 7231952430489609371686) (lf 66528037642313) (lf 66528037642313)) (lf 3227925)) (node (node (lf 8117414157133615939732) (lf 9150404799263056248856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1053955576127045770) (lf 1135043453861691464) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722695761) (lf 1704016) (lf 62129722695761) (lf 62129722695761)) (lf 3293511))) (node (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 1360147563759878182) (lf 8855392004271011168284) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 46734814781461) (lf 8117477194329896861704) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456441) (lf 129755526299716) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 936836693155233932) (lf 131948912115747) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524816023577) (lf 1135024762163740712) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353237) (lf 8707773006888699510796) (lf 16980353237) (lf 16980353237)) (lf 2105595)) (node (node (lf 101715094446217) (lf 8855301925681393827856) (lf 101715094446217) (lf 101715094446217)) (node (lf 1614019) (lf 9298113878533520130106) (lf 1614019) (lf 1614019)) (node (lf 7449960523) (lf 127554758180906) (lf 7449960523) (lf 7449960523)) (lf 3359007)) (node (node (lf 1237135) (lf 1116976278525247512) (lf 1237135) (lf 1237135)) (node (lf 59929625468997) (lf 6124949611188743929864) (lf 59929625468997) (lf 59929625468997)) (node (lf 1085498367919587536) (lf 134156257230956) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3490127)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 927827290380107804) (lf 417827) (lf 417827)) (node (lf 113813078204559) (lf 9002677715489687502856) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329415253) (lf 111063023042616) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9887797112474236461060) (lf 85767007789084) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 102816619585683) (lf 864793387331960872) (lf 102816619585683) (lf 102816619585683)) (node (lf 1540295949585891350) (lf 7453151215494289850380) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16846315739) (lf 129755928952906) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190509587) (lf 6862873421732043227152) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001260044443) (lf 1080959575597350958) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 120956211920916) (lf 1925315) (lf 1925315)) (lf 17249018049)) (node (node (lf 14698373275) (lf 6862891440528599253016) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 7896161332227578953792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429734148749317144652) (lf 129754720993336) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3309875))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999399) (lf 9150404801462079504412) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843385361) (lf 120955406614536) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980549845) (lf 8117450201319434911804) (lf 16980549845) (lf 16980549845))) (node (node (lf 13892722831) (lf 138551552344104) (lf 13892722831) (lf 13892722831)) (node (lf 1548437) (lf 1135012667535654952) (lf 1548437) (lf 1548437)) (node (lf 121510733439179) (lf 134149814779916) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 129757136912476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14295441557) (lf 9297861653864642740240) (lf 14295441557) (lf 14295441557)) (node (lf 16980091067) (lf 9150449851752004452406) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 129752305074196) (lf 15638257863) (lf 15638257863)) (lf 3178765)) (node (node (lf 85837127663781805736230924) (lf 981868287690604568) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12101532530700077023240) (lf 954876376337989704) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16175194347) (lf 120959433146436) (lf 16175194347) (lf 16175194347)) (lf 3506497))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400973) (lf 981870486714122268) (lf 1400973) (lf 1400973)) (node (lf 133605361361107) (lf 8117414143935113560072) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577650871) (lf 7674755369545411149892) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035389081661512728584) (lf 107215269199936) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1107986675685277846) (lf 954876376337989672) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718605901) (lf 7674728317161321299980) (lf 68725718605901) (lf 68725718605901)) (lf 9445872513900345131228)) (node (node (lf 7896026202252887867526) (lf 8855220860888101011472) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1441222253865304096) (lf 9298023806540972556346) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 108807456308923179341512744) (lf 129753513033766) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375385)) (node (node (lf 270363) (lf 837753098675372056) (lf 270363) (lf 270363)) (node (lf 44535388921869) (lf 1080980466318344268) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577380161132323242064) (lf 120960372670546) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3162443))) (node (node (node (lf 13624254603) (lf 116561319460899) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 9298275991627431346204) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 8707800026287440527368) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410315284712) (lf 9003056050843736145988) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3422724115) (lf 116561319460940) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 1117024657037197352) (lf 16711622839) (lf 16711622839)) (node (lf 1135028616763703452) (lf 8707800028486463782924) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2056431)) (node (node (lf 828750302635278484) (lf 954842291477479440) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1613893) (lf 105558217130048) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 107764085456946) (lf 16846266603) (lf 16846266603)) (lf 3522847)) (node (node (lf 4362346525) (lf 981868287690899480) (lf 4362346525) (lf 4362346525)) (node (lf 100344827939109294114947140) (lf 6936606350433440595976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852679251) (lf 103366441533496) (lf 7852679251) (lf 7852679251)) (lf 3293523)))) (node (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 56628540137479) (lf 1080949679992406044) (lf 56628540137479) (lf 56628540137479)) (node (lf 1071971074416623758) (lf 7453250292487068925960) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13724918087124272316500) (lf 115461069619256) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537279629) (lf 963877533110681628) (lf 10537279629) (lf 10537279629)) (node (lf 1515699) (lf 981886979388424232) (lf 1515699) (lf 1515699)) (node (lf 118211661586583) (lf 8560036924712169029644) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 9003074068540780544074) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981046451145187346) (lf 7600743184681767469072) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1126003273486385306) (lf 7896161322331974303790) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7852597349) (lf 6936804515414115024916) (lf 7852597349) (lf 7852597349)) (lf 3162371)) (node (node (lf 51131384569883) (lf 7822122132363240767512) (lf 51131384569883) (lf 51131384569883)) (node (lf 1035941177349128326) (lf 8855419045659984740416) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091627) (lf 111063291478076) (lf 139104396091627) (lf 139104396091627)) (lf 3506487))) (node (node (node (lf 13355835527) (lf 3228021) (lf 13355835527) (lf 13355835527)) (node (lf 1333122668064743432) (lf 8855274910680699322396) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 16174948497) (lf 6936777487219280986120) (lf 16174948497) (lf 16174948497)) (node (lf 8121147479) (lf 8117477222917199183932) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 95662612267043) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 117653516124200) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 7453313345080875483148) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 9003074085033454960744) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691192343) (lf 864770297587630096) (lf 3691192343) (lf 3691192343)) (node (lf 1581245) (lf 1080963973643829302) (lf 1581245) (lf 1581245)) (node (lf 16577781959) (lf 101166210285606) (lf 16577781959) (lf 16577781959)) (lf 3326221)) (node (node (lf 121506572230797) (lf 783709902878392344) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233316286277107722) (lf 981901273039798344) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 1622086) (lf 16040943823) (lf 16040943823)) (lf 3195205))) (node (node (node (lf 83572548509830) (lf 3441021) (lf 83572548509830) (lf 83572548509830)) (node (lf 1548429) (lf 927827290380402716) (lf 1548429) (lf 1548429)) (node (lf 8929188018558074372242) (lf 7453367386077380771848) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306077753) (lf 8707773037675025088580) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114908697059465) (lf 927848738507571264) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953558569) (lf 1135020364117164072) (lf 35737953558569) (lf 35737953558569)) (node (lf 51132995575837) (lf 8707745985290935238668) (lf 51132995575837) (lf 51132995575837)) (lf 9335178535360133824700)) (node (node (lf 10330320810210796666888) (lf 9150404794865009737744) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1153027620096901280) (lf 1135009369000837178) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 136355549880550) (lf 1392682) (lf 136355549880550) (lf 136355549880550)) (lf 3490073)) (node (node (lf 221199) (lf 864774696439644184) (lf 221199) (lf 221199)) (node (lf 59929625469003) (lf 1135039055815114828) (lf 59929625469003) (lf 59929625469003)) (node (lf 132507192107217) (lf 1900648) (lf 132507192107217) (lf 132507192107217)) (lf 3375437))) (node (node (node (lf 13624369291) (lf 107212048007184) (lf 13624369291) (lf 13624369291)) (node (lf 130853629116558) (lf 954858784151683112) (lf 130853629116558) (lf 130853629116558)) (node (lf 134705007206611) (lf 9002956938666584981512) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153058410315186360) (lf 8707773038774536716358) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10403094675) (lf 954876383787122766) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 7822239238048180518958) (lf 16711622809) (lf 16711622809)) (node (lf 14765654176) (lf 129751768203276) (lf 14765654176) (lf 14765654176)) (lf 8658067577)) (node (node (lf 1269787) (lf 927820693310636048) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 1080969471201968192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 127555295051826) (lf 16040943787) (lf 16040943787)) (lf 3424553)) (node (node (lf 10805813401) (lf 8855364980474223640600) (lf 10805813401) (lf 10805813401)) (node (lf 1695823) (lf 7748263089678137262088) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 7305793459875714990136) (lf 16846332147) (lf 16846332147)) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 12953329817) (lf 9298275989428408090648) (lf 12953329817) (lf 12953329817)) (node (lf 12322920481182758518798) (lf 81372987424776) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16846315731) (lf 8117450199120411656248) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143932939) (lf 107212584845336) (lf 42333143932939) (lf 42333143932939)) (node (lf 11289920813158002606098) (lf 100060390408232) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510330671253) (lf 8707854069482969071624) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615707) (lf 129755660517446) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 1080980471888609364) (lf 12013756563) (lf 12013756563)) (node (lf 67624059232307) (lf 8855301942174068244526) (lf 67624059232307) (lf 67624059232307)) (node (lf 827427) (lf 91269397528596) (lf 827427) (lf 827427)) (lf 8657969217)) (node (node (lf 10537361547) (lf 9150512881256066826256) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 963875879145537600) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 108863999754296) (lf 1941613) (lf 1941613)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3260781) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298439) (lf 7822203199355556839452) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535523155985) (lf 8707628889501600137224) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712114419) (lf 8707854095871248138296) (lf 16712114419) (lf 16712114419))) (node (node (lf 3154255887) (lf 13086818344) (lf 3154255887) (lf 3154255887)) (node (lf 2007219) (lf 105558217064488) (lf 2007219) (lf 2007219)) (node (lf 135254360244374) (lf 111060070252556) (lf 135254360244374) (lf 135254360244374)) (node (lf 70926889558077) (lf 8707908152260916215888) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10268876947) (lf 9150269686876188377104) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860061) (lf 9298239972726016966702) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 7453367392674450538516) (lf 1892455) (lf 1892455)) (lf 3260675)) (node (node (lf 51131384569877) (lf 837753097467265048) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729796874311) (lf 113254932774984) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 127555966140476) (lf 1957999) (lf 1957999)) (lf 3178813))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 8043645193033766928412) (lf 11745452171) (lf 11745452171)) (node (lf 63228026200147) (lf 8560117987306438590472) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130791) (lf 127555966140476) (lf 16712130791) (lf 16712130791))) (node (node (lf 44531361898509) (lf 878307492667850806) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107957927) (lf 113254932774952) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820241050) (lf 8707691942095406694412) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 141304224719069)) (node (node (lf 12282175639) (lf 981863889644093456) (lf 12282175639) (lf 12282175639)) (node (lf 1548445) (lf 8855392018564662329398) (lf 1548445) (lf 1548445)) (node (lf 66527500754985) (lf 1359910) (lf 66527500754985) (lf 66527500754985)) (lf 3490065)) (node (node (lf 121506572181645) (lf 819738699897421848) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314768011) (lf 1080983764853276744) (lf 129207314768011) (lf 129207314768011)) (node (lf 8855513644349823500462) (lf 120959835799626) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162439))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 1116978477548535836) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 9002893888271801679880) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259417144) (lf 115461874925636) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 720655664502898824) (lf 1116999922857476160) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136281) (lf 981902372551442472) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 111060070252556) (lf 14832853149) (lf 14832853149)) (lf 1007727)) (node (node (lf 84122774184073) (lf 864770298124697616) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 1116994970222952506) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 103365502009386) (lf 7449976939) (lf 7449976939)) (lf 3473693)) (node (node (lf 1319055) (lf 83567984574488) (lf 1319055) (lf 1319055)) (node (lf 44535388872717) (lf 9298239993616737894484) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419314385) (lf 134155183489116) (lf 141303419314385) (lf 141303419314385)) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 1581217) (lf 864776894657396764) (lf 1581217) (lf 1581217)) (node (lf 131405666967751) (lf 81372987424776) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 108863999754296) (lf 2007157) (lf 2007157))) (node (node (lf 9887797105876965343236) (lf 878307490923020316) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308953267) (lf 1080963973643681832) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653250196) (lf 81373255860236) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980599019) (lf 8707800062571324244042) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 684626310882066448) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446215706) (lf 1116988373153153070) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1990887) (lf 103364025614356) (lf 1990887) (lf 1990887)) (lf 17249050817)) (node (node (lf 14698111123) (lf 9298239956233342550032) (lf 14698111123) (lf 14698111123)) (node (lf 56630687899719) (lf 1135012667535753280) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129722662989) (lf 1507384) (lf 62129722662989) (lf 62129722662989)) (lf 3162419))) (node (node (node (lf 4764803079) (lf 3408241) (lf 4764803079) (lf 4764803079)) (node (lf 126456052375686) (lf 7084369465202851627036) (lf 126456052375686) (lf 126456052375686)) (node (lf 62127843418185) (lf 107761266884616) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104933028053) (lf 7453367414664683094076) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731956875) (lf 113262784528424) (lf 9731956875) (lf 9731956875)) (node (lf 16443220153) (lf 981890277923356712) (lf 16443220153) (lf 16443220153)) (node (lf 50033349713947) (lf 120955675049996) (lf 50033349713947) (lf 50033349713947)) (node (lf 68726792364093) (lf 134154512400466) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14295408787) (lf 7084252365015470014480) (lf 14295408787) (lf 14295408787)) (node (lf 12953559227) (lf 864791189114060854) (lf 12953559227) (lf 12953559227)) (node (lf 6912794663) (lf 8707773011286746021908) (lf 6912794663) (lf 6912794663)) (lf 3326211)) (node (node (lf 85837127663781805736280084) (lf 927825091356852248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535120437257) (lf 131948912148552) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584210991) (lf 111063828348996) (lf 7584210991) (lf 7584210991)) (lf 3408193))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 22541666230281) (lf 22541666230281)) (node (lf 15771984011) (lf 85767007830044) (lf 15771984011) (lf 15771984011)) (node (lf 102158438020455122562727954) (lf 7674692286165279014920) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 108864805060676) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907356971112272592904) (lf 102259682205754) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135801968320663) (lf 131948912148520) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294605) (lf 103363488743436) (lf 51133398294605) (lf 51133398294605)) (lf 139104664527069)) (node (node (lf 12282159239) (lf 783705504831881232) (lf 12282159239) (lf 12282159239)) (node (lf 1441187618913452064) (lf 7822284280641524072506) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 66528037642281) (lf 101166210285606) (lf 66528037642281) (lf 66528037642281)) (lf 3277077)) (node (node (lf 8117414157133615939724) (lf 9297978751853001097240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1053962173196812426) (lf 954876376337989708) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111225898279995991999184976) (lf 127557308317776) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3375433))) (node (node (node (lf 5033517067) (lf 3539327) (lf 5033517067) (lf 5033517067)) (node (lf 1360147563759878158) (lf 9298113862040845713436) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 64327135158293) (lf 8707773004689676255240) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283625) (lf 134153572876356) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 936836693155233928) (lf 131948912115779) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524279021593) (lf 1080983764853276712) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832803997) (lf 9002920912068589207564) (lf 14832803997) (lf 14832803997)) (lf 2105591)) (node (node (lf 101715631349897) (lf 9150449830861283524624) (lf 101715631349897) (lf 101715631349897)) (node (lf 1630403) (lf 9150566947541339553850) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 8707908131370195288106) (lf 7449960491) (lf 7449960491)) (lf 3440927)) (node (node (lf 87971266216078) (lf 1134990677303164952) (lf 87971266216078) (lf 87971266216078)) (node (lf 51132458639373) (lf 6272523563778688778248) (lf 51132458639373) (lf 51132458639373)) (node (lf 1153054011731837136) (lf 103366038880306) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3539279)))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 954848888546983964) (lf 1368103) (lf 1368103)) (node (lf 1071971074416656582) (lf 93467615510536) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 68727597867093) (lf 8707773031077955321912) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321394720907) (lf 107212853313564) (lf 86321394720907) (lf 86321394720907)) (node (lf 133602945163411) (lf 102259413696552) (lf 133602945163411) (lf 133602945163411)) (node (lf 1540295949585793046) (lf 8707529812508821061644) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16846315707) (lf 134153975529546) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190542357) (lf 7084234350616960499728) (lf 46731190542357) (lf 46731190542357)) (node (lf 846779546229620890) (lf 1116988373153185838) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990851) (lf 127553281785876) (lf 1990851) (lf 1990851)) (lf 2105585)) (node (node (lf 8043618171440365453450) (lf 7084252369413516525592) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 8855392024062220468288) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408012) (lf 134152767569976) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3326259))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 837755297430192156) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716465226405969936) (lf 127552476479496) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1135043461982863572) (lf 8707746011679214305340) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11745222795) (lf 878301994572759086) (lf 11745222795) (lf 11745222795)) (node (lf 2007229) (lf 5100863528) (lf 2007229) (lf 2007229)) (node (lf 138003542139091) (lf 7231925394598193938444) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 134155183489116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14295474325) (lf 783705503087001616) (lf 14295474325) (lf 14295474325)) (node (lf 12685107357) (lf 9298023804341949300790) (lf 12685107357) (lf 12685107357)) (node (lf 15638257831) (lf 134150351650836) (lf 15638257831) (lf 15638257831)) (lf 3244301)) (node (node (lf 86322065875085) (lf 1080947480969150488) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 1080977167783411784) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 127556503011396) (lf 16175194343) (lf 16175194343)) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 3375485) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1941675) (lf 1080949679992668188) (lf 1941675) (lf 1941675)) (node (lf 133605361377491) (lf 8560136001704948105224) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 7748542345840383574084) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035389081661512712200) (lf 105558217064483) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1107986675685179542) (lf 981897974504865832) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398229021) (lf 107761535320076) (lf 51133398229021) (lf 51133398229021)) (lf 9445872513900345131196)) (node (node (lf 1253401) (lf 9150368766067990708240) (lf 1253401) (lf 1253401)) (node (lf 1441222253865271328) (lf 102259682246714) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 108807751456828358694338600) (lf 101166478721066) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408153)) (node (node (lf 270359) (lf 7822257240352062128152) (lf 270359) (lf 270359)) (node (lf 51132458688581) (lf 1117009263874179148) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323209296) (lf 127557442535506) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3195211))) (node (node (node (lf 11476787339) (lf 878287698908119056) (lf 11476787339) (lf 11476787339)) (node (lf 96218677297294) (lf 864786790262095912) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327135043605) (lf 115457848393736) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302812360888) (lf 9003074065242245660740) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570207763) (lf 117660831105100) (lf 5570207763) (lf 5570207763)) (node (lf 136901614297241) (lf 1135039055815114792) (lf 136901614297241) (lf 136901614297241)) (node (lf 17248788689) (lf 115458116829196) (lf 17248788689) (lf 17248788689)) (lf 2023663)) (node (node (lf 828746454143238280) (lf 1080943082922901520) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734412161093) (lf 927847081589669952) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726091) (lf 111062620389426) (lf 15906726091) (lf 15906726091)) (lf 3162407)) (node (node (lf 2214797329) (lf 1080947480969445400) (lf 2214797329) (lf 2214797329)) (node (lf 100344237589254090412032012) (lf 7231754255613330292744) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852679219) (lf 8117414170323392626744) (lf 7852679219) (lf 7852679219)) (lf 3424597)))) (node (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1116978477548240924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071970524325265550) (lf 7674611221371986198536) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13724936101522781798484) (lf 9002956965054864048184) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85771571798154) (lf 981891931620196380) (lf 85771571798154) (lf 85771571798154)) (node (lf 12416606357) (lf 1080966172666970152) (lf 12416606357) (lf 12416606357)) (node (lf 135804116066455) (lf 93467883945996) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 115462680232016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981044251920580612) (lf 7822104113566684741648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126002723126591642) (lf 8043735274921919152174) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047258181) (lf 101165002326036) (lf 7047258181) (lf 7047258181)) (lf 3187075)) (node (node (lf 18143888187405) (lf 9150287705672744402968) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575395639430) (lf 9298140903429819285568) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177963) (lf 114361826410556) (lf 16175177963) (lf 16175177963)) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 9150422815860589019164) (lf 1400875) (lf 1400875)) (node (lf 131955422773392) (lf 7231925392399170682888) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121147447) (lf 8707773033276978577468) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 95662612439086) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 119852807815208) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139035) (lf 7674674273965792755724) (lf 138003542139035) (lf 138003542139035)) (lf 139105067180253)) (node (node (lf 5838675991) (lf 79169669365776) (lf 5838675991) (lf 5838675991)) (node (lf 12953559197) (lf 1116992771199664182) (lf 12953559197) (lf 12953559197)) (node (lf 16577781927) (lf 103365233573926) (lf 16577781927) (lf 16577781927)) (lf 3375377)) (node (node (lf 88521223348365) (lf 783709903146827800) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233317385788735498) (lf 1080980466318344264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 120959567364166) (lf 16040943791) (lf 16040943791)) (lf 3227973))) (node (node (node (lf 9664798854) (lf 3473789) (lf 9664798854) (lf 9664798854)) (node (lf 1941693) (lf 954848888547278876) (lf 1941693) (lf 1941693)) (node (lf 8929206032956583854226) (lf 7748515291257270468616) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259515496) (lf 9002920942854914785348) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88520417976457) (lf 954870336271843392) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558553) (lf 981901273039798312) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 9002893890470824935436) (lf 68725718556701) (lf 68725718556701)) (lf 9445872510601273245884)) (node (node (lf 10330428900450345598996) (lf 7084387473004291375120) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 140750441906336) (lf 954865381221695546) (lf 140750441906336) (lf 140750441906336)) (node (lf 16108036326) (lf 120957688315946) (lf 16108036326) (lf 16108036326)) (lf 3522841)) (node (node (lf 188431) (lf 7822284261949826400280) (lf 188431) (lf 188431)) (node (lf 51132458688525) (lf 9150666037728258162766) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507192074449) (lf 1933420) (lf 132507192074449) (lf 132507192074449)) (lf 3391821))) (node (node (node (lf 13624500363) (lf 954870333050617872) (lf 13624500363) (lf 13624500363)) (node (lf 1071952929991475342) (lf 1080959575597105192) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510330785941) (lf 120955406614536) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410180968632) (lf 114362497499206) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013707411) (lf 963886881576763476) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184537) (lf 7822257252446690033710) (lf 136902151184537) (lf 136902151184537)) (node (lf 17181671584) (lf 134149814779916) (lf 17181671584) (lf 17181671584)) (lf 8658067569)) (node (node (lf 3959660571) (lf 954842291477512208) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115941660810297348) (lf 1116998268757803072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846250187) (lf 129754318340146) (lf 16846250187) (lf 16846250187)) (lf 3457321)) (node (node (lf 10805813393) (lf 8855392002071987912728) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 76974940848136) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 7453367412465659838520) (lf 16443662547) (lf 16443662547)) (lf 3473751))))) (node (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 1319065) (lf 783712100156768284) (lf 1319065) (lf 1319065)) (node (lf 114912858300615) (lf 6936642379230459625480) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315699) (lf 8560172056890246201400) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559941) (lf 954870333587488792) (lf 15944059559941) (lf 15944059559941)) (node (lf 11289920815357025861650) (lf 100060658843688) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098999269653364932) (lf 9003001974662858768392) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389615675) (lf 134153707094086) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 1117009268907638868) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 95662612480046) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 91269397528596) (lf 942187) (lf 942187)) (lf 17249050873)) (node (node (lf 12550643867) (lf 8855391997673941401616) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 981890277923455040) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930667) (lf 111063023042616) (lf 68727060930667) (lf 68727060930667)) (lf 3326251))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 100067236438150) (lf 8855220867485170778140) (lf 100067236438150) (lf 100067236438150)) (node (lf 62127843434569) (lf 97865662087176) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104664576213) (lf 9003002001051137835064) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301739535) (lf 5100601379) (lf 5301739535) (lf 5301739535)) (node (lf 16443138197) (lf 927847081589604392) (lf 16443138197) (lf 16443138197)) (node (lf 1108003719927611542) (lf 114358605185036) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329366109) (lf 120960372670546) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 117108257235091) (lf 9297843639466133225488) (lf 117108257235091) (lf 117108257235091)) (node (lf 68723839311901) (lf 9298276001523035996206) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 107762072190996) (lf 7047274567) (lf 7047274567)) (lf 3285391)) (node (node (lf 51131384569869) (lf 864774695634141208) (lf 51131384569869) (lf 51131384569869)) (node (lf 44535120453641) (lf 116553870311496) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211051) (lf 129754989428796) (lf 7584211051) (lf 7584211051)) (lf 3277117))) (node (node (node (lf 22541129293831) (lf 3424633) (lf 22541129293831) (lf 22541129293831)) (node (lf 15772016811) (lf 8855301932278463594524) (lf 15772016811) (lf 15772016811)) (node (lf 50033483997203) (lf 7231970428395444469768) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712130775) (lf 134153036005436) (lf 16712130775) (lf 16712130775))) (node (node (lf 44531361898505) (lf 954870335600754742) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107859607) (lf 116553870311464) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820175514) (lf 7231970430594467725324) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 141304224653533)) (node (node (lf 14429659287) (lf 1080943082922639376) (lf 14429659287) (lf 14429659287)) (node (lf 2072765) (lf 9150539923744552026166) (lf 2072765) (lf 2072765)) (node (lf 62129454227497) (lf 127554489745446) (lf 62129454227497) (lf 62129454227497)) (lf 3522833)) (node (node (lf 6936696433977169445004) (lf 819738700165857304) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053962173398212802) (lf 1117024657037197384) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 129755928952906) (lf 1974385) (lf 1974385)) (lf 3211591))) (node (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 1134992876326453276) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995624981) (lf 108860778528776) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710125199416) (lf 120959433146436) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 7674566190327676371080) (lf 1135014321366990912) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737953443865) (lf 1080981565829988392) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766869) (lf 8117477196528920117260) (lf 139103053766869) (lf 139103053766869)) (lf 974959)) (node (node (lf 101715094462601) (lf 864770298393133072) (lf 101715094462601) (lf 101715094462601)) (node (lf 614467) (lf 1135009369000869946) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 107763548586026) (lf 7315742795) (lf 7315742795)) (lf 3490077)) (node (node (lf 1269911) (lf 954846689523990552) (lf 1269911) (lf 1269911)) (node (lf 51132727140365) (lf 9298276037806919712880) (lf 51132727140365) (lf 51132727140365)) (node (lf 9445818464107210014928) (lf 129757942218856) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 85766739132444) (lf 319523) (lf 319523)) (node (lf 114912858267791) (lf 8117233999950018412552) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867123) (lf 8560181064089500958776) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887797112474236461066) (lf 107212853280796) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12550824083) (lf 1116992771199516712) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 6789068428839538032652) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 8117513259410799607882) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944596496403) (lf 6420151563962208682000) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816351084699) (lf 1135002771931070510) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 107762072190996) (lf 1892547) (lf 1892547)) (lf 17249018097)) (node (node (lf 12550627467) (lf 702645107438092312) (lf 12550627467) (lf 12550627467)) (node (lf 47833655336967) (lf 7822347334334842257472) (lf 47833655336967) (lf 47833655336967)) (node (lf 68727060930637) (lf 120958627840056) (lf 68727060930637) (lf 68727060930637)) (lf 3227955))) (node (node (node (lf 4765048839) (lf 3441009) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652230) (lf 819740898920677404) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388905489) (lf 111059801817096) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980582645) (lf 7674728343549600366652) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956871) (lf 116561319460904) (lf 9731956871) (lf 9731956871)) (node (lf 1515669) (lf 1080969471201902632) (lf 1515669) (lf 1515669)) (node (lf 12765696388745191374874) (lf 127552744914956) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 114852675792889672658419804) (lf 8707854110164899299410) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537345173) (lf 702640711539064848) (lf 10537345173) (lf 10537345173)) (node (lf 1548475) (lf 7822284278442500816950) (lf 1548475) (lf 1548475)) (node (lf 16040927463) (lf 115458653700116) (lf 16040927463) (lf 16040927463)) (lf 3211529)) (node (node (lf 85837127663781805736280076) (lf 954846689523728408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 136347495530568) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960527) (lf 114362363281476) (lf 7449960527) (lf 7449960527)) (lf 3440961))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944579064422538) (lf 927827290380369948) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410953392339) (lf 7748479262460251439112) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781975) (lf 8117459212916736180292) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389073414974177288) (lf 107214866579514) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 828762948696850582) (lf 136347495530536) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718605909) (lf 7305793435686459179020) (lf 68725718605909) (lf 68725718605909)) (lf 139104664395965)) (node (node (lf 14429642887) (lf 783705505100316688) (lf 14429642887) (lf 14429642887)) (node (lf 1441222253865304120) (lf 8855301948771138011194) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 62129453998121) (lf 103365233573926) (lf 62129453998121) (lf 62129453998121)) (lf 3293461)) (node (node (lf 8117414155484147122316) (lf 7084387477402337886232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535388921925) (lf 1080977167783411788) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380161132323242088) (lf 129756331606096) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3424585))) (node (node (node (lf 9597722763) (lf 107215269134371) (lf 9597722763) (lf 9597722763)) (node (lf 1360147563759845390) (lf 9150666010240467468316) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 64327672045637) (lf 114358336749576) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641238713) (lf 8707854102468317904964) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 936836693155217544) (lf 136352529055816) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12953526455) (lf 1117012562409111592) (lf 12953526455) (lf 12953526455)) (node (lf 16980353181) (lf 114358605185036) (lf 16980353181) (lf 16980353181)) (lf 2105583)) (node (node (lf 6789122479188201341064) (lf 9298023783451228373008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1663171) (lf 9298239979323086733370) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 101167015591986) (lf 7181262891) (lf 7181262891)) (lf 3473695)) (node (node (lf 2214830105) (lf 927825091357147160) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 76974940848136) (lf 59928551661581) (lf 59928551661581)) (node (lf 1153054011731804368) (lf 107764085456946) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3244369)))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 963856087935942684) (lf 30239724216359) (lf 30239724216359)) (node (lf 936862535504150670) (lf 6936741458422261956616) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 66528306045013) (lf 114361557975096) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9731940491) (lf 927848736091652124) (lf 9731940491) (lf 9731940491)) (node (lf 1089973376620322962) (lf 102259682132008) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12618104419007622332438) (lf 6789149493632830849036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16846250203) (lf 8707854105766852788298) (lf 16846250203) (lf 16846250203))) (node (node (lf 46730922074117) (lf 684626313029550096) (lf 46730922074117) (lf 46730922074117)) (node (lf 1126003273486450858) (lf 1135002771931103278) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 133056612319426) (lf 129752305074196) (lf 133056612319426) (lf 133056612319426)) (lf 17248952513)) (node (node (lf 1286173) (lf 702645109585575960) (lf 1286173) (lf 1286173)) (node (lf 1035945575865442498) (lf 9150539929242110165056) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788191944845590604) (lf 107764756545596) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3539313) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999369) (lf 837755297698627612) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174948559) (lf 129751499767816) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 108864268189756) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 878304193596047406) (lf 13892706443) (lf 13892706443)) (node (lf 2007189) (lf 113254932742184) (lf 2007189) (lf 2007189)) (node (lf 121510733439131) (lf 6936804511016068513804) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792886373586534460) (lf 129757942218856) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 954848893111279762) (lf 819734300642836496) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16980091067) (lf 100060658991158) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 8707628905994274553894) (lf 16040911047) (lf 16040911047)) (lf 3260685)) (node (node (lf 103914386186389) (lf 1116976278524985368) (lf 103914386186389) (lf 103914386186389)) (node (lf 50033081294923) (lf 1117005965339246664) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 129755526299716) (lf 16175194319) (lf 16175194319)) (lf 3547567))) (node (node (node (lf 84122371432583) (lf 3391869) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906349227) (lf 1116978477548503068) (lf 15906349227) (lf 15906349227)) (node (lf 8929206034056162730178) (lf 8707709954294892953608) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 111063828348996) (lf 2039929) (lf 2039929))) (node (node (lf 79724190736521) (lf 105558217089088) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107986125593821334) (lf 1080977167783411752) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605853) (lf 8117450174931155845132) (lf 68725718605853) (lf 68725718605853)) (lf 9445872513900345000124)) (node (node (lf 31337759285257) (lf 9297942718657935556624) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115490054304) (lf 1080966172667084858) (lf 106115490054304) (lf 106115490054304)) (node (lf 136905372803303) (lf 103365502009386) (lf 136905372803303) (lf 136905372803303)) (lf 3424537)) (node (node (lf 270351) (lf 9297996766251510611992) (lf 270351) (lf 270351)) (node (lf 59928551710789) (lf 1135023662652096588) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132188991568) (lf 134154512400466) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3293515))) (node (node (node (lf 13624270987) (lf 79169333821456) (lf 13624270987) (lf 13624270987)) (node (lf 130853629149350) (lf 95662343831592) (lf 130853629149350) (lf 130853629149350)) (node (lf 12544308438262509879364) (lf 8117513223126915891208) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153058410315284664) (lf 111063962566726) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570453523) (lf 131954482479180) (lf 5570453523) (lf 5570453523)) (node (lf 12953526425) (lf 1135043453861691432) (lf 12953526425) (lf 12953526425)) (node (lf 14832771233) (lf 120955675049996) (lf 14832771233) (lf 14832771233)) (lf 140754267586798)) (node (node (lf 828750302635278472) (lf 1116971880478736400) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97926681115943860034904130) (lf 954868679756546112) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906726059) (lf 1458226) (lf 15906726059) (lf 15906726059)) (lf 3211559)) (node (node (lf 4362346521) (lf 1116976278525280280) (lf 4362346521) (lf 4362346521)) (node (lf 100344827939109294114947084) (lf 7305541231908302716936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7718199347) (lf 8707709980683172020280) (lf 7718199347) (lf 7718199347)) (lf 3359063)))) (node (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 1134992876326158364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 7748398197666958622728) (lf 1712209) (lf 1712209)) (node (lf 13724936103172250566740) (lf 127555697705016) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1171471) (lf 107214597963816) (lf 1171471) (lf 1171471)) (node (lf 1548467) (lf 1116994970222805032) (lf 1548467) (lf 1548467)) (node (lf 135254360342726) (lf 101164465455116) (lf 135254360342726) (lf 135254360342726)) (node (lf 2072701) (lf 127557308317776) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046450943836164) (lf 7895891089861657165840) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548349) (lf 8855392014166615818286) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 8117396136133673811988) (lf 7852630117) (lf 7852630117)) (lf 3195139)) (node (node (lf 33537319477269) (lf 9297861658262689251352) (lf 33537319477269) (lf 33537319477269)) (node (lf 44535120453701) (lf 9150666030031676768320) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484331) (lf 115461338054716) (lf 16980484331) (lf 16980484331)) (lf 3391803))) (node (node (node (lf 13355901063) (lf 3309941) (lf 13355901063) (lf 13355901063)) (node (lf 10994736874783047434250) (lf 864776895194464284) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 7231952413996934955016) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 114361826410556) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842263877932630150) (lf 927848737299611694) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437233557518980268054) (lf 131948912115752) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 120410684874907) (lf 101164465455116) (lf 120410684874907) (lf 120410684874907)) (lf 139105067180221)) (node (node (lf 5838921751) (lf 79169937801232) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 1135007169977581622) (lf 16980123837) (lf 16980123837)) (node (lf 15503777959) (lf 107763280150566) (lf 15503777959) (lf 15503777959)) (lf 3408145)) (node (node (lf 103914654638229) (lf 7822203197156533583896) (lf 103914654638229) (lf 103914654638229)) (node (lf 129207314800843) (lf 1117009263874179144) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 127556637229126) (lf 16040911055) (lf 16040911055)) (lf 3260741))) (node (node (node (lf 10201669766) (lf 3506557) (lf 10201669766) (lf 10201669766)) (node (lf 1941645) (lf 963856087936237596) (lf 1941645) (lf 1941645)) (node (lf 8929206034056095482002) (lf 107761266884616) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943288) (lf 114362363281476) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 114908697043081) (lf 963877535526600768) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524816023607) (lf 1080980466318344232) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718491165) (lf 7453376395475658784780) (lf 68725718491165) (lf 68725718491165)) (lf 1056891)) (node (node (lf 10330428896601853558792) (lf 837748700360425488) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140750441873568) (lf 963872580610654266) (lf 140750441873568) (lf 140750441873568)) (node (lf 16644907238) (lf 127554758180906) (lf 16644907238) (lf 16644907238)) (lf 3375389)) (node (node (lf 1288047087359016974) (lf 8855301930079440338968) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 59928551710733) (lf 8855401042256591503444) (lf 59928551710733) (lf 59928551710733)) (node (lf 141303419347177) (lf 1998964) (lf 141303419347177) (lf 141303419347177)) (lf 3457357))) (node (node (node (lf 7453250302387237781643) (lf 878287699444989976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1116988373152940072) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 127552476479496) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 8117504250012521594950) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 981901280086278228) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780440) (lf 864786790799114286) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 140752254009504) (lf 8707854071681992327180) (lf 140752254009504) (lf 140752254009504)) (lf 8658067521)) (node (node (lf 6107144219) (lf 1080943082922934288) (lf 6107144219) (lf 6107144219)) (node (lf 97926681115943859833552900) (lf 1135012667535720512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846250155) (lf 134152364916786) (lf 16846250155) (lf 16846250155)) (lf 3162411)) (node (node (lf 12953329821) (lf 9150539907251877609496) (lf 12953329821) (lf 12953329821)) (node (lf 44535523106831) (lf 8117197971152999383048) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662515) (lf 7674728341350577111096) (lf 16443662515) (lf 16443662515)) (lf 3490135))))) (node (node (node (node (node (lf 548875) (lf 3473755) (lf 548875) (lf 548875)) (node (lf 12953329809) (lf 819740897712603164) (lf 12953329809) (lf 12953329809)) (node (lf 131405666967755) (lf 7231790284410349322248) (lf 131405666967755) (lf 131405666967755)) (node (lf 16309182643) (lf 8707746009480191049784) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143965709) (lf 1116999920173121560) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550856883) (lf 954863182198259752) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653364884) (lf 8707908112678497615880) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8255135803) (lf 8707854103567829532742) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 1135023667417153620) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949035) (lf 954858784151896110) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 93468420816916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249050865)) (node (node (lf 14698127515) (lf 9298113855443775946768) (lf 14698127515) (lf 14698127515)) (node (lf 56630151028807) (lf 1080969471202000960) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129722712141) (lf 114361557975096) (lf 62129722712141) (lf 62129722712141)) (lf 3359023))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 126456052433063) (lf 9150368772665060474908) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535523123217) (lf 101164197019656) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980549875) (lf 8707908139066776682552) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154239495) (lf 5100822568) (lf 3154239495) (lf 3154239495)) (node (lf 1548473) (lf 954868679756480552) (lf 1548473) (lf 1548473)) (node (lf 1794139) (lf 115458116829196) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 127557442535506) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537312403) (lf 702640709391581200) (lf 10537312403) (lf 10537312403)) (node (lf 1423205656064114716) (lf 837769591349788726) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047274535) (lf 8707745989688981749780) (lf 7047274535) (lf 7047274535)) (lf 3293443)) (node (node (lf 85835946946058649289785356) (lf 83567715876888) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259986953) (lf 117653516157000) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211047) (lf 134153036005436) (lf 7584211047) (lf 7584211047)) (lf 3350935))) (node (node (node (lf 40133852209159) (lf 3449251) (lf 40133852209159) (lf 40133852209159)) (node (lf 12550758539) (lf 9150449837458353291292) (lf 12550758539) (lf 12550758539)) (node (lf 50033618214931) (lf 7305757404690416893960) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130743) (lf 8707854098070271393852) (lf 16712130743) (lf 16712130743))) (node (node (lf 44531361882121) (lf 1116999922186387510) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 117653516156968) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020317460381850) (lf 7453331359479384997900) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 141304224653501)) (node (node (lf 12282159251) (lf 1116971880478474256) (lf 12282159251) (lf 12282159251)) (node (lf 16980091037) (lf 864793387868880954) (lf 16980091037) (lf 16980091037)) (node (lf 66527500738601) (lf 134151559610406) (lf 66527500738601) (lf 66527500738601)) (lf 3178773)) (node (node (lf 8117288054694580748428) (lf 7822239225953552613400) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 981897982089117834) (lf 1135039055815114824) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856913489) (lf 134153975529546) (lf 62129856913489) (lf 62129856913489)) (lf 3260743))) (node (node (node (lf 5033271307) (lf 3441023) (lf 5033271307) (lf 5033271307)) (node (lf 1360112928808026126) (lf 8855364982673246896156) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 64327135158341) (lf 111059801817096) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554793) (lf 127556503011396) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 936828446616682632) (lf 116561319460936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524816023593) (lf 1117010363385823272) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733455517) (lf 8560199054298754662412) (lf 121510733455517) (lf 121510733455517)) (lf 1720445434587955310)) (node (node (lf 88520954912905) (lf 7822284257551779889168) (lf 88520954912905) (lf 88520954912905)) (node (lf 680003) (lf 8855392020763685584954) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 8707755008982864412714) (lf 7315742763) (lf 7315742763)) (lf 3522845)) (node (node (lf 1269903) (lf 1080947480969412632) (lf 1269903) (lf 1269903)) (node (lf 59928820162573) (lf 5460866824533992112136) (lf 59928820162573) (lf 59928820162573)) (node (lf 1153054011731837160) (lf 134155988795496) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3457359)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 85767007567900) (lf 352291) (lf 352291)) (node (lf 131405666967695) (lf 8559955857719852957704) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528306159701) (lf 7674755362948341383224) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9887797112474035109892) (lf 85767007526940) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16308986035) (lf 1135007169977434152) (lf 16308986035) (lf 16308986035)) (node (lf 1540295949585891398) (lf 7231790286609372577804) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16980598971) (lf 127556905664586) (lf 16980598971) (lf 16980598971))) (node (node (lf 46730922074131) (lf 6715299469142098378768) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001260109995) (lf 954858784151928878) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 1212436) (lf 1990891) (lf 1990891)) (lf 2105593)) (node (node (lf 14698111115) (lf 6420169582758764707864) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 8855365002464456196160) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408036) (lf 127555697705016) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277107))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174537) (lf 819740899189112860) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843418129) (lf 1114120) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712114389) (lf 107764756545596) (lf 16712114389) (lf 16712114389))) (node (node (lf 11745239183) (lf 136352529055784) (lf 11745239183) (lf 11745239183)) (node (lf 2007225) (lf 1116998268757737512) (lf 2007225) (lf 2007225)) (node (lf 12765696388745191309338) (lf 129751768203276) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 114852675792889672658419772) (lf 127558113624156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 117108525703317) (lf 702640711807500304) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685107357) (lf 8855301946572114755638) (lf 12685107357) (lf 12685107357)) (node (lf 16577798375) (lf 127553281785876) (lf 16577798375) (lf 16577798375)) (lf 3293449)) (node (node (lf 85837127663780156267462668) (lf 963853888912687128) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729796874249) (lf 138546787221576) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449731119) (lf 1605700) (lf 7449731119) (lf 7449731119)) (lf 3473729))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (node (lf 1548459) (lf 954848888547246108) (lf 1548459) (lf 1548459)) (node (lf 133605092925651) (lf 103363220307976) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781943) (lf 8707755023276515573828) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389081661512728588) (lf 954870335869190202) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1107986675685277862) (lf 138546787221544) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51133398294557) (lf 7453367388276404027404) (lf 51133398294557) (lf 51133398294557)) (lf 139104127525053)) (node (node (lf 14429905047) (lf 7822203192758487072784) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664571351072) (lf 9150449853951027707962) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 66527500509225) (lf 111061815083046) (lf 66527500509225) (lf 66527500509225)) (lf 3326229)) (node (node (lf 8117414157133615890572) (lf 837753098406936600) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 59928820162635) (lf 963886874261880908) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577312605488510992464) (lf 1720402) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3490121))) (node (node (node (lf 10403029131) (lf 13086851107) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 9298239962830412316700) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 8117504215927661133832) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956185273) (lf 8707908145663846449220) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1543675923) (lf 113262784528460) (lf 1543675923) (lf 1543675923)) (node (lf 12416639129) (lf 1135026961187029032) (lf 12416639129) (lf 12416639129)) (node (lf 139103053717661) (lf 8560226075896518934540) (lf 139103053717661) (lf 139103053717661)) (lf 2056439)) (node (node (lf 720660063086346376) (lf 79169938063376) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1728707) (lf 9298276008120105762874) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 103366038880306) (lf 16040960235) (lf 16040960235)) (lf 3490079)) (node (node (lf 2214830097) (lf 954846689524023320) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468941) (lf 6789032397843495747592) (lf 59929625468941) (lf 59929625468941)) (node (lf 1153054011597586640) (lf 127555295051826) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3162451)))) (node (node (node (node (lf 106662426919046) (lf 3342691) (lf 106662426919046) (lf 106662426919046)) (node (lf 56628540153895) (lf 981870486713860124) (lf 56628540153895) (lf 56628540153895)) (node (lf 1071971074416656526) (lf 7231889363602151653384) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13724936103172250681444) (lf 8707800052675719594040) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537246859) (lf 954870333855924252) (lf 10537246859) (lf 10537246859)) (node (lf 12685090995) (lf 954865381221548072) (lf 12685090995) (lf 12685090995)) (node (lf 135804116164807) (lf 91268860657676) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 8707908148962381332554) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980732527781374738436) (lf 684626313297985552) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126003273486450842) (lf 7822347324439237607470) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7315726437) (lf 134150351650836) (lf 7315726437) (lf 7315726437)) (lf 2105537)) (node (node (lf 15944730714125) (lf 702645109854011416) (lf 15944730714125) (lf 15944730714125)) (node (lf 963883583311200390) (lf 9298113881832055013440) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314358860) (lf 108864268189756) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3178869) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378440712) (lf 7822257242551085383708) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14027448465) (lf 134149546344456) (lf 14027448465) (lf 14027448465)) (node (lf 8121147495) (lf 111063291478076) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745222791) (lf 878307492130979886) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675520901268) (lf 116553870278696) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 138003542139083) (lf 7231952416195958210572) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 134155988795496) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237015) (lf 837748699420753936) (lf 1237015) (lf 1237015)) (node (lf 139100906021021) (lf 954863182198407222) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911015) (lf 97867675353126) (lf 16040911015) (lf 16040911015)) (lf 3293453)) (node (node (lf 121506572230805) (lf 1134990677302902808) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291179273090748661770) (lf 1135020364117164104) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 134153572876356) (lf 16175194287) (lf 16175194287)) (lf 3178821))) (node (node (node (lf 83572548509830) (lf 3416479) (lf 83572548509830) (lf 83572548509830)) (node (lf 15906201741) (lf 1134992876326420508) (lf 15906201741) (lf 15906201741)) (node (lf 8043744303020015894674) (lf 9002857859474782650376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528440295481) (lf 8117477227315245695044) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 114908697059469) (lf 107215269232704) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 1117005965339246632) (lf 1515577) (lf 1515577)) (node (lf 68725718556749) (lf 8560172032700990390284) (lf 68725718556749) (lf 68725718556749)) (lf 9445872513899808129212)) (node (node (lf 84626873552489231146975240) (lf 7084369458605781860368) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 140750441906360) (lf 1116994970222919738) (lf 140750441906360) (lf 140750441906360)) (node (lf 136355549880550) (lf 111062083518506) (lf 136355549880550) (lf 136355549880550)) (lf 3473689)) (node (node (lf 221207) (lf 864774696171208728) (lf 221207) (lf 221207)) (node (lf 42336231399437) (lf 1117024657037197388) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192107241) (lf 1802332) (lf 132507192107241) (lf 132507192107241)) (lf 3342667))) (node (node (node (lf 11476885643) (lf 878307490117713936) (lf 11476885643) (lf 11476885643)) (node (lf 130853629149326) (lf 95662612267048) (lf 130853629149326) (lf 130853629149326)) (node (lf 12544308438262509879316) (lf 8707809033486695284744) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1121531563521933496) (lf 8117477228414757322822) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10134659219) (lf 138551552344140) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 819750794793762862) (lf 16711688377) (lf 16711688377)) (node (lf 17181671632) (lf 127552744914956) (lf 17181671632) (lf 17181671632)) (lf 2105473)) (node (node (lf 828750302635262088) (lf 1134986279256653840) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 97926090784102505085681668) (lf 981890277923422272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040943819) (lf 120958225186866) (lf 16040943819) (lf 16040943819)) (lf 3375401)) (node (node (lf 4362346513) (lf 1134990677303197720) (lf 4362346513) (lf 4362346513)) (node (lf 100344827939109294114897932) (lf 7453115184498247565320) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577896691) (lf 9002857885863061717048) (lf 16577896691) (lf 16577896691)) (lf 3408215)))) (node (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 783712101901647900) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523156041) (lf 93467615510536) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104933028083) (lf 129754720993336) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973579) (lf 107214866432040) (lf 1140973579) (lf 1140973579)) (node (lf 12685041813) (lf 1135009369000722472) (lf 12685041813) (lf 12685041813)) (node (lf 118211594469526) (lf 103363488743436) (lf 118211594469526) (lf 118211594469526)) (node (lf 68727732084845) (lf 129756331606096) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182981046451145187332) (lf 8043465042451602014224) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35738222026781) (lf 9150539919346505515054) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 8560117993903508357140) (lf 7315693637) (lf 7315693637)) (lf 3219847)) (node (node (lf 33537050976269) (lf 783709901133512728) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259987013) (lf 9298239982621621616704) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980517101) (lf 1540156) (lf 16980517101) (lf 16980517101)) (lf 3440955))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 864776895462899740) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618231379) (lf 7305739390291907379208) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 115461338054716) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 954870335063883822) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968695318) (lf 136347495497768) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1126020867820241098) (lf 8117396131735627300876) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 139105067049149)) (node (node (lf 10268893331) (lf 954842291477217296) (lf 10268893331) (lf 10268893331)) (node (lf 12953559197) (lf 954863182198439990) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266164902) (lf 114360350015526) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440913)) (node (node (lf 121506840682645) (lf 9297942723055982067736) (lf 121506840682645) (lf 121506840682645)) (node (lf 120410416439435) (lf 1135023662652096584) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 114362765934666) (lf 16040911023) (lf 16040911023)) (lf 3293509))) (node (node (node (lf 10201727113) (lf 3539325) (lf 10201727113) (lf 10201727113)) (node (lf 15906349197) (lf 981870486714155036) (lf 15906349197) (lf 15906349197)) (node (lf 1744981) (lf 8117450172732132589576) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 8560226106682844512324) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 114909770817677) (lf 981891934036115520) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339772715033) (lf 1117009263874179112) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853205) (lf 108861046964236) (lf 14832853205) (lf 14832853205)) (lf 1056887)) (node (node (lf 10330428900450345598984) (lf 837748700628860944) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1597507) (lf 981886979388571706) (lf 1597507) (lf 1597507)) (node (lf 16644964585) (lf 129753781469226) (lf 16644964585) (lf 16644964585)) (lf 3391773)) (node (node (lf 1319067) (lf 9150449835259330035736) (lf 1319067) (lf 1319067)) (node (lf 51132727140421) (lf 8855419056655101018196) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507057856721) (lf 127558113624156) (lf 132507057856721) (lf 132507057856721)) (lf 3490125))) (node (node (node (lf 1155085) (lf 107212584583192) (lf 1155085) (lf 1155085)) (node (lf 32439284424723) (lf 1135002771930857512) (lf 32439284424723) (lf 32439284424723)) (node (lf 134704470319253) (lf 129751499767816) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615731) (lf 115462009143366) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013723795) (lf 1080980466318344227) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 864786791067549742) (lf 1531963) (lf 1531963)) (node (lf 17181573280) (lf 8707908114877520871436) (lf 17181573280) (lf 17181573280)) (lf 8658034801)) (node (node (lf 6107389979) (lf 1116971880478769168) (lf 6107389979) (lf 6107389979)) (node (lf 14228693186) (lf 927847081589702720) (lf 14228693186) (lf 14228693186)) (node (lf 15772246187) (lf 103366441533496) (lf 15772246187) (lf 15772246187)) (lf 3244331)) (node (node (lf 1319069) (lf 9298113859841822457880) (lf 1319069) (lf 1319069)) (node (lf 12322785372643846045710) (lf 8559919828922833928200) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16577880275) (lf 7748515317645549535288) (lf 16577880275) (lf 16577880275)) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p29589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4a7fbc04b184d3fd610080ea9fe706140e24ff18c320dec7f7c7bf1079277e07889de9fdb080c1ad4feb8e9a20f27f4c0371fc208a27f3c53b0a6619ca7f2c5990a293f8e347868905293f8605b80b3002d0dee1b0837a9fbf143400782289fbb191c7edc14305a13f6627484fa9faf34446d0819f195534b6696846b08ce3492696cd2d08e6398a7cecfd71f3a269c16d8a829f3b0b947ce4fd793ae2ca416f8aa088b30dbc22c4fd583e20c7c7e9c17b03553f460c780ab03d53f3e0bd8fcd087e2004401886310ae1d743fb81ab03a612423b3c7b50ecd3f360bf86871a0b10fc2564c978d1e0c52602c5330ab92ff66828d4d033e325a540c5b30b6214524e0c1430599211642388449343270454089a505ba2682540c2e905c62a024e0c2eb05c20b9c4e0487f97fa21fc17488a097fb0bac173888097cf30145fe81a3034a2f9a5fecc0d033e2ff27e5c5330ab130166028bf103423142675c3d507da33aa7e4c0ed0f6d277e1b0802302363db41bd44598c0e11624e4c9df13913f1e1b7836909113f160c1809703893f0e383859f0da53f0632684a29f7f36dc68b84691ba9238e102817088b3041c22c4887915e238c17288869f7b0db42bf85149f771434007822a9f73081438484fa9f6f077c0f2816c9f6b00cc02b4b31840a13ea3c2c7a70f09277e4ef82e505b62a324efcaaf05be2cc24e4c9c9136a0b644ef4fb381fa116a7d8c00f00ad3ebe7d58fad806608aa7d5c53b0a6e1bd27d4c24106290a0e10882829f4f07e40b64fa586de03f422c4fa38d1e0c5a5b1cb8914c60c7c5b14f338e0e3cca7d0c70b06b13e7e1b784589f3b270c16c89d6903b167428a472f903a20343974f9b8a66089a7ccc2031dbf0cf41ac47879dbe1e1a7cbc0a304d93e5634783189f2706140e54f9183f602640744f8f83fa0d527c6c2750b7716fc2dd851486ef0d841bb4f8b841e019411f4f898e2613fa7c2cf851cce0e9c7254f85875a0e847404f838e2e0d7267ecf831f0a33541ea8cfc9f0b3e0c7c283d319b13e1e1d6851b06f53e161ec8f8399d233941f48cce9f03309c0638c9c9eff1bbc37486789efb05142504f7b87b60f5c7364f7980423dca7bbc1df03ca05ba7bac20f00d608fa7b9c51f06f91efe40687be9ee3077c0f281748e9b20343a64f6f85d618627b6c7c10e9f1e9c3a74f6b8a12142c34d4ecf8a7a3b3a7b4c71704160d627b3c71704160d6a7b2c5ab014609aa415c6fb0d06163426886b30ba2215442b882a9ec702bc0744f618e160d6a7afc6fd069d3d76103835a8db7026404b86db006e005a7adc36107c2147c1bc4f238a3a3c8a7acc0ed0e8d3d5e73087050de939461048e509ea71c5c7a94f558cd219bc37a478b80d608f2076c84f0f15039e07681e301cd3d4e10584fe81cb02c407241778a2a187c2d0417382e607840bb4f518262122a7a7c10708b91cb639687b89e9b00741bc4293802e3b5414982d09e9701c41e34f4990c61e1a3afc8570ebd3d1e0a281749d173b7c3f04e618d161a2428a4e51815e03aa6dfc071079133c66e683d51b7d33466788e6119a23942678ce8b07ae0f546784e8b9d160fb46704f458af60f1434885149e8707640674f4182fa12ba668c3dd07aa334279fc5ab0ba53cf62d5821504d93b9605d8ee49e7701c41e544518d2211442614f39868e1b6279bc2150b5609b40ed82c09e6b1a1c0bf83089e6716c437a41cf89d613ea0e6c1cd03be073a78fc5071e3e1652798c47301e20472797c2e505be2caa428c20102e91cb6428872c9e5b037402d4f2b8b6e17aa33dc68f0de919de33d86eb0ced3ca638386d09e4f1fd443187509e4b1a941f785949e471a9c2ca4f218a0e3c7e40f884f10213c762b285909e3732f41eb8e109e33159c2c8474b83f205c2392c7bd0e4a1d2c08e4f1786f23c562ca8f138f76208641f88209e231a9c30d4f0f8e4a20ec30d4f0d8ca2053c16847d18fa2213c3db4f0b8b8a10ea784c16702c607aa783c521004611cc1be4f058bba175c37a4f0388d603cc08e4f018ca2053c2504eff904e1d2a77ec7d1109e1cc277dc6670cd61bd277cc1a107de024277bc13b0c72057c77ac6631de71d64407884a9de316d42f54eef8b6e09e2776c1390c760b04331879510c621022f7c36d1dd90b1629982c50b2f00ec11545938b2e14042c945e98bd21bb42f74eed8afe01ec1e44eeb8d2e0c52774c0f901ee07aa773c78b109e20da3eec5530ee71f743b94ee58b82105a75dc5c108351b6e0d981bb012e07ac07b8eba8db31b6437486da9d77026c00b81b303763aea771c03d002d1f2640687c89dc31b9c2e988611dbf218c41447c3909e1f4238dc71b0f851f7642788188fa720c43ee477d909e1df23e2c7c50fa53b761ec8db09db705140f5481b8a4a0e4238fc71f10351e3e392878e8f8b1c7c3e2477590a21dd23eacc9f04b632ba1c0c36907011ca639487d49db31e343bfc83f0efd1d0641887409daf05240a680169dab052c0a380169da7050409f80169da3028c0684ecf807e08aa766c79b10c6214a765c24304ed3b260f081e503953b1e0fc814302e93b160c1818707953b0e7618e1307da37ea761c3dd07ae381a760c3ed1c5506fe0db81bf03d53afe1cf83ad18c93af66d285c91b453aee01d81ea9d633aec67c83eb1d613aee1f683e919e9) (ReplayFast.packedGroup 6 0x309a094c1810252071a89ac14f094544ce7f0827889830dbc1b684c0a26302ec13c512f830a0722896c63f057d44ae0c581eaa2531c5c27e5127898a079c20b47678ece06b2892c7650f4141de0bd868520ee06b2891c7550ed144860be84aca23f0e0c1d850178176405a88ec08b22371ce43e047278e4e1e0a3dcc71f0f7144662db8277222f095c79550b783fe42da88ac3830829444e34b8249063144467b98016a21f391469084731c5d015e7b98056a21b1d543d68352a21714e41cd510986e63972883c18709c6072a882c0ab01d133c66788daca207044c0d4510186a243fe0d690fd8eca1ec287dc0a5019d43e62c68f30a0cf1c2483350f78e0e167c79550f58de241fa820c709208142e60bd90b8a1e706040c18016a1e3051425150b9864642e2877c13902bd3d861038f608edb1d043b650ed90061f8a875c8290ba143a62a6804f1f9d439e1c18402a1cb1ce441250e38e121a3c36b50e1995632841e98ca2a1bf0f5c6da50dd8c921bd286dc3b521b316bc20046018c021bd286bc71506b543562d7826aa17b061485e50d3876e1ca43b750d18042023a867d0cf07d60f6c6d550cf9b620f5c6e150cd8d2e0c62865c68d09c21b5a798c0a30b563cc2864c24120fe079c7ca50c782f60c7c0d650c5864a1bf41a850c38f9a0ec2860c0a3019d42fe12086e90dda0c640f3907ea17b090483f86f1063142ee0bd90b98d0a0c2a85bc71309f942d637e90b386a242c635990af90761eaa856c121002d42ae02680d0a15302740ec85d4a14f076484150a59e921cea851c1e902d9428627084faa13f1a1c1da84aea13b0d3c84dd02702bd426676a82d2a12f02a420150958d32131a849c11302b5424604a8016a11f0e14846c63f211704f424950898402038a81dc5a92075421e0528403074e174a842c0a321070d4482280cea0fb16ac83e5081815e41fe1208276a0fb412c83dd02f0ba141e62c686fb09ba05f434183b50d66415c25750778d661d9e3b3885ea0eb05fc257507383c607a40b7507182860b4a837c03304513d0e7a181aca0db14cc114506ba08a0d42834c13b02bd419e0ff84ed09f941960ff84fea0c7061c26250618b52100282fc04f01a1417629e839aa0b705f426a90598d0612ba82bc7cf10b941560c886990989414e08981aaa0a31bcc251504f82b241363ad880a8bab0c2c11d82768b9f175437085cea09707c4824c70306a1411e37185d0a08b1d0c3d85043815e09da820c4ed204940fe0579018a07b050c0b8503b814a100281cc82f0ba540de1f08ca0a06b1a3426250338b5240c61c28402a05f1ecc41a502d805a1c643db502b841213ea814c20909fd409e3ac87b0a04b07fc27d5023870a0ec2810cf7300b5407e0be86831a0940762d485d2a0371f8439d50198b6e09da80bc5c104ed40562d7826ca02714cc7d64ff18a6215727dfcd2d1f7d3f3e0688f250ba53e1e3a087629ef71a0c2564f7983d205d23c2c7850ee107f60fe835c9ee700bc01881ea9e9b1c9c3b74f4584060d72799c1dd102d3cc606785d11e4b1d1441a4f178016015a77cc5211fe13bb62da85e49da31a0c7a049c9814a03424d0c5b704e9221e358851d0d6521fe2678fce90d70d8478b4869803e3be2433c51d1e4921961718eec90c70f747bd485787da3de242ac01d1f0d213e3458f32908f21fc443483f93422722418c3611ee5206e1b08f4c8f1715b43c5480f86c6206a406c36d1e8920260118f30847f083c11f423d841e08f21ddc36507751ed60fb8ed0843b083410e421b841a086a1dbc365076d0a16108828486f30d841bc437586c20dd21bec36106f911261b3844887230d8c1c8476b8f6a1daa3d9c7b50f651d6e3da875a8e8b1ed43a241dd901e07723b2c80f0ec91f7e40787de8fd3203c3f447cf901e20223a1c80f0e851e9e40787ce8eb3203c3ac40098f4e002239cc7a70e711e4e3d387928e4f20343934737901a1cda3f8c80d0fe120be418882e8fcf20c43f3477b90621dea3f9c8470fe51fe642387f88f9b211c3e6483b90ae2152401c85710051f6e42b87da8f3b215c3ce481390c6204a395c8630e55200643188008feb218c3fa47e190c61f823cdc8630f351e564318794904f209c41d47a5904e1e923f6c83f0fd91cce41f87329023213c4084719909e1c623f7c84f0fdd1b9e43586e690c32194373481790d21b9a40ac8670dcd204e43086e68a0f204c28348119022141a3b8c8170a0d1dbe40a850683bb1dbc0ee476d8eda07723b5c77103b91da63b581dc8e571da40ee40098e560022393c72700111c8e39180088e431c84004471d8e3a002238cc71900114046241837e87730d941dc444b86ce112a807c20b1f053ece1b78fb29f330bd47cc4f758ada3dd27a5c36d1e953d3e3038f4e9e770db479d4f0786c23c1a0e7c1ff039d36fe1b68dbe86ff0da41bf43c786da0f1a1e2c36d078911561b7845488bb0dbc22e445786de115a1cdc36b07350e661b58398872b0dac1ca439786d60e5a1e4c36d07910f2e1b683ca88b70dbc22d4ec586da3b127eec2f31fb940362db85eca01700dc1144755908e1d52804c225045614dc13b500784e602dc0578056a00b008c1bd5003823a40067b6837a8ef3211c3bc47fd901e1ff23cbc8470f2d3ffe01b81ea9ffb36443538d929ff716dc2f34ff98482)) (q (ReplayFast.packedGroup 6 0x215e1b0885690ab0d8442a478b841e1e2a79bc2e10c763cda23fc47f23513e663858f98a4ff077c0f380e8847b01942b3823ca4fb12c41e551358ca244d293dc52d0a5e1bd293cc24123dd49de27190b6a4eb004406f81c1013549ce0ff84f8a4e300f41cb43a5a4e20eac1d28e4aa4e331941ce8c5ca4df07940f081c6a4db15bc28a526b8a6a0e62934c6f3029a128c933c03903d549966e48c2f018e32a2931c2f1044d49867d5822b02823ffa92fc0b103d549760fa815a9c730dac29e8e609c5738ac1f483d51c7138ae71883d91c55421e2d480a50f621ebc3a187e9105e421c068525b8b7214528a0c20b2281496603c84b90795495e37686f10da1495638286709fa308047e8912b22f5487e388921ea4a7082421c80e8a4a31a3c1438331062e0794166524f8c5e19da2eac17903ce1752926c2f902e1431e0f890c6a4970f3c1fd8bcca49317cc14148418fea2102923c2411f2949162349232a48703d42fa8770a4830fec91b511b86fa446c047523f8a4e00a4119821aa47b446c1bc523b8ea2057a223c447071e1c62891d12302b148e61808f748e4b1c941bb5237805a14ac1c84f038be23fac78152358ff21da277bc2eb1ded3c3e78787bca4670f5c1be52318a1e1172906d20d0f81045e00f80f306ce11a408b8856a45f211433146afa15e1aba916c11b1fd73fac30d50d58152435208bcf6d022d48ae38185a903ee10a4914d03906a51c863998720a07340e43d75227a15e1ac2912c0fd08ad3d3e1b78f4ea44715cc1e25101806a0e5a853c4dd085e021c0f786fb064a429c88052218c7204ec38082e906a61eb43aa87f9108a057c24983a70cc547be34c8191063127361928323139942ce37e86832165438628f91eea19f433c870521f84060bec1ae505d807e41727d1c3311f45487638686788cf71c1c33d521b81e217cc08d8f599eb20a123dcc7b90aa13e2e1428ed91f1548662988398a42f047477f87348fe31fc43c852158ae60f22909c57f07953c2e2b283dd1e2248447858590a423019c1ee808a9e23019c2b292108eeb3c440cf883d0e9a3c0a10ec52704391c763ba871ca4230f741db520f89e23aba906c74f0235482e1f68378a2c319448b04f9380160f2219bc3371f254826123818d0625481e1428809240b0c8c30d52038e020d3c8fb865ea40307c488051ff81ea17d422551fd87aa15942ca51fb800a0a128fcc7010cbe0d4c8fbc7b310991dc614287930ee11e8e07687a2a3eb1c041a94b27945e2cac18f8b26a3e703c4011811b1eb20a0a8f8c011013547be1be8f130b2147b62b3859506463dd2788c46b0be23c428f5c6590c314136826815ea3d3014c3978550a3cf14942a847c58f8a0eda3e4c5fb1f3d1dbe3e4876e8f8f3c3c3e351e58a1216828f1c63323c3143c2d051df8276457c8eecef302b5476e8d187871f2d476616c8b44a3af11cc4ef51d58bf603f423f8f9ea3a7019404551d18afe01ec12651cf8ada0eda8e6c9f523972d0416d82e31711472605481dc9e170fe405f8f0aa38f0f141e38509001608b28e2c5731e75470e02c91c18016026a8dfd0fd035546f620285eea37712c479d51b9806a0e6a3ccc7990eb2056a8dbc5fb0c651206240837ea36b041c3038294a36715cc2d051b19db20a127b7c5f301e246c4141879101da1d3441b8f6f023546c616f82e102363fac30c51af86023e2e2b38f8aa35b14c41cd44498bea03d422451ab8be618628d4c5fb1f65469e0988170a34b00cc11251a38b5617427c4c4351f1146863428812a33f1c0c841c1f7210546763d986e69d1b0dbc46b88d911ba237c46d843f076a132c74646018c0a1802359c6850d653b2e00b8fe11d95466e04381ef035946663898209087213f28cbc205028a13ec37584a2a32b18e432d5193841210e47c4519189fe078c20b50d9815243628c7c14502dd463637586f30bcd462e31c813b0925462610183549dc707ac86f8ee2a30f064434c84c2a30b1c143158674a3071c3c33a5181815602b400b517f89d645f638790248307060c0c0917b80aa005a8bcd04506a50c260bd868506113e5619a8f94a253082c89451778c9e0b528bac70f087613fa8b9c63f027a0b028b8c13b0c7212428b7c4dd20ed45b62c689a89f07081c7c1516b85ee1c441ae5077864641da8b4ced5002e0a2416851679dae128a8adc6e30b953ac617181390c760b0267ec71722b5218e67e88631d6239528b2c03300b9458e2a48af4a03b152c80e5161829e12928afc6390cbd437e082810103d533e674890df19f145762c68eb4853f3f6c0a1829f02e142ee5678a952176283a8adc20706720d6a7b0c33d1ec145660c2832f0389455e0ff84eb09f12f6e0c281ea9313061418c4983930626245e2842917692626213843117b5260e4c48983084a25d28aac04d21dd454e2e080bb083144b609e912ca2a30c2c8a7c79d0f5541d634390749f2713b40ff8f92a29b07dc7b287031e921ea41a950f983de1bec04390f8a1d7204c8754f4383de1d0c3b28f42a2971f4c40342bf827a18fc0ee8799057d452605b821f04f1049609280168edb1db40675147889a128210ec029043944c62e09130a28b07a416a5143809a057a8a0c71709f544fe38b81cea27b1a0c3595125a24a06aa89dc6ef0c9619447d284c2a2730ccc7c9513780be) (ReplayFast.packedGroup 6 0x24a6190832512514eee8fb915ea7271bc437684e927254ee62b785a0a76f0cb418c53b580de026a9d9c0ff002d4ec6378931715014ebe7698174a75b041c22d53ab89c21b429b8c28726e20c5a9d4c1df09f94e9e8e083989e3f159478f53a581fa12129d1c56710d54e861458608a73f0d0c09381c4a5fb1bc437992fc9c17382c70e839f1c01478e19682872411040e36591e281ff03fc081539d841202c421b80e8a7371c0c1a74c6d80ee31b29ccc701069d4e461b59390a72f0c8451a539581fa04d29c9c6310da9332e6658e3707ae38ba15ec139057928ce1908a329a4f0f5c693539186da4ce49c7c0b108294aa638092a8a71b02b4020529b87aa4a6a9c5cb79178a0ba44f352d19c8638bc1d68c4e98db15e412643a5874a4b446364e9d98da39741d68e9ca71307ec04c80e2a70f14d41ca472f83c21cba9c2c0ad029601025a6cb9f148a0c8c5a65317868a189c7e15167a62e459a9c1c8d111b2107c46b534383c24d0a9b7c5fd26dd4e06380870317894dfe130831704992dae0be817b16d54ce62869338a6fb1bc43769374a6f715dc1e4532f8c764cba037c06f00da07aa9bcc03907313e1631c83851f0a124a9bbc5fb097d4dd67d5822ca6a73b4c9a980169e6b09f479a5373850e3e8c9b8c1e505a14dbe98a848897f70eb45fd536d802204d29b1c2e326c54dae1048fd8a68307849a0534b85d24d2a9a8d3510ea13b3676686b2a6d31ff43d851dd8c7204ec8ee8662a6cf13545c25365867a3d9a9b1c6f903da044c9b0c61325e54d7e2749140a6bb0bb4807535b8c4e18229acc2f7201d4d5e296855aa6ab0bd48075353824605b2986c2ef26194c960f883251ebe47dc992535182fa1caa9a7c50b0a1e170a9a6c33b1ecd4cbe84f8687265d4aee0f692bb069d4d2e08981f5064a136c7af92bb8f5a1ec43aa876525754bce09c863b25e54d260f084a0a68f139422847a38f460c9a9a2c2d1059e052c114534383d203aa9a0c1e901d1113e22784a0a67f04b40b9533d8c5a19d299dc11306e6349299cc5110b850d9e1088366a66f137c27d5335830a0cbc999c287062d4a76318929ca5774aec0ad533190a61ac2997c80310c14cb614e86d2a657136c184832302f64492994c52d0aad4c9e3178674a4b716f492d53258df2184c32f53239dd204d2990ce1f1c020fb465e531f855e1b4a98ec13102e54c6e14582cea633128424e814d07314c5e1b7836b09394c561b786070a294c4e1778fdaa6230a2c168530f85f219d2986c28b1fb5199637686f30c460bc433a46618cca1b7c330530b8c72198a984c08719bd4c1e1c28e4aa60b0c8434293038c261ac23ffc4a30ffe1272980ce9d1cba0e7c73d52ffa13e43b486d52fd898e079425246b58df2184c35a52fb89ae0fde1b983f6a5f304ec0ac52f7822606ba390c721011d4bd696b865ea5e7477432f52f18022003405e52ef850e3c32976c14f05a94bae17a8f44a5d304f424851298d9e44a2973c03508294b960ef84c2a5c710fc2484f279e4e057a970c4e909154b7e16e808ca52b04e41718ec3011940ce37f92948fff052422d47fb82720e1431f84930ff61ffc3f3875b206607540af52dd86e6334a66ac37309b2335296dc2871f46079416a52d986e613641fb52d79076210a96ac4e109893e160ed84029d7f3e1475f48658a9221920a8cee902a14b4e21b90289de718ec17186628d6b135c35a4103820607aa761cef302bd32e67618cc3196e0f5465c4e258d561a9c7124c6798ce31ac1eb8c0098cf0f5463352d19cf60e8472e52cf87aa20c2966c1910312116a965c14f05a5219637f8864a593184c33252c783e20c947af4d4f876a353a962c20901c54b0e40187aaa583437c22d41b198fe39a41d08e82835f06bc0e881b0a57f107427f52bd899245020b0c66510961d640aec16103a6057295dc1d703554ae677a803f0b8249aa95bcb7916720b6c4f352b585c22cba959caad05ba2a2a958c70121394abe17589dca55b26cc55682db15154aae7c28c1ea47f137c8a04ef5807e08a23b9c63b1dea45522a8c527247e1dcc2a8529d8de21bb494e4ebf98fa3afc62e52a9869e48be91787aca54f1bb43798678a54b002c02e4f338c7604e479952a3806600c416a52a187aa21aa861c20509fd1f9686187e48f971fd43e54fc98be603c41418fc906f542760fa909ca53f0e14249472f83d2038a029c72f00a54a7627486d0a53700ac3965299a1be117294bc6ed0de619c2048d25f015e170a046c63b0cc50006048800101191cb600e80530e5a206a94ac5cb0cc64a4e422882ca52302bc139427184e2170a663ccc707aa331274cc1df03ce038a680ce731d320f5c680528f83f60712946c4071b7d4a2e01184730be63be2944c03507314a1e2f980f105091ee63dc8378a50b00842b2886a800b0474002808ea48703c492450878862421a1b3c36724853c0e2358f028527144c149486b8a3e21aa8f5c51923d5491601192448eeb14743ba51db8b56476a14fc2ef053d45560f99154a1f310bc87c507d8e0641f2842c1f721094a0e296926ca467008491951fd8a3e47f286dc0a921b542f619990bca13f05fc84f50c183ee4302819c4252065407e267901e86bb1c541ae421d84660872184c323061143160f890c4a20f07fc8835281840a3d1a8d4c7091fb1))) (q (q (ReplayFast.packedGroup 6 0xb9417389fc99a332e46c88d81193a4a146c243d199a20f441f083e7079e333a70dce1b271a4cbc5c4538d85ce0bac4ec4cbba71a32ec1f083e7196d32ee65d83ed1bf94e3670b8e0707c6330a5b7c36d16de47426fdc3cf1bf54ce610484fc9e07388470e8cbd1c02346c70c851900423c0a997c2e513e94c7e006805c945b28b42cf931e945b28b498f52619b5e37241ce8db89f5f08dc3bc87ac9a9f353c5074b61970e2d8418f8a609a9f2a5418f8aa299d315dc1e243d199d20f441f18e5899d333641e68ce8945b1bb4969904101ca38441c0935727ee03941a28f610de64d5ca01858305ae1bc437685a324c208041778faf20524f3c815841d0992138414c8253192e4a449978d4f145949867b086f326ae500c07282fd05324a8c02e5033a7aa16ea708c03524d5299e0198dfe8987079426144bd80f212f40c94a4d94ce29326a5cafb16020c7c511418d831a4eda2e1c5c31a2e11b468645c388e211bc6db40e58de2170c07285b10b6e352c74c834527624cb4009937e9a971764073472d868a3f0a072c5c30dda0d141049393286603949a793392066498481584e127f64e342e18209286603949a7834527261bb481584e127f60dfc9ab903327fa4f3c99c92611ec202fc75f942f107e310465e8e1d1c22352c70093d90466146c396542f8b8603941049433269e40cc379933924c21cbc169526d85ba2a1a930c53724da50ba819c5c3041250cc0729339269e0d149c986ed28720bbc930902b09c24fec9c64d4f9a9e50d4594903316f5353e59c8bb316122eac5e182151a9d28b65168a5514a640ce31d854b206550d60f89414a71b1cbc071816f271a02aca1a5439a63e170c07286ed041250cc9a793570de6500c7b082fd26721bc49368fab0e5e50de14c82d4949b2934529842114950396104843701c950d60918016a86702bc071526184021bc43768e9924c150be37886ed068a1b4c5b78dff286200eca1754318a6e089aa17c6f305460b42a16c241276d507ea0f93e48f0b15b43c2878a908f1bcc41f884726220b4c29b881ca8572a8455f82dd150550a65508abf05d2269aa0ad41527c9509e54282db13513a761438c9697ff3a7455642718a6e09c25f4cbff04622fa2a12c9a915460b6c54252bb82264aeaa11cacd15460b74542532d8de21bb4151932ca63f1bc437682a7263d5086397816ea83f40bc2e6541da82a4122a0dcd8f1b020eb46134bf597e62fd41cf8bfea833153c2a68be0a82f153c2a68a00a44307d49105415a05e4f828e7c06b239d1cb61eb872ca827437c7cf4fa1840e0cf47d053a1805a3d3270dc9a9159a0ba45514e09907e362a457c6f10de614dc1158dff274216ea44ec8af113a0b744504dff8a6e08a263ccc7908e611a470d4c799c1211ac6ff4c1198f2301c6048467182131e6a09847308d231e2a09cc6308d6316a9ffcdaf1bba11cc687539588f64e529fac827272317c430d45c38b864e4429686f1068a3f0c9f9c62d0ab94e469ab85c2a54336e46d783a1185d49a69ff8dc88b8709742e184390bd1170e1c0825d0b861bc437683450da6025421b937b24d21a7412882b527e9492e21f8dce8cc3152c33045c384ba170c950809526f6492a950c25d0b824e449f945c3870249a412e869d0de21bb41b58535282649ac005937b068a2dbc36985c3056a4a82a09c36b04ba4fce1a293f2a4d30974a0980df24d24a766dc8c2f074e3762934c6f10dda0dac29a840b253a0d145b786d7269e49a2a09c381075d50466178dd90466350a74eca9b063e28621d7ce9d28220ea41d78c2aa82330cc1d58db2956b2acc55e84211569503e1738b70a81b1bc437686d30c4e2a029f8c31f27e1502e9598af0a8132dc417289e2a65f2acc55f8aa1156a2a4c5418abb0e024cba561c4251585501e6a58e1d04663102a02c4e909f9500e3169254a4d30e5493593e927f612d493454018a9e15345eb53ff985e0eac6d753fd8dda1bcc99e53fba4d64fa4006845a9df3008c2398ef8a75b181c9d653f99b02360c1d08c26a497376c6dc8dd91b9237042e4924aa7ef36e46d7839f1bb136f61e783e11b5536a69808da91b660e746de52a18ac24a829facddb1ab2159c950cddb185e37046878daf00364a829f9c6f10dda1b4c313925aa0731c0c81c904a94cf299c215842514b1299e530841f14cd4fc60bd9200a5e70b8c97953ef83ea0ba49f246618e0219841a953eda1be115a9f5c5490ba54fa6379853526324e1a9f3c1f503e226529adc6f10de64d6a9f2c70306a54f8e16e82e913890126024815ea7c31c0c2e84da987460ea46d453df9b16376432c8ddc81f703ec09a510383da440a2e6c7030b994f7637686f30c5a19ca9edd02f20914f66012802926fa352a247c639091d4f5e120818506660c629eac34504820a3c64b53d38d0605f426a84ac96df0d1437886ed0da629c631385ba947729c41908325147529c6538831f16dd4f46494896ca79f1bb427f84fb279b13849e453cb83ca07a403e8ed2a79315dc20383c498db15e41268c6d00e607aa9e3c4e50da14f162719024a7871bf4190909f20ae1aca330d1f70cc1457e1da8ce09d8704ec761915ea0a704cc0e6495b89b6414a494c92912560c8c4ad53c18b1a1aca766cecd21714efe0f084faa77b13a436a506389c6418a9b3d3671715) (ReplayFast.packedGroup 6 0x112e079846b0be2112aa64c18703fe138c0e45121899a3f320acc04d02b1200e26791208dbf1b7c36e843f092212b43fbc8030fed3b7e17b8edea6a34d440ad46218c421452a63c1fb0132072aa62ca810bd93e469ad8f90a98714c41ca54c18e12138427b54bf83f205baa5ec2a3062d1d9e3b386b0a9771c343838632a973081c1aa50af8d6242bc9cc54b7a15e0d42a5ac087240152ce3488515077a1312a58c2ed1ed152be0c88699062d080e17d820306b1528e29891b88cbb47dc32e52d7a5ae196a987c36d2945131e17c8172831f1c14987418b831e062c00b441183ce1044263477385c61dca9a4cfa10c8a4d22858d0b1069d52b687e834ea8af1c24a2b54ab8826105437981e909494ea60f384c6a12b064484a52cb8e1213849d492ca8d231a4434a8514a95314bc3248514a94f01c404d54a58e1e13daa51c5730a29528638484f6a4231c34908549f8e1e4842a4ec03500b9526e0068134a4e7138c939549988f63ecaa4bc0fd002d525638984f6a92719147be42838bea0a0a385c70b06ad524625a845b08ae1924878485180aa2142a47c70f1661163e353851d0b1d1e161078784a91b00cc02d548b8c8e1bd2a44c6350de60b041098278a90f166c28a4ef783e6012c77b54858e0650fa909c07b242551f601f947ca907081427c54818aaa1452a3fccd319be0e7c67b547d8a7a0e62a3dc977009627aaa3cc5090ab951de506804b132951d6549804b139d44960bd9125217151ce2f780b3079117fe30185ff0de951c632486f50c061292059c0b304ed4de690c853126f200fc777546f8a6608aaa36c1ed03de245a3f6c9e312de012c559443388661fb43dd546b8bf217dc37a53bb83ee1c049dd835286333cec34b857f0631417e0fb842720bd494e0938fe0a22f1c3479550158152405281fd03f0e2610e488b9252a8d308143848f0d1e0213ec27093aca8cf1b9433154658b3e17a2a31c6430c821452a30c35303b61eb43aa9142a2ab07dc16d910d22a93f9638882f703f9187e3868fe50c82187c339545f8b5210a42e8545583ee5152a2ec31d1ecd388670c8e2108ce3802179c143040a191c7ee82f302e20a948c14fcf83ee029438185a908523f3aa2dc2f90abd51661799070a8af13a427b52118c8a19c277ed2111dfa3c42a2ad17901a1514e21a85b50e2617b2a28c13b0c721c041a987ad0eaa1fe4422925d22e211ac32f514383e6450a813d02727c9513e3159254a89b0efc20d4f3d8e0a1b423c3c54b0dfe028c79f87871e79512e37285d2a893187c92a54478932511601e839aa887191425154418a4220242f98feaa4a702bc929543f8b56028c65e543d8a12143c22d800d073150ee6178dd9075a36ba9c9d393156d50e61ca9387286b14e437a542fa0ba09e42e09386a8571c3c27d5423802e3f840198278a80b07dca0e403980720e5a9f5c1f706a13e1637f93ea905b16a437f85490ba620b441987f91f094ff68bc80ce82db050c0b64f858fd23e12835c1f720d603229eec50b0aad4f662a486629b63142c9bc45c38b8636c46f184731a212ec65d88bbd12e22eec5ba8ab70a9648aa9d9c429233d4e5601a805aa7272b7c2a48adca6ff374c6d984691a2548be91783529ba336c46e884691a214d6e0f181e701324e7c8c053418af60f12996c5a9084a174a991c6f10dd2179a98bc6e90dde19c2988c62d24ff0d1436c507b8de21ba42f550298aaa39827d1c2051f431c3c27f411f8e0641ec1a641198e1a17b2001c11f000604626ddc5310ab5334628485711eaa15625b7c3b50b521bec2c684d10d06172c41987cf0fd212bc0ec840094130c845044a6f834206946854a2d86723d9a476ca93141a0c7c55048af94162ac41918a90908f0c84537429f9bbe36ec1cf8db081cb15342e74091915e02441a28261265a28b442382010dda1bc436982b502e207947d18b6f01ca01542bc88ed24d60a7c318837f0a5a4f747d0869d27ee4e3466848ed81d249fc05780ab26fd22be37680e501ba40a2048ca2d068a14b49ee884701ca01541008fa10dda1bcc1c0809101b249ac87884fb1fb21b2c27093ed1b1622bc533907127f522be1c083450a5a4f7445793f70b764f7c47648af8a264d6c45793b3048609ca048c59d0b3e211c1008a2d04ba4d04048850d27f91dd600f8774831b091c0c642718af209c2986c1c327294b563849404889f192422752cb8d1a4b52951c689262d4a362eb9328a1d3192c9884fd9840a3f6284bc5af212d3c0e325930c9deb19449654ee38a7a3bd2746c577251938461b58ee2888f0d8c223477184221dc2704c36d1d1932f621890e8908f28b41a2852d27ba3e8407286f3108e4cb402e92a31c11211e1a2852d01ca4a9451693dd1f421a7437686f307024f6406c80dd01c240ac82092d327261b2c2708e11264601748b3803127da211c68d8f03197a067c6f853d987020d142968a2d27ba3e8412e93d88a5b1bc4376852d250a4fcc36953fd84024d040748171024646029fdd3f727190a7e37886ed0de63f6c0a1829f02e20a9436953d99b1637246d78ca907c6386a9e7d42327b24f3c5c453d985b20b9c5a053d585b22cfa9e7c2e11655024693f809101d14e36a158b29a71a0b841738b28a57314dc95c538d96760b645bd532fa682469a935c40b24d54a162eb935693fb)) (q (ReplayFast.packedGroup 6 0x222c04388cf0ec61d04065889b11411dae264889511b2108c052836b06de1c7446f83b5213e05fc403880b0ed61f9c09b83ff11a2127c1c288dc919f021ca8b48bf86d20dac74383a11cd921f643e88a09133235c43b801306da419c965888b0136237c043915e8e3b138c38e487d912a236443b889910fa22fc47088e50df610a41b4836d0a22235c2c68c6118d6517c1eb88c590661d0c06648bf90ee226e02788d08d670c8c359487d90fa225c46f487d90ee225446c889b10fa21dc009836d1f7213b446b809b11160ed40438ce29137129c470889511b210a4052836b0e12226c83087eb0e8a03440f781f31116220427681cf232e382244dc015001e004c1da94f89133003c02d489786da0dbc34684e1097d22562e0836b06da02ec20d488d8c8e487243ec8771102012c450487b9d4a39942338eb290e70dac1b784ab828a127a232c5b508250f6e2558015001e0da41b591992ab621cc44683db1132465c02c887d026a013443d846518be11a4606446588ca118460343db911a4664389801306d20dac1b68897040a13f421a8893013622541b98385199a39341ed8e48912f22348cc88730e260054007805910fa04d4026887b087e226c260888583be13ea43dc36906de302463a846f18b51c760c384c08957225c25581df030a061c46788fd10f6221445f90d711b6167c38e48bf90f64104288888586d20db443188f090f70264255807f030a233c0f381df10f63d9c46d88bf083a50ac4828701110a0c848208906910b221484148bf910a0dac1b69067216e1054483890311f20c849d9488586d60db405180a52ad512ae2558f6711b512ae47884c111fa458482093c3120e1bf4ab6888503ea231403f836d06de1344a63887b2ab6240c2c6842f1e623ab474a88bf09560ed43b688f90b8255ba9e1d55b0a211c762c1890711e2144426893c30e3a23e2462c36b06de04e409d88c4aadf0dac1b6809d083623e41da88f09d7702ec75d556d83f204b40e4516183fe072a47dc28729c92316462916111f555ae47c8ebb117d4cc6285855529bd407e341901f0df2184c4009330aad3060409381c8908318e417491711082197aab3cecf2261559617582e713c14bbe17892eea49b051492646bb8d8a1aec37a556386463b32ab0c3e312dd557e38a92eaaabb17fc22d4ff19fe217b2aadc713204955667c49288aaaf0a1c16a47e58fca425aaaac3210d653e861048fa08ae315bc2b886f4aaa70a64976554f955e2a741908af48aeb16ec28a857504ed38b61a181cc9993094c8214b6d9c5a0fac6644b4d8c8e461251cc7050cf1211e5a6884714720c945b64847863e211a845d13126f6553a793c63f02763c9c845555183c61bb413b4e0f87aa383aaa7c5ef04e9164e4108592aa9b1c3c832554b829254aaaa4c5fb08b501ce03980750b01551e0918170aa8b0824074552583c605c272fd1310bdd33ee153826099e733cc2338cfa99df0f8c010837899af397c67f8e5f19de397c1f08cd6a3af14848eb4f8f8a1e549219dc33b1f1d387e70a83e11c3d54ee1e683d51d3d33b6676953aaa87025c9b65541867245aaa9fc93905ba24d2a9ed53d1a660ac4722553d856a0acc6904ced879a0f5c676553b9d120f8c67155399d6e0acc72155378562390a4edca2d13b554d637586f30bd947ee18091fb047d54ce09d8f27231554c675a8eb70d4e390a9d1c6a7274554be38786450cf1495638286d30dde4952a96c0af04f154ae32284a096df10845b755299f1210d40f184170ae63bc2a93c70f25a5468e21791a2a003400400152ed8ca24bb2a92c2451f19548e2bd84b7079554869099017078d547e03a8409078d4d0625b9340aa3b08ac7cd803704ed51663239458a08b411406653d98c724f62a8dc1ef010e3cc2a8cc2db2829545e0bd83230359080e3888202a1df0b6c877524980ce06941ed808e843303b410685f301e2204438c821924915456285855c86830d0486b55138c020a52a88c71320c949f6245927d09110f3e6a98d6d060235fa0eac32d24f1034e2b283cf0b29033606681d501a5512e37f87ad0f5e2114417944b0cc5543e0f28316aa1b1bf40be84d52401542e05293b2aa13192c14582d49dbb0f5476e5151863e412c0bd9150aa0f0ce41ab516b8e2a0d5a385c3410e15081e103916aa7831bec9e045bf815e4a4413b81eb0b7e165a745ce8b21b5541605d95038bfe4b02a80c215014616ac7cb90a501a153fe3168676a9fb191c33c54fb89661152a7cc8d7002d53de2a58236a9eb0574886c1f522190a0e07a82829cbf397c1f183ed1d45397e73783e71cbd53ce2b983caa8a307d4a28415182a207aa75cc51f0a36148475c54f18a36148475b4e199c0238642348d1aa55f0b9c9574a0194020b945ce54efa4260982742c5090ab1392e7428e4a9c7b38d471e83fb1c6d53b628685588a2314442d054eb86860982a74d1351dc63bd2a73c7130b6e1bd2a72c64705a1538e14482cca9c343cc0e254df9502179a38ec435216d086e38e821aa9bb085459554db803e067c04754d986462d22a6bcd311cd211a475454d585de41c20c7c62d031d534e16c94d1842a34e2a67c5670b2929be5378c8b0346327aa66c3751fde47aaa65c20f00ca1c629d0c20d2741447688e881aa723119c9198fef27213a1674284671cfd) (ReplayFast.packedGroup 6 0xea4740458b86d20dac1b78e4b073e3a9c2338eb68a230da46d744fd9c3e3802260c7111eb90e3e67c84c11caa0f74669437781ea0ddc3db87c30fde1c641db838f089113be2f8861b0fde1f0c076821101ea47fc1428449088e48148e7912489830f5426044ed8122410a260c3ed19c511162fa91f288870a1c16782cd0dde543a00acc2f06d20dac950801488730f5c654401586d20dbc00a82af055a3774696848911cd0056451800f0a1a362c11a822f1bb2350c2ad855d1fbe08ac38680150c8e19d417282a31fb6220a1edc36906da0e266d783d51b810e1e37786e90ce90d1e382933c866f0b5caa0889c81130da41b78fbe81071bbc369401391a20e24472889711be004c46b820906d60db41c380890712239444b88df0026235c00a88b706d60db420e8439086e238446c85ab01520ed486d87e30fc21f6c41483371116134c041876b0b061b741f885cb06e60e7c46d84e91ced0cde044838911ca225c46f88d7002a22dc276833711924bfc1a384c08113004c03f80990712239444b88df11ae222c26988d10712239444b88df0026235c104836b06da02241c3d38f25aa23641c388da81130e24472889711be004c46b8709002a22dc20e843711b2436c1da87e30fb60fd41f9858306e6022427488da80270e2447283db0026410404d43db90ee0e2447283db088613b4222444386d20db422144c18996414c46d43db8712239444b88df06da0dbc1ed8ca30952329a221d0cf11ad0f6e655838911ca225c46f801507b6238445b88770146132427684e911ae222c46d842f03de05f4067876d0e761cf42218f4910021d7c46e8f65035a3f3409e823b063a232474e88c2888b235c043888a87b70f6c1c488e5088a226c46c43db87b60e24472859f11f10f6e1c488e50026026c1a3859f07b6236c27784658c621b621edc38911ca0d1c0ca846508be0f6a232c38909da2392209c36b06da11921c4c38911161c7446f88d7082613ac46d84c1088a23641c3c3b5070d13061c4888b082613ac46b869d11c214442c688db0712222c1b4836d06de535c0e18cf88827235c1c4888b0d3a104caad88e10a22163447c807f083a0e24445871d11be134400a88b706da3a541da88d9088a10dc470887711a21bec8d188bf1189104e1c4888b0e3a237c46b84d103fe1a741b5836d09fa42dc37688e10a22104c2c68e8711b23a841fd8e94888704dc45043898d3a0e242888443232621da221c36f06da1a741c48511088a236426090951192005445b80a911ae13740f780870846233c3b18741019d0e2646b8015116e0dac1b6836f07120c8c46490950982236422288e121f2110c43b44c191be235c26e8015116e0fe41da8ed1100e1f9c9c190da8713235c0ca801306d20db41c488e109820f448c9809a8983111446c88d7032a004c1b4836d087221dc04d88d1010e218c44083b511be137c96e88da888b0dac1b685b5086a104a1c4c015116e0dac1b690f910ee0e2446c8443886e4e3a1c4c015116e16342d586fb09ba0da41b6836f20f2108446f909511924f0442e885b0fd220bc84b85cb11a20e7c734401586d20dac1b6836f112a1754483838919fa236444588e51206238437d8445002a232446b851109ba163483c8ecd11be08ec260904311a2137c97e88db11ba0dcc1c28e4e802b11141c485d5120e33f4472890311c2225446c888b002a003c009836d06de425422188de888b1754483838919fa239444580af063a0c8c4649081048209cc3788315050e3eea221d07929f10e262ea8cfd071217540488cc88713241c445889511b2175438488d7112e237c1da84d3011213a446d838791ae0da41b688fd11a102261b4836b06da23e499c8e571cee037463483a111a1020e436835f06d20dac1b6836f11f213a427088db11be0dcc1da8e491cb2394c6678389070e161c2c58443088a02240418f4c920f410448185110baa33f438e88df11ca240c470889511b20da41b5836d11ae16341da8b6f1cf239641cf88d0920740fc2ea48fd86e6395247cc36906da218c46b45d5945a1752450c36b06de127a44cc1df06b1144e28993590c6513061b6836f098212fc0f386f104ed0d6e374835a90fb1bfc2a58ef68bab17542db887c8ed741848768f408bab225446c887706da0dbc46b85d51192425446f83b50ed62204043888b03fe0ccc0c2824122b20a84189476b912a236443e85d511921dac46b836f06da425446f83b500260da41b5809b20fe13ac9eb81e911b61bbc25288dd087e394c1b988d091030db4671476b91ae0dbc1b6909511be0ed443b84230ed6220467088a111a12206009955b01351dae03f8087111607fc89c45d5912a236443e876b0baa239443b88d708462264440888b0e260d1c0e783da91430da41b5836d10c6337466785df073e339a440c8d10e26235c43b800f00260da41b5836d032a021c04d8cd510c6236c2ef8fd9110201640268bf48bab1dac43b889511b2235c43e801306da1a14aad888b013607bc04384dd0646233c672875d076a1e6c2ea84c111bd1dae43b889511b2235c1b4836b06da0dbc44d88e50ed607bc0f9888b11021c7427588df11b623441da83731c920e1425588dc913721dc46b801306d20db427684e109d2222c04d88df11b6234404383b506e6333a3b5c4c9112a236421180a50ed6)))) (q (q (q (ReplayFast.packedGroup 6 0x3e42450c5c126f5227e01185211edd22760e194a69137190c29f434d8dfa489c1a6489780121a4c34b94808a5714ac9d048958ace0074435489394de3f5a445c4351f4522260aa8c2e91071c0c9144881885e108448c4879a10e4f9243bc04d28a921ce290837a874f0e9c6fc439f987e0e7c621487187420eb470645118c7e1442437c5df1d7d208e2d58e8b27c1202e38895068fcf1ed48528f968fc71bc436a47d78c8e0b4a3e8c213088519fe08993508a0f1a0433f85068f8f1a3c19a8fc28cbf18ec16e865e8f83378476e8dc28f0b1bbc36a466185ce19823b9cd0119d6396c1ee8cda8e9f0b5c807471d9c5638ec71983d31c8d186637f85490ee517560fa93e48b171c0417492ba8a271c047e6880b0f660d42288c43f25d11436048952c8a070e9c24945018e123f62277c5190f8e203a223c1fb013250ca222c71503f9110639d80ca88270cbc89743db86463f4a07ac5f501e90ee60fc81c5076f07940b843778a963b821b7c6fd28a90db638185d286d70bd47b44369885e546a1afd1bf27d50cde1da8ed081a7191c33a408f83e205f40d540898d061bf4358402d8c8e460a00ad14f0611004e6798cd2801f191c16740098a2200241b68dc08013034c1eb802d00120ab419b400986be002400a825304b600b400780d307ae1434047923301120a84009855a811f0d7c0048253005a003c069806707ae00841b787b70f821df439c8dcf1bba35647ba808f06464e421afc00904a6096c016800f01a60d7c1b5836f1c8a38fc71a8d630be2119c107856d24661edc3be88110f1614ac1318fdf1a990056016800f01a60f5c1b783770f7a209c1b48015066e042c15895372a7a38fc6f885f108ce47aa19bc0890e3900561b480d307ae019c010800f005a0ddc3e08739011602fc00a82ad054e3ec419b82ef1f750da606983d700ce0084007802d06ee1f0439c808b011e07bc3de88270f6e536c924836906d60dbc9fb8db91bb2373c6ee8d0f08ce17c427782a1055a53346b6437787ae0084919858b06f10cde033802106be0dac1b78e3f1c6a34846a6924501e60834816402d8566182c00780d300ce008403f835f06d60dbc15182b5066e54f471f8e351bd603cc234924504221edc3e080ed0e321d3c141802d023a0ae47dd8bfc866f0ad400780d300ce0f5c19b87390f821f8c9194337876e034a009d16b0b3e004c47b83250642224c43688cc81eb03d4142c301050a3b647ba400f81a600841eb8067066e003c1bb43b7a9b6343a1bbc51b0a0614041af836b06de53c47538e81056a0a8c6978def08d20dda19bc36906d64fdc007c015001e016c28691930ab50026004851f1bb500260048ddb083a0cdc069806707ae008400a800f0a1a016c05f808b0e721f0441292331e3a17142ad858b056a1f8a19bc56501a6019c1eb8021002a010c1bc886b0f6e1f043e18739076e022c04780bf1f6207bc05280d10e821ebc86293550025002606983d706d60cdc0048e831d3e0e741fd8cef11de1edc44a871b246e3f7c6a8400981a60f5c437806700420d7c1b5836d06de0f6c73d83b91e2223bc3eb87c329561edc479923306f211041c6800887730dac1ed8e7b0aca034c1eb8015001e0da4286836f07724c041c2805d11e6524c2ae43b987ae21bc033802106f21edc3e087c30e720ee40458447017e23cc4398fb087b7034c03383d700420f6c2098cef0f821eec39c8821011610a478e44138a1a0dac2ea84270ab6464c43c43db87ae00847888efd11de1f0c20987b711ea10c4677433780420dac1b78e7f1d523a6c1ce83fb1eb61f4478840d386de373c007801519523cb419b825904ba0da41b5836d01a6395473a8e371d223a4c744851f08ce1a9c2f8839d07c23c3c1ba40d3866e3774007801519523cb419b825904ba0da41b7861907b620e441080d32a76017447881310911034e2228e691cba144c069461986d2119c6d743db86d232a412e84450be20f6c28686190caa1572289ce690d4e38ba222c5210a3a39a21edc3371952096412e83db06d20db41b78e671d1e3a9c75a953129e23adc8fe846727ea208a19bcca904a20f6c1b6836f0c160ad415183371d1e3a9ca9c8d691a5e37bc07983011eea17d48d8433785460abc15a825904a2097400a800f06d214341b78f2d088a53b48b580130fce43dc38386311fbe17ac3c286f31c324d1419b851305b222ca3f3c2af088a53b48b5801308260a8c1b5836d0fce22c44558e3d06420c9444f888910db061418947e7855e1114a76916b0026104c151850d10da1bac374831510e23f7c9a285130fcd21c64d090191f7607a416847e786d60db43f3486da2d6004c209836b06da3cac2f58fdf0de61bc416783150a261f9e45e88c1116a0c8471e4513a9a6144c4634785920a22b4289c7851b15111615182af056a18b43178513002611143f1c36f1a1e14442348dce888b0da41b788ad1b5e362c6e78d0f1aea0b6417284448f0b0b5c173954100250f6e65485110a820d7c1b4836b06da0dbc12e82510f0a0f6c15782ad053202247e3887127ee36e46e78dc11bb635646878d750aca0f54035802306ed0f6e6c58d431bb608c41ed88a88f0b094428d835f06d60db41b78fdf04c636e46e78dc11ab214943c285f10bea37741518d748edb38d41cf8e428e3b3f1c47845d5873a) (ReplayFast.packedGroup 6 0x33dc5fd8cd2a2c33a64947515fa2721bbc51c514f8c8e19ca6f8c1e703c637c40e2513d8e0e35442f342c98c020b242b88514a27318b4899c7050da544be1158e1f195607aa892c00d1c55448e0f3911183c60722885c6ef0dd219ca882c1c1037207aa3dcc5250f7143ce6fc8ccc8f73146c3dc50ed82d6059403750cf8052149c8f44e599dbe3962865cdf92439432670f81eaa16f1a943558da6a15b00bc973474b994e1d2a852c09119991cde37586f30bd5001600f874d0e6e0012079c0f101e51cc632293188c4318847e840f3a3a6532c398400181e6067c00f92170001428e83894590a5e157273ac00d0016155473a50a1a8b2157429794d4a13304c415b50979f5e0d4a833d06716dd424634884c49e3b15941b2851d0be23c8478e508f8d1a064a843d27b0ab9225e44b86f4a0df062400b449b8936442a71acc4f074238d2816c16302ce01bc816809b03663dca6dec2db05d22d02678ccf11b7a37141e68db4a0cf0b6410a88e0a0bf078c8515057828607aa826c12311f140fe72391668d2b0ef434a93a9083540f609c912286b30a1c19483589ef744f482b8f7aa067062c0f5502d80de338404d50298e124282805c497096612d437a8ea124d5401609e9235211d3f8626d8fe0a0034acc17392b49fff08140a2817086d70ca41b54ff580763ffa7c7c01d07c63e3a7f4c521200932f623988091eda21ca472c0a50b5232f22fcc8e5073117de3198fe90bee17e42ed85e30de93fa69ee86329fc31be4981476782f61a143b34fdf82264bca7ecc1f1063e52b47ea4fd783f249bc0b84fd38bfe4a627e8cdf90ce93f1e09d904c9f7700cc8364ee78a16156a4ffc9db13fe0c844e942bb8be60aec9218ee723d51c960788724822f067c08b4fb18a1241ba7c8c02320011c9601187249f1f031c88e45058a0a3c8a7c6c5490a9a286a4e6c9cd14ad3dd6783802324193dbe17391d886ef18e437f83769ebb002c02d4f5b8e121a3c3fb47d982fa0ed41f987d90fc2200420086e3095d11060f984409eaf1704a824a339dbe19d24e6ca33147926464e689910642264a44cc63f25d10d66176889926e20b4437483589e630acca5e4f118262131a76fc6230a293b76383859f1a5e17aa76ccee322693b5e2f9851d0d4e159c30d88370efa03b48fd4ed58a4211b41f486a51e1e20c2769c2051f113b4637d858d23453b3632286749d97010c0b94eb58b1a505273fc4d51cfd3ab63879190919f07bc26e88ce9d53044ca7a4ea7889a127a752cca702dd3a8601e92669d3f021c7a14e9d83221a641969332862f064434c918708b20c5a74dd1c5079615ec36b4e9583f23edc0e24e938c8e0d1a745c0b9002d3a260ed815e9d0f0bbc81e4e838492145218dc31b03d609bc8054e81812e21a2679ccf3230939fe0be8f7b1cf74b0c9634cf3a89e18ac7aa8cf324ad1dbe7718ee528f90e463b783909cf331fc73483ab1d3d39de29985310082005a73ac8970d22064a736c68d0da5398672c85e69cb71bec2c6913c9cb31bcc37686728883029409d804d0806110272bc4df09f607848a3466b8a6619ac77d946b0afa1452420c5330ab51fde29a94348aeb10fc42045118fee1442004c0090ae9394e00493309c9f00248994a71801229c2726c0091f1d392e00494968c4300243104e49801252ca348c0090d21391e00494a89c7b0024a6f418b8012062a71dc00929c138de00494c49c570024a114e1f801243ca706c00926b5382600490288c3f002430f4df98012518a6f8c00924a537be00490989bd70024a404dc38012521a6b1c009275d3546004940c9a9b00249e54d2f80124ec2696c00926a53406004925a99f300247e84cf380124a0a675c00922f5060e004818299cf00247654ce580124602671c00922d1338600490ac824b002409245bb801216ea66ec0092221336e004909099ab00247f44a8180122a02667c0091f192076004881c8db7002436d4ccd80123d5a0bbc00902ed33260048e609957002476a4ca780123b4a434c0091dad005e00480168a2b002428a465b8a9210ac2e586e50cb5219e2719140816717bca908ce901651ce630184b308b91cd643486a50e6a1ce441388250c36141443347e5870a1f92651c0f10be61dc263ac1e9025a05c2634c1f706a50cde2688336987f1bf4aaa436d8b560db2606c33521913026192950c980f1bfc9ec4bfd8d1a4f1a5fac1f729092dbe052905e94df1404a3448fb85e223ea4adc60329f521460a088508e231c4476f490783ee4f92482c14729c5240e320944891fb0cc474e48f980123f8247bc50b26dd23d60f6895a91e71bf498248f18df24b22477c2e925610a4e3258292830306049cf48e78e024b7a472c0b1082d23860fb873b0e823d243d78f970dc20d4a46fc709219523763d7835291b71c4c86148d98e26073a46bc3d918bd0d660f0835891a30514a2148cd814a5152464c54d118f07d4172888290f307dc3818878918b0b9c2a588829187133c7e647f78fee3f323b5c3b50ed52306025815c917f1d7c3d5834a917b1324aad48b78d1a1b521adc31303be0d6c18a48b5841246a2459c45f06fe3862458c70128a922b60048201115601548bd9091220922ae00480e71fea02b484848998dde1bac1948899062d22a6004903288070e143f087f508061b9494f48a38012)) (q (ReplayFast.packedGroup 6 0x37046a18daf1ab237646ee8d0f1aea367c1b2856d29e2149ca6f4f1ba7fe525a21ccdc1087236ba700cf1b1c0151060f081c4912f1c3444b4f8f87563e3a7efc1ed1fbd15d638085748883109c22048238842208a9b0c6f926c150de0fa94ec997b008c65e4e5b89a2396a32fc7010cbd227e239889ea07716c4a484cd18e063342416c425105923de23994408d2b143c47b46938d2650da2dcc5b90d2919fe214903a8b33166428a435f83de0d7a10dc1ed0cfd0836106821aa23b007488e536185c64d82a7cc57324f953b62d59518a03b1bfc80e501f899e407aa48c7132a514cb6082949099a31534996456f8ade33422a8c2330aa1538e70d8d8aa9c3370c540853ea9bb2bfca6e8aa2a9bf0c046514e1785fa45ec70b54d79b5e32a41f18dc8a62b2e245c586131701385e17e8f171f6a4c649984e1385d625aa707cf0d04424c521e6c3cd07c2383a1e6ce13079a385a0ddc1b3037607aaa69c1f91f8a1d2aa66c097002d531e7328e6b08e23492a62ce2f1aca39ac7348ed71bd9525e6cf92679bb635d46ee8ed71ab1413624482b7236a47bc7a74f6f9ede2cb41708b949e8b1d2c04d47158e2a3d1281bd04d24cd3cbe244848b09ce117246ec77b11b9271679789c4998b0bc4a7247f1a3fe1fc41414b6d99560b421f2cfab27950f7e5b683e507be33126e6c7190f6e0dea6d6c70d0bb6525a652cdad195e40dc6524dada98a36b41f68dcca98b0f9c1f18db4a97b0ba450554b3801608a2a56cadf154e0ba44d650af8df242baa55c5ff094149b656f926d154d52a61a29138a92f39d437a5487871e4f3a543ca87135928ce2aa870d146527164ec82d91389271e17282d9138d52163868674a90315542ee859b146737e45195471941a2b041928aa0a8d3166c8654a2b948e0b845155463966a2dc269dcd3b0462368aa28c145267928266c38d8107c63272457c8af14112cce59989e09b7b36f44db48af915e0c9418f8a9e941328745048a0aa8930a341895437851e0c52858c1f10dfa42c2a07d40f27c150d643484a0a8470c7c5ac52539502494a7e1ce090cda3f0a8e2c3ed07ae31aa585cb0b042a2cea056c20121121cbc05580ad2389508686f8cdaa81f02541568ea4a5374a6c24553e184024f828ccc70d233150367069388a33346642f353f5a8fa14c477a8394a56b4ad477a40e181c203640f5464d8c9a1bd29f1ce091ea9394e3868e52a7c30ab4a1053d98b6e50c29ebcdf9244e1adc37a407980f20f1a9e5cff504514f1e0f88352a7871a3c94c515f8d1a1bd230fc61f22bd424e0f69092a767049c00b53b18276057c20187508d5f1abc1a853af8246005a8ccc5b10b664662412c5fd15011e4e3c98824a7534c7c09a461f8c3e190c51c4e598b6216cc72c53a19f56089a8bbd27122ed4e7e3fb91eaa2ef3b8c8bb83949db33b6497647c58f8a275c17389e8a19f14648674d499a9208cc61e5391a1e615721fdcd551b2a366c69d8d9707f636629c7d55705f94e0e0f2807d19554dbe22c8fbe96672ac416f8b32950f2a9c16d8a86a6b7085480a5353850e4c4a9a8c2e928a14d0e5b88baf27ce42d2980cab326022c1299ed4711f821452477c13b11dd299e2db8a66a67337e444b4b35960a2acca698b34a667286c50382dd14154cc6a1b82d29dd33ba486f848899df0c540c9443399de0f8c21953199956329c17e50cf8466433a982c50b0c654c0e17582e5148d490603884b9078d1f1617582e516f50fee1e6856d00d60fec3e29240a603085459a52ff994e005c7748170a5fb2dc4a0482d928b22cd2974cbad281e2aca760c51522f618049a2452b86c614aa663cec1198d4b9e729918d0bce19cc2d88edea5bf4a847ce52dd9f3a362a965c651029e554c1694ec187ba3b02964c14f0ca207ac18886f4a5774bb495ad47d22694ace098837ea5632a3c55882dd15e94a7e0a786512aad4a6e39c8488933b26444ce52998e0e1b4a94bcdd9075236ba947d18d243933b66768dae8577343c6ec8d431bba0aec6ba52838e0e38da8e6c51b0a2e36d28e5cd8325363612649d1cd19264f8c4ec4c939926472a937d17b05a11e6609c87991d61499e0f49524a4b707a41628278a4af249c0268a0ca28b251c0268abe9ddf45147774f7588e63dd224bc4970de9494e2c08514a4934d0c0b752458dfe198a91bc071083548d6a3585ff091148ce2fd87309d230f4c74852298de61bb433a4e158a623f02620ce011c2a0eac62052178dde485a0c1c0d501b6060c04984c4a44f37e433852178b0245ea906c7070bcd4816321822ca3e717fc7cf4e618e1a39828f5cea107351b267fa82248d7f1afc36451e981be035c0f551d9a2f61bd218dc2870635474e94b827504ee00dc69551cf806e08aa892c00b22494716092816ea37f3a841cb429785a60a5c16a51b18a163e7a8cccedf252d437686e890aa32f16dc3868df90de9437616d89349b7b0b6c5474d2b9f5608aa3ecc4d30fb1193686e864d0a29349e2ff94128d931b2437a4c939b7a465a648cd271a55323e6478c9307aa32428cbc2e31655464623984711cc946063fb8398a2f7193c3258514898b329c0f5418b83161312363c57b0de91af635e86c70de938d671a8e2e8937332489c403d807a126a7f5c1f9038935a67f5811c983f307c6b483ad1ac945a66fc867297f7) (ReplayFast.packedGroup 6 0xb3406d82b106aa0ad412e8f7303664ea422f810b02f200d401280dd2326010c7d0855f107e360c6c38d931b1e36446bf8d6d0746172435385f316f2279c59c84ef27ce0ff481e44c187021302803c48b209a1222260d23100be000402e8031006a03748b2926104ba096412884c1200e4a943eb8f9d09fa518a952c00104ba017401a805f01ba498415792a4a55f15cc92c52318702000402f80dd2326157c6ec905104ba48c2952cdaf1a1e37749188d9f1ab2376c01193a2a52f1bfc77b528b85ae1f5c4e3527d8c5e122a90bc6f3242d400e0119002a463376c6d783e11b91473634886f49e37094478d4d238b6614fa0bbc6b71f5605da648c70f29f92f3e32386708c0f2f3c3034c8f991e32441ee83ed1a450f162bb83c4a2bf36bc687846f1bad42d6a7d9290a0a71224245927d096248c2828d51928022b2c2a48acca09b12d422e50138aee0f2a7c6cf2528bd3d3e24584e923c23ed2535c4e322f914de29b8a6a8ce71c1433946c7a4524ca22bbc5770d8d1cd623887349917546c011802119152b0e5618aca9d5707ec8ac4dbda91634aa481c9030b7629aa6a3d05126790f9e6e48ddb07ce32a2000c381000134de27590529a2f05dc33b4d038856107c56a4bcf8a9e54345ce4607aa1a2ab2000c0010c0e202a596c6e32169181ea6f80010c0e2cb45e74caf8e0a45a2596ccaf0cee2cb421c4caf8cd22a542d04bcf80ba00d4303805f29be3e0c2af93f70f8a362a303cbcf1a064a94a6f8caf0ae64854a7984070c0e46cc6fc870522bd34560cf88f68ae315c42d04d03a9ae0002657c4390001272e17282d913952f3e4058000965b18b48d94a958c5a1c147e8457f9bf228e2126c57f049a52bc9094a8792062072500c59d22f6271604886ba914713c47a78488913f4deca9186f4901736bc65483ed1bb5187630e8db31bce344c44f8d788ee336f45994725848a53c2337c64719c50d9654a8aa306422b3a000c38100010c4618889b328522ab2188d2af14010006000831106c918761188d371a7a340c44f8d4686cb0004a6f861d26ae0d92334c5090ab5187600094df254a4c7c30e855f1b1601748b28e2b0062350c3eb89c5284e537230ed2a50002538c33b8d8b293a4fdc7ce864705462db21bad40915650d9695394e286233e0c02f40e1a52e3722002ccad1a26379c6bc8db3033e1a9c47b400180020a9c13082ad055e0a643b882f10caa537c1ba86690cde404c6dd838127fe367c002926100be4a9402e93570ab600c4a968509049a1bd418880e0800b1c941b2851d0d4e001441e861c86cb32bc6da8d1506ca35ea1bac0010ee2195414c82a7055a0e0415793ff06ea52749fb4375a5163e3439291cd06e91fee90994af23a11dc61c08607854e0a6402e8035055a0abca6f855f27ee181a1bac005107a18748d586a71af500163df8375194234340cf80048e4b32c468b8d7d0e4a36da303cd9f195236bc6ba8ddd1a1e0d960cf8cbc81e71184755408b93460c844db400180be02fc3b894df06ca202c129805d22ca401c012803500621f5c000862d0c5e0ad4151837f011603cc272d1e50ab503ce7ce8583179e36a2045cc9d1b06354c6848d811ada00841b180f280030e048b283650ee2017401887d704a6401c02f880b0caa537c00082a109ca4ea4451808b083a160c3fd408b817e364c6c0808b01c211b40db8d8c89cb0004150916506ca1dc402e80310fae094c803805f263e339440580bf0caa160ca6f845f01162714aa2841d09c9022e64e8d531b2636046b680650a4200848d5808b0e6620e2000d16506ca1dc402e80310fae094c12d880b00be02fc98f94df056e4134303855b0a160a548f793ad1f7e00044e3ca87138e2cb416f89da800332746848d7f00023622303d04d06ca096c15b91650ee2017401887d7006a094c803880b00be518c6d48e0b2a523efc8da8607259a03829bfcd931a1211cc6c0504d86ca096c8b2877100ba00c43eb803504a6510c8264bcf883a1fee4e284e594ee2a8c56589a9286e2a121b2c2af22ca017c98f92a50ee2537c021825300ba401c01a803107020ab417882d706ca156c284850b1c2a4ffc272939d17962cfc4f78bd1179e1fec5d244e58912122c22e84e50b410d9615682f106ca4ffc9fb8b07156e2cdc10a8d4286cb094c14c82ad04b653e41b24e19954e2b841928a129a830c945a344699c3211a4118937e88d3340c69e84691a8150964e29424aa532e044e38ac4a7af37746d7846d1bad4a2e6ca8da71a164a2c6b74a6b8e0a4f5a123c107236a091c00b4a37946e29ac1908a409f1b54a46d14a6d9f1a29b42a78a18aa5332b4689819f1b6635e46f38cbd1a2554966808418aa37328400f8d0c8ee328b43b8551995662eb42a58baaa8530ba457847c58f8a50a2a87d14919cd54362a68549155d541e530854b14c554165e98ac50a962f42a7dc033234a02bc80454f184421452a76d17b1bdd385e65582cc8ee3538ca6f855f07021dc49ce92a5242a094c15782a7055a0a648b283648ee30abc1538e170b3a1dc27dac48b0912137c22e48cb96c62d842a58d4e8ee3537c6ec8ddd1b3e14641298fb5055a0a646ac8d430b42343c6ba83010a4e158477580f10be6232c3b8536f88be4dbaa6fd19300bd525e30094e08e4b067c39254918c96193c6e1918c86cb))) (q (q (ReplayFast.packedGroup 6 0x89c7d5868f044e08943648fab0016003484742cf94123a520a8c2cf1c0e0542167ccc702a30b3c99f81508a5717d4295471594564cca302cf6f24d908be0f3939e82a308bc2cf815087cb282c0438938845f0b3c3028a310e2a2e849e783e513c2464c11794632666021c5fd422f8c0a0b3c38a8a3117424f3c1f2931d045d2e861f2860528350f96167860514621c549c683e49463524483843e5859e181438a89e123261714a038ab3157e2b045068aa128e224ec37c80871f02330465b8bef192a42141f24a2b94560b9c16c8a3081b7036c005800d1741380e102871309f5181630285df02a105b6102816c993f03c47ba47378e0e35442f540c7993e366c0638c288c0b0b3c38a86050e6e157429883a5271918164f091930c091cde838864b0a5e370c39b4c41a2f641c25add2090626079c73b4a09812e10ce6538fa6859f10cc0a8859b21960544219859b1b161c4c50484350bb2403c41f917b059e4f9ca4b4a098866362c389900f2a6a38dc98d883e90e31884a1243eb872a0e5c2848f92874f32741f58d8c873f0e9c438839e8c0b509c6208b5a88670544a40843302a2403c2eb85df0e2618142988a088c0b181441f4a09874a1f12219c1510bbe171450489e11c0610ca05cd4c30736002c05c94f3082d10cea138c41086528260a885d70bbe1c4c8c98ff113c2309c9fc8a090fd910ce6c08d871b26327429084329c27384c8b24e258bde0982711c6311e51381ea3481508be310240f544ef8be213ba357ce251c521aa4711457d8dfa1aba187c30f0af93816321949c9c07155438681510bae37f6a358dc29bdf437449c4d2d9b4e36943528da0998f52040a84cc3809a2692302c59b1b863b048bd91d90c0a3bba61ec06d246d2d6e504896e93c309740a8499d8386026a412c939124e0c944a443a79c0a0e9c61e47738ace43821bccf1306f117a60f493828aa31804a3582b687cb146c2a841cf839e0f941f583ed1c450f9666183e9197d05460a88773231a4c8c2f48f7107c91ffe6c595410f890f96389820529ce0f923b9c151231a48742f4871520e2362ca1d938c8bd305448c6921d0bd210d480787319b1620fc3e28621a7ce3afa2d8c6250a291196274846487df025c6f741cf9c0e380c1f78cb68117022c4d2415187022d6c2aa88251b162d6c389900f02a2073c27d948f03c21f5c9458f9d284a4c441b9877109ae39920e7c15116b6073c7b881731ef208147d181750bb6050415a9183070e37e40968d2d0e5a13c41258dfd078601f20e7c1cf1b162d6c389933d201e3e74519903b29864a820e7c15116b615543898645230648cc51986230bb610d427a87ff133a402c398415196b6155438986210a1e40eca0494c302a213ec0ef81e103c60104317927d090a03f400b845d078642420a8c71316b615548c986211c9a50242d885eb2076143c27a84df222e3f4c098871316b615546c5900f2326188472694090a1e137c88b85b10bd613d481d8fd32306191c27494c3039e27840a894250ee206c4a4e824b01361dcc35382b1198d445e3178b5a8fff19148e687fe96b70e046c5900f16b64a047b88f79040a415ca2f92a1271908be11783731edd2d6e602900f1b1620fc3e29327086a4fd495087c494b7296c5c0831f16b5391e70a85151c8e52aa4fed4ad13fa276c1758b949c7f17fc22a4e139c7e0b947094e3f92260b9c4914dfb8b6e543a69ece451c5e119c71f4ce384924eda412c8250bb637eca54866727460a8c6719344845f30ac1178d3c904b394c38691170e6e17ac7cd9345104a19d26fdc70d070e19d4a458df91bf6089a919ce530e1a17ac778923315014cf6323800f054619d2993cef50e6e0e9416985312889452609386da87130e246ed4dfd80e2092c2c04ce38b6e45246714dfb848a4e8a671cce30022339a51dc5b71c9d0afe05182be93c33e743239326933b0e54a1e8730879b0f347038dfb1bf926464c8899d13c20c7c4ea41b3947606ca599c70306d1272e006933c82a3547c03c83c7001605423b8cb3313961dc2a78c9f329bf245c21489ec9fa712247da92f11fa515f62be869aa7cf51f49f354d7a2f6088483854a98af23b7aa4ec6ef0c82494a7bcc1e31ef1518ea9f8946a8bf14c48f548899b1622246875441883250a605c906ca84f3e046c354098c8a4c9aa00d27b0a294f9e77a839524e214e41694c998b824f9a59dcc99134d0b7e16f82eb16754f9e05d827aa2cb242c4a382e91271326654182e3157d2fa68b28be9046a08bc64c53a38a6654724e1c9c305c227a299ec00b03263fd298fd17b059d35c66db8d0d243635c2952d3451f35389e28d851f1c4d48c64f3854b13d115e62bc857d1df545966608bef04663252858d1390dde0d1a5d0c1931d41127e2a48dd8893b3c04767849d093e14ec2cb4b4f809a30ba423c04f185d130645788470982152c0d9c1b3169e0c8c5d0504da3c641bc189503d8c5a4c5ca544d83975e2da65b8832514952d2e5bd854b16f128de5b28b8b063e29921fec3fd146e2e5c1918b4a965f2b0455083211525036e06d839a96070c948584a47965e2ab410a8b028b932dd45df8325149d130645788470a9628ea1feca37064a0c7c5b443a392ca10a45bf41b39476291a06dcf6b0fed00960f294408003000402e803100be130415691650542) (ReplayFast.packedGroup 6 0x1db471741bd855e096c0048001037a01540b5816907323a5c12e8253053216847758e3b27ee32520dec25b001200041778ba102d60e6474b91e51f5a06f42e48da904ba094c0c091b30a6e33b412645c9837a00240008e971eba05a41cc843b299253cc12e9091199d06f6004800105de3a5c8f28fad0b9200247ae809b00020bbc74b91e51f5a2e840b281690732160c9fb824d138a53e4665825305322fbc23141b5837a06d47b9498198da106a20fc42b083e10b44c04f4f81323a661a18e3a9bcf4d54000439987323a5c9dc45f9806a49aa1ccce9700123a641cc80350bf10e6674c8009006a3a5c8f28437073117e68f291b30bf135e66d98d131bce475c6bc4f2f9776152c5de4ec1a186000274cd39500113a5e1a2825d001200040b48fd292b71c248d4845b12b5002600492a11b7650ec0044e778e1240aa0b7c2010e5e05bc091903a9cbf4bb48bb4b33890a2ccc22e4397a85e02dc05d83969c9b094c80b4d4588f246da68ac68d24f52ec651e84d316ed2ea60f184fa80132794004456f85f6157a004c56f00112cce9d2848a94a332042338c7293cb0a64157825d055a0d1468a47d59cbe4742004ca2d001114de47c8272892f1f5477143e39dd23cba095c12b14962e942678ba8825704ac5dc84d3149d04ae26584d914a10026157825b0011038e50d8087128d002612e800927c2038a004c25d0012038c156812a849b4c048288d44825708142c1816f231e4ffc09f80251e9e2cca01bc5ff092d0026004812b01c5002607182ef049a47948f0822b006e0022126c0e305f20b5c2808253055a405c9ff8bb08257094c156907304e5038e12d82af04ba04ac2c1824d017e0824071939d1d3202ac90a8253055a16848b090cd08c60f8a126c24d025647842c182d70a6e094c15682990b4246cc7758e4d08c606540ff91071a6e060486e845b1f7e25c402589e49c9b332c3f68c2885370a6ca57424d825609342e4ce4d0b410f8e66590e0849b0abc1f1940d07c60934095825d05323a646cf831308c50f8e1f1824d025617240ca81ff04ba0ab414c8d3722b24ffc6cf90dd156e39dc4ff45c99dc60ab414c93ff1b3e1724231831303ca2fba126c3e30256095c12682091d323fd4847424d87c6095c095824c9c0f1c3c913424d85ae08ec7608ee323ca089c9318229058644d47c0800b049a10e21f1c2af07c532562318d9e94630824a1943e38256094c12e82ad053228c417e83e3043e41342458e2d1d2e445a518c70f05e24c5c8e943e3825646cc80b858305fa0b1c10f904d0ae2394495d83e319da3e04597457189e615c2481d1f1026914de55e8ab30a6e10bc49d48a99152303229bc9a715422af47038a7482570d14384859d0256240c17e853722f613fc0f09330920737e4a01453792064104384858305fa14dc96982ad055e4b844e249038e121674898890305fa45ec29b84f709fe1aec0f095090b7514de21d8a011edd04ae82087090b060b5c29b86c102560bf416382c314623764828914d0d76280464a8dff238240ba8a6d02b27ae2cca64ad04109c21aec50093c91bfe470421c4a3182561b0429b87090b3a08846648f3f22ca47642708a012572170464a9135244a4ffa230cdd11b9e11846d749c5a7fe2cca095d4570d8204aa362c9c50d8a28c2760caa1157a24ec8a68a749b6306fca4d4d9ba3c247949878ccfa772106a543c097150d1b0635b86c10c4e3b02543c1f919c23a9229bc59d0a6e2a1a3ead01728fa333c6d8827287c71f546ca8d9b07c6458a8b2c81d199218228b1c0c721c13f266d38d0b1b4636546b785191f91445e1fe8d9ea1c31f546d18c291aaa3654032851b223943766018c2b184a32f461b509183ce078c0e2508fa3ca08a2844c8f904ed40ee67290889a2b1a7468a502fa4ca32a46d795611b913f4e34e82af053234566cf8d0f1aea32a46ee8d151b5d3f068f79209079535062a485cf139b4a4c9224463939a118c6a082ff064627327d3cb79178e0c945294f939b760e925adcee3044a50c401b841a8bd30c4c0f28b5a85ab17a416a4e8b816a3a2a3f1c6ed0fc504ae274870923524b8424293bd1e7e0784095868d0d1211747e083931edd3e065d68bab12de278c5d39051252d1e1637587849edf40ac21d4ec19f5620722f8d2590be1047e2d5811e92b728c4250422f92b608bc9cf84b527d912ce29786ba892f526425984971d812cce5278b7517762e945838b3312e139168f783fc80fb01f4434434d86420d32720ce451c813cfe66486d49e53512c2ea4eef92ee10bc5e34885862a0c4c37488849d8317fc7d24eb7a6d2462a753d16315e521ee43d84db09b22b3a43dca1d09ae283a079c0f310f53a5e7538e4509823a5a753ce4109823aba74bceb708da399a231d42316f903ce079846d08c503ce0798e6a996f32dc9f24e9593ca2adc73bc04b12e13916722846d1c5d38a63758a308c0747bc9d683150626180c9664e0783ea16aca0a4cef8a96173a663c54b1e7d12f608284bc9983021c0664bef862a0c4c904818917de4a6a65bd02f0b9d32565d8843b1b512fbe2518ea70dde33ba5d0c2f9000115be2b785a094631bbc379864c94570bbc0004a0999323b3c75d446388c6398a4f0c3d707da3a5a4cdc2e713351b2614393530dde0c522c8c57b1b7d0de61bc85908beb)) (q (ReplayFast.packedGroup 6 0x3f246ca80231a150b0e02a8cfd05fa28c405780df04a24a4482182c70de20b0a324d22115c918062a68be48b773b8c72f42c3858616ea2fcc20925a915c627486d88aa7265419289d68a5715940de43e3841202c421b80ea861f0f6472a424d96f2294c5e18c09178d092e245910510d20f8a100c01b219d060e35490b71bd105be6f086a71bc504be300830f0de9014e0298552824b33840b841058abe19a494284e51bf21aea02ac077020a060c03b812d020a015403b82011d3104160b7809900ed024e37686f10da501de03b8201012622b406cc13f2a8d024e049919328b5035687e81a88127024c06c80550402035497f8077002222b206ac20103d205c40918ce48127024c1bf80d902d2015403b80930402054c8c9810501aa0be466d80ff01c20abc097410580ee038406c820100ee3d8c8c982ef234a0be4004824c81b301dc06c81231155036603b8201249101de63380d904020414428919300ee4bfc03086691dce157c049837f01ba4d5c4208dbb0ab637e446883472826049415a82b305463bec9048f6b289a322ca478571268236bc6a18dc11aea36e46e78d0f1bb6147c2b280f10a5504968c980770abe04143348ca480ef024c1bf8c6704960414100814502e2036476d80f910a204942fc8ce729d2024c7c180dd23260ac415a92ff19f219dc03b84a504c24f5c278859d0d89092e0928c67086e4402092cc6701b2092c0a290f109561924092424b98ce0364100810510a24bfc008809306fe3e0c12581631e120ad41508cf900ee4fb44598f0311f23ec2459c677232612949fd8e208497041463380dd01b2024c1bf8d791f06080442892ff0022464c0b88e871b0e46946e587c911664a9c311889b0a2a092c6a6857304c122ce8c984a511664e3438a93cf06e651fc717819f1a49372e33b82b726de12926c3c243216935e67c182010126464c15882b31d0e19dc9ff84a49a7f1a3c698c7090da533ae15a8ca59bf2460a633c10510a208040ba813f19b640ea082c10501260dfa097cd7927fe04ba4b0c7f7073504168c9945b12c203641009193001203740b281eb19f601dc67590df05f205a40498153054e0abc7df812f02092586100940e8c13319c86642c38586087ca1086088463361c6e582311a7d1a5611a8d80894b157c09786051b1d079e5368a0d14aa152c52940ad83ce02b2097d39328323cba092c093040233e496040ada1be504c9a791f2815738a42524093840202ac097809300aa3d3a049c201015604bc05680931d4902ae055869500aa08044b08095024925861c080ab0d2a035402a820119b60abc77446939a6230d228bceb90a2e39c428e8e6e8a2f145c34946958156025410081311d491a4e28c8e728b2b3bac34941bd8a3a16547898f06831b0ebc8d683a4822f4a848d6943a81d30fa474840ab8156080408b80ab01d20e041009193026205c409f8145194e063431881bd04a625820ded193015603a48c48381026208040b8813f028a329c0c6862f0abe18c4151920904c201eca4380bf037a382c93883f91b2232746458efd1b0906f62318d7e831b4a6c15b818d0d2a0a5208bc143234d04166898db3195a37946e981171b4503a605680e901b206f2074c0ab01d204c47ff40e9840203a49ce810520ae02ac1c09193026205c409f824f056616fc7da8f51269e13cc91a41bd81560804997410583ca02ac10091a681570e041009193015a05a40b282af09160a9c08284df05f20a64a2d81bd232607ac92f80ab078e0012082c0ad02d20e041578489020a33ac03b91930702516c0de8cfa800b0e3c8288004849b329412644b9897201e213dd05d04f632649c34f0f8a423c3a092cca7024a05c28bbd21726253ec64e08fb124dd45962a4944a8d271a4c28a4b4b8c0e2d2a8b1ccdb0e5d1cd628e8734a09b2af42c68ac080830c4c0f381e51dd641346658040a29b24f44a2858d1291445e6d08de31bc235dc76b8d5a800b37940028da2a1d3076c06450e1925222ba698cc13185230dc76b8c249a5334c41ea8d28a1bb32241f48c8491af318446b8c58a19b318462c83dd17e5424630993baa11f40648e78274a11305a40005073801a422267ac08719e941be8ed8afea05f07a48744fd383be05c26a2c1f3019504266a281089f5b07dc8bc80c89f030c4c904906e9d571bd429f86908243048436d40f581ea369a4ced543133924a64c8804b12513a6e2ce90f28cdf0bc43374e978e124ef273fc2052ab1338e34b8ce29c7702647554391a50a4e421b1c3630721196e37f865a9c1f1c3499c4dd580e23a6a69dcd3b1afd35f62d285a7102134661ab955106a9230617588c080fb07940f4807c991b32d40d281a3191932d668c8df3034232d245bc70909c222da667c50b0c964d1247cc8f90b7609da5f7c6051b1511ee2ce94d7103900de23d803692c346cc6a6495785ce0b844ab4931a596383c7804929a7a224a44b0831f12610e8e1d18b86938b4d9c51f488197de271452445bd9102537a20bc417082a16f41cd4b5b9d9e3aec5ad4ccb8d2641341118514992b10f473f4c6da8ae0dfa5f7c4d309ba2e6a521c381001127162688a428edb0dfc004422d99ce08b207acd7d1baa358407a8dc68b9335646cf8dc11aea03d46e74009837a0024a2d80008a6f1c2486141bd801200049aa81bc8733) (q (ReplayFast.packedGroup 6 0x177420e81f70b0650541738d4e8723177405f8419146e0e442ce816915290e4605f85dd102a106451b831d1a9e0e448584815883228dc316831d24aa1c14316859d02d245a239bc419146e1cdc6de8a628e6f28fc38085dd083a353c52582e7009e233444045dd883228dc18e85dd0b3e1cda2eecd4f147e106451b881505ae0b9c16c85dc902b28fc5b08703146a106451b831d120e1ebc417881516c6232c30a88c10ba5205640a854d1495205646089072456205452c48c18862292a40ac7050c5a1ebc41787b10f9e0db42e78a210b063b949888e6d0766132483a8a5e872328fc0fb854105ae107440a8b61110628fc38186150722298a40ac0bf02d228fc20c8a37063a33b23ccc05103ea1c0c2a68faf1af11dee0fa8419146e18b42c1859f0b3a2d8465785ab0a82507c1728d4e8723106451b831d0722106451b8a4b132e455459382f11d250e4631682f9031e42c433b86430b3a0e42331c6550b8a353c46582e7120e1eb43bc804f0471185632a86e50e0617146a788cb05ce198c8fb89068437054c2978b63147e2d2420c8a37063a464c2cf896504362c9c30a8a5b0226237c5c286870f3251942a08d4f1c36012c46087570ef608e23cccb852326259451f843516e201346828b831e024eb495d4615883228dc2cf831d08c9086e20c8a370b3e14bc5b18a3f063a086c2328a5a84370b8c09c919312ca167c0f681130f32084c46f8b850436028c0528aff22622dfa2d2cb27027214bc5b1863b02a6324c51f8b4911a6235420c8a37063a1bfc50088df170a119452d8fdf0c2a183c849821b0eaa133c343817b0ec2201440a910320ea16a42d285a700c6434a500c52f16c615c44b2861916e115c62b8852f083228dc2cf88cb00aa386c2af8d8e8ae301542978419146e0bf45008e768a5f2dc420c8a37147e18b418e88b70a5e34c42b880830d12296c1bf8d4f031e00044ec8051022631746058fb314a114be20c8a370c5a16747038419146e167c382862d0a5e2e0c5218ecc8a5f2dc46a78419146e0c742968e0913b20be429790b09c132d2420c8a37147e18b418e88b7170a1a1c0288d0514b646a42b88e9728ae0e1c10481689a0b04ec0f684cf1a0a044c8274dbd8e0a18b42cf8d2f0e5a38242f34ced85ae107421a8a4b14b2013c05288b114c63f0c81e4881886a29622eeca631d262c9a20cc419272e28fa20cc32529b10fee7bf92a71b79097e6d49289075d02e62ef85dd0bae166c764825f0a623fc46e186910bfe4d2405c425f84be177c7a9425f9102166c764867d0dde167c1c085df0bba175c2c1949511b6419427f84c903c2078c20c934107f60c7412f8ced26850fee000859b0b3e177c2ee85d723263b6c12b9119238241b40a883fb08c6383c9c74edb99da25bc6c180c69103166c1c085df0bba175c8c9926924c2017c44094a29d931774782927b1bf2157275cc4731fd13ad62af8c0502a101764599394806700cc02dc05b00aa0172755c38102a10a4e12182930e493a6681b82788f4b12c49094781a1da3c5a193d1af06021e043d283268943411448343ef87de3b24169402589423a0401241778e0a05dc6574e9181264832041c6eb010539ce36186b928d65002064c1f7019139c679d8260898b167c05ec5550935015e8c981c10372025c9e5815100ae02f42624e6fa3263014731c05f02a1397e70493229caf013449e49ef93de2f445d28bd312f6378c5c04e4784f63aea07bc0f723d1030e0ec80c3035938be22f8f9f01e538b627a848a9c5310d47784de388622ff26f0c2f90c5e0e1a682c17d1a09374e27c84fb0e2610ea6e5c2c1042644c26e2d165120d19fe1da867e9b830dcc21f8e629b0f05a42f34d698be603c46b44d7985ca0d4a6afc4351dd9353609d91429a8707d431c82e923f134960258d0b800230ba67cc0a52761339e02f8c2e99c316a42108eb498cf0ba47944bfd83e6013438082e928c251525f2c0a51392100c39d4b3786e636ba4e2c0550002039a075c055000203aa11fc567047d2386010923d21a1005600a90c49167015400048ada7b60db2455c63117f91f9657f8b7f0fca2e0a297c55f0ab614bc38286f50d6e19d244fd1bd071d22060a28e468f6b43cc2ab473989be113472b84fb0dde4b92362cf9f1f4a04040b8429b85520a6a2ddcbab12de10a45d1416982d2177c52143c5801a016a05ec02f017909d6043947e82d30abc13a8381001228b42ec85e11456107416b8001040a05a427d859b00865234129805b272a40844d0800d28a20f149968fbf27ee2adc5838971166e2dd410a88e10f690f1691a900685ab0e4c2514275855e097413a42c79102271213ac2a704ea0bd452182ad0b3e3ddc7f5825305320e041898d9f2876118a13ac2a704a6290c156859f0bc217642cd838104ea125c14c9227145a10d417e82b923b20b1c95d8ccb0d8a07fc71681811f8a227c39c85c884eb0a649138275145a10d417e85bb22f63aac1e282d490a30b1c11342c395762adc2678a0c815b07bc04381a8800b001404c834322c101060208d5f1b8a48e46bd404187aa371c6b98ed71aad001602082a707020b0c14c919319f61fec0024041945a025415383810586015417e931923d20a6476c82510572037c8c984370b76010436292e10db21c2492080ad0b911b1675f8463221e) (ReplayFast.packedGroup 6 0x29545bd93d702f60c7c38184c92401048615682a10b4a09742ee918d1fb64c8c128902d25660544090902d23823de480c871326e917762d28251025a048c2ee853319aa40648e0906c8bbb169409882ad06fe40b40a845a58b4a0ab4000813322920dfc0a845a580020ab4128825d013647040368eab203241b46ff852f8e26179a288c6af1bee37cc3528df4843b08cc3ee821c895f008488d44ab834611bc1bec023023a3db41be448f815e03aa23dc3431f8911de66e8d628833148430d43a38ace3c8478c439d89ae4f021c8c4dd278105761458cce81571bbc3758fab10a1024e87a8fa8811b0ddc055815d063e14bc4ec8b6300aa024c16b82ef1a9e2c9c31d808d16fe0e445b088cb0746273480e439186ee057418f80ab13b201544b2808d16fe029404982ef164e353c15281ef0a5e05ec20c8a370e0e34bc1c88ffb24b62dc49bc9479200a351c5c1439180aa259457f94dd202a1e243a18b71009e109c4e4408d873a10d4055837702ba0c7c4ec809305de2c9c6a782d7054a01544b2852f16c6106451b831d16c2232c37f839115fe02ec2e08b710862013c3848501040a237c52d9503170a133c288808d1706212c25587a7223d0e4602a89650f0e036620e853681270ddc0ae831f0156276402a896503de14bc5b1809316c21bfc6a780d915fe50fc5b840d981b20ddc0ae831f0a5e024c46580ab13b244c480b8fcb1b1e4f3c781872481b30ddc0ae831f0a5e024c05589d900aa353c5b18b610dfe25940f78b7f11ca2dc2049c0ab06ee057418f89d9083228dc1c882a5063a081438380930a5e11dc7fd80d9180a393a23bc37702ba0c7c05589d9083228dc1c882a5063a4a645b8805512ca353c027852f16c6153c102868b0e0e39b4951839d083a10d43f280d9028a256a1cec37702ba0c7c05589d9083214dc51b4391854a0ddc0ae831f015627642978b63083228dc305863114b60e4418f805512ca07bc18e8a6f11be2dc45c18b850c7210fc2678fcd100a201c3fc87f30e82123c248847708ea076c0cf83a1073a032a1c8c37702ba0c7c2978b63164e106451b863114b6189c15280ab13b20c746a793cf040a237c5b88b850a9e133c2888b83028a036470e947912b50a9620c8a3706ee057418f80ab13b2167c5b08a430a5e2d8c37f82a500aa25945b884310b3a160c7818c4108f6084c83742a5883228dc1bb815d063e14bc05589d90b3e01545b0896516e210c45b18583164e18ec9e78d4082bb02ac20c8a37063a27440ae8b63054a0be485842a58156274420c8a3702ba2d8c17c84ae82bb2d4c5a480ab13a201544af815d0cc62d820aec0ab13a20ddc5a481f1083228dc18e859f054a2d8c0ae8b2705de0e442a08a6f16ba18e46a785718e020b9c9174391863a106451b859f22790a9617c80bd0c3d05766a78b5316920b741bb81f10e020d4c3d688450a9e239a055c419146e02ac0ae821b8b3e290a0aecd4f06ee02ac0a9821b05fa14bc18f831d083228dc5a980510c5a22dc5af817d00020b5c899931108ca19f42648a5b022605743a88801095a32041bf846718b9086e6a7837704360c7c5a9805101560bc45b182a505ae106451b831d0722167c2328ea914b50e461bb821b063e02ac1788b631a9e2d4c2a780510721086e05582f102a600046a78377083228dc18e821b1196290c5b8855f00a2119452d8113055a303a1c8c1530002157c63e40ab82a6106451b839116c602ac2cf8b610b4a15c44b28b71009a152470d855f00be310a2d2c39116c60ba420c8a370156167c5b08d4f1196183c2d240ab87222d8c1528377083228dc2ee860b0c62296c7ef80ab164d0a9637f870104362d82055c39102a6386c6a78377083228dc3188a5b02262d8c30581ed054a0c7c380866123be2d845ae87071a5e1944786814f1dea1bd442782890d1a38e4aa480aa854b0e440a98e1b06ee106451b863114b6044c3058b6303da086c5b088cb0dfe477c5c18f0d1dea0a947e58d1e8bbb0e440a985dd23262d846a78e1b119616943078b7102a6386c8c980510abe0004621460f87222d8c1bb831f16a61e6491082131dea2d722d2c39116c61bfc1bb81ed164e16946bc87ad108a3bca2eec39102a60ddc6a78e1b0bba0c7c5a98051226d17761c88d4f063a106451b809316c6086c4b28b6110fa16945c18f0d1dea0a2438488b708ca557424e4391883228dc1c884af8b3a2a521c8c419146e0c748584377883228dc18e839114c60ddc25790b086ef0ddc4978055132e0e445318a4b147e07d48c98b610e060b5c1788a2f1a9e04e46bc8051213512be20c8a370b3a0e445318df90e0a18b41bb892f00aa265c0488a3f0ef62884a968fe721490e461bb892f00aa265c51f82e903ea464c5b0870306a61eb442283910dca49142a48a4a872328d420c8a37095e138452f8687072213a452d44af86ee24bc20c8e77146d0e462648a3502fe0ddc4978055132e28fc174865503ea464c5b08703111e224420c8d4f119635e4330941f0f621ea428e860f0f9e204c25786371e3d0dde51f873716c20e445b186150bba10740fb8377132e0ba4465888286ef28fc39b8b6107222d8c30a8419146e0c7440a88df14be28d43438881164e177420e82ef14de29741bb8d4e91031c0c16e863b233a241a40aca3f0e6e2d841c88b630c2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59445994a7174200040ca815327fe05ac70f8ec5006a51e428b93f71f2253120b5c0011166529c0fc902082cb000c03d825f19f501ee15382990002484c2f7807b0ff605940b588a1017644ac715411d833e007c07885f306023d6408e43df8a4203c42f99206808337b47358e5500ee3592001c00102d605940a988b304be1a1c1538299055e0ab49ff83df071e0944a628023276a065400187471dfe1df43de80411b4a4b3c6cc43df855e0ab49ff800102a6379c1ef825f0d0e0a9c14c85d71916185425782ff011a065400187470e923bfc3e1873310421ef42958db71b6a32846d5851d1e1514ae4188f071bd112be6458d710a5632c46e38de9033e019c28f84ae8a57486c6bd8d730d4e14aa30acda71ade327c6ca45d784be0a9c14c82af055a3c6a1efc25f05ae2e841ef45cd91ba08e21efc00100aa379c021805b272a42b4678805524c22dc44b78ba3175a0294458805511b616ea1ccd39507310bd662b8c45197a30e212fc2f504be05a44598c2e84bf0e0414c82a705ea094c4f2800907be097c1ad800884bf1bb437885d70b6616d418a8f671d82097c2318c2887bf544400442f5854e0ab4021838105ea0974004916102d254421adc7130a21046605c811885eb0e0417a8009232605a405c8043075d0bd61c08009232605a4153825304ba0e04021858305320b5c4f2835b05ea031c496867d12ee25741ef868516063d9c4b1435b86b6173476d42f588c60bd43578615064651ec56046c79e1e21ca357d47712591a4e7c983ae8c2b51d44ae446d8a321aa423686148d0f0ab4687467da32625ba331c51d0c363fbc42b46378efa03b42f991fa81d73d2c038809b016302c410480ea8c3f2044291855a8c2b186c7f7885486f3340c561419b90523d243ca8f3681df0bc43eb40c1868a0982013d12500b50066032851f1f1e0d842b3819b032e006443583791036447437d87b701821df411e85ab0ba620cc0ee80ef004e532a03ac0751d160f2207bc0f702690a1607885f3245903e674783d50702399a03bc0f10be60a12037c14500de01da07bc0f901ee47c2307c0b9219517b60fa8d788bd702ec723457f8e1215fa2f4c7131c51177605a944c83130624a2443798a3e0de203bc077013517367758fc08b93064434c93b68b8f10bc2118bb28b4b18ac79e45818412137ca15457f8d1a4eaa2abc70f0cf2324490245118bda02e42f544c19b0e17b2259c59f068a237a200c205266d0ed6052817d076a02b43ae87e1100210043718f4088a31bfc37d8bc8854b323465a8cbf033e347212ad1291ed105de2cf84b316e2086c0bb82552082210415284c124a22cd212ac59d0b3e12cc5b8821b0afe2acc5d690510abe0b9c6c7417789662dc48208a4b03e2167c5d587030b060d443d7882f0a2205dc2e685a904aa2e8a0bbc3450a8212cc2cf859d1afe2acc828817725f9095620e859f175616742d185ab0b8e2c1422890170f6a09546d1451183e2507483e86e30b4616a45828c0d17462d4c80b823b22a1130625988a9054912ce19c84b30416435a259c33914863da222dc45b0e061bf45ec445b970e1bec5c54451a26214f48a9435788be3efc1aad1bb0962143ca8f845b24ea437a141c4511c9109ee9468557096647920e1c059238600bc0189104830707a416891ce8073417464c803904f505be696818302dd04866d08d770602356a07ac12104b2094415682a101ea0d5c1aa8581038600046bf8c270a224382090c25904a20ab415080f506ae0d542c081c300020ad4090825d09820a0c2888991115e24a41728c2518260c045a8451184b2097415a8581055a0a8407a835524fe020c5b684e926d90a0e1ab8355057235bc6d28da70be614742d2845f0a22186c93f8837261a03b41418d9c8b4b000403f9543026a526c482866f1f961772288cda71b4a14746b785f31aaa117c30d8837107203b44108283299e3674986847d0b49130612c8251055a0a8407a835706aa16040e182b504ba1a74260864716da4db422f8d9f00021442260c69d04b2094415682a101ea0d5c1aa85810386000409085950b9222bc26089291865172609082ad054203d42ca825904a216040e18001056a097403f85dc8b2b3f2c742931e88cf52f450d43579dd6332c2214355812e452470b41c386ae0d5428481e124dd03d612c8f6703860a841568581056a0484128825d04b2165493f9011113a4c3407a85c908ce35fa2e4c25d056a096412881210b020ab415081c30b2a42c441f44679aa636446b68d811b12119c76b4595800216543b88d7f184e364c6a98d911ada3b5c22f813501f251248704595800201fc2e48f810b2a0c5400685e9221620fc7fe85dc8b93183c44e930d0b91183e307845f1205183e0008693222e42dc8708da48b4b000404d94a726da1c7422f8511915e24a434941c385420ab42c082b504a2097412c81c310da04cc79c837f0b4a14444e3942509ae05bc6d045a58ee236446c083cf1b1a0fa45b2435786ae346415086eb2689160615682a1024216942af81210b4a04b412882b504ba1b1c1c394a70b0233aa2d2c2b50cee16922eecc291afe368c6d382350cb22bc455789471d7a1c0c842950b14fa405c56b40939f0202dc04945a5a05a04841288259056a01fc95993df1ee20c4c8c4943b025a04c45de8b57178a) (ReplayFast.packedGroup 6 0x16d48a99440823b167c748411b809a1d643a190e9228503b62a7857081d707cc813914281bf0cd469f40d797022e5c2c68b92814f261c4c2858d12f5024e3028adf168a534458f407b89a61daa03bc2410125019e293821c80c70de455a4053a21a4972014c029003a146c29383ad00a501868c98e62808f14cc9524041950216dc66793d8803f49ec33c401b8e064f1a003c7ed009e014448b400381be000c39980d70be60844343851d003e17140208837107a1efc003801b06c23c1c2c3861e800f1a1c399807701ae000c00f85c5000e011c343873301d6035a00dc6870e6601dc00d80d680831ccc03b80d70a3a1a9c2f9861b08be0dfc06b868708e61ccc03b801b8006007c2e2801b000f1a9c28e85f30602159c94386370f1a20dc3bf8617047e195400385590a46328a00fc0d700ee1ccc00f85670c6e06e200fc6870e66018c06b851d00ee1a9c2f9825f0702010423986c7003e14ac1d583a11b92011c64d889f19bd011e1288d5880831a1c39980d700ee006e15782ad1aca094428e806719a500168c980551365000e023868700c6035c39985f300ee00143538003039a006c076807b05320abc1568e6500c201040ca82510e6a3592020cfbf04a2029c02040619dae09446b24003808e01dc06b80050d4e01ec39985f300061a1c03084730d8e3b5c1288c1e81db1a9c28e8471034635a2030c0471b650016002804786fe117c157807b04a201dc12f829924cd001603d80d700c61ccc001825f0d0e0abc1568517023a11cc023806102364a1c3c880ed0e9a1efc41b88091d7221548d581950756195404d80051d45046e03d873301ae17cc03b806304be1a1c18082511ad60eb40e683231979011e06b868708e601dc031801b0e6603c4108825f02d60674014804701da490c94382b9060209446b38ecf1a69011e239801b0e8e1edc08d80471d7106761b080f104221c643918747106e1e3c1ef416b86c200ac1d08dcc823b097c734407b84be01ec34380030e66018c03b80d702d60abc28b8e69033a067c078847320060df408e8ebf075a335c4f091bd1ad506762f9801b01e233fc66c8473075a11b4801837b039a06743db86a320ee175a03dc25f055e05ac28b873301ae17cc03b80030d0e0ab4353806717f61b1c66940678d4e067c00f832700ce23dc03d8fbf1caa1e946b241cd875a1b1a033c3dd00cd06e640f858e82d71a1c39980d701be03ae28e837f08be01dc353801f1951037e12f8dda81af0abc6ee40a786ae03aa03bc2a71b3d018e34387330006097c15382af05ae0e041d4807718ae05ac62280a70476018c1288bf080c711cc01183610be603c41f6866310ae3dd41be86a10d3e1edc3de81ed032e03b44139243250e46ac09c90b90c761e7c3d0879d0f2e077443082c100c6158c10c40a780060e041538077188a0ea41578c570d0e008c39985f31daa11cc1b0825f02d603c410882d7182a159c06b8f071eea0df43db87bd0f7607b43be80ed1022209c4109243250e186c8d58139060e0c1435080df035a532c78c823d014e35f479940df8c7a1d843ae8797102614a416040d787520a9c03b8003182a159c1c08c45055e315c34380230e6617cc76a8c5104be05ac14c82ad07c20fb41ea8c4b17e2312474680712a46035c62681cd0372037c04d41b998ae311423983610be608440ca81c103720bd440487470fde20442248523091a0e2c8f58c46839b19547aa92d11df1037e8c9855f0009035e0018077054e0e0462283a9055e315c34380230e6617cc76a8c51055a12c4125871c80ef000c15782d7055a1a1c39983a9039a32041c085f30a3a1a9c03b802308e63b5436388f71dae007c1428419032a06746108beb106e20f407687ef0f7e4a1c78392cf05fe0c0c1f08c19183601c404d919301ae037c1aa8c1d23fe11247e38f4086ab01c425e91bb1c2219a495540778d4e17cc0788c171dae0c0403b847118223e2c30a8c5918be12c45f981950e3907361d483810d0e1ccc078800304be0a9c14c82af055a112c36c84ab0a3a1a9c29088f706aa317c0e6846e8a4309445f344ab98c6321486e851f0955112e00182af19020ea41c0873300061a1c2f9851d0d4e112c41b861b08e63172225c3a907021ccc001825f0d0e1fbc128844b17e61dd439b8c5a88971a9c2f984730832198c41c882123fa2fdc90987a5094e112c5fc43a987021ccc001825f0d0e0a9c1578c8918aa31841d48c230e9223dc40486a90e8e3bfc64187ef0f7a3c1c128860924261e94253844b18ed0ea6157825f00063224343838118c211cc2908733054e31541568301023a4a1c600879101da1d343df883710123ae48d581950caa01dc63580710136464c2af8c87000a0ea46384749833e094460047378f4a18240338c588d8f008c23986c681d712c40754735860218521aac73300061a1c62f84711dae094460b401f803e067c6b4424b838201c425891bb06aa547c287824a8e670a646ba471d9e9601c41f1809a8c2b1e8c94345d781da4a1a033c56500ce3c8c87294da8b270be44f543df88e60f7a295c6a70be6186c2c9883888df11c423786a51ad2295c6598c3b0e6a013c50e44af9d4e2b02237c01f0036008c5f9416b8a3a1484719416583e247d203dd4c7232211bc75940038702097c34382a705320abc156800300f6)) (q (ReplayFast.packedGroup 6 0x52490e8b1d0a9a37621d0ca7902921c141d08a391efe0d5e3238356874305240c7c62d031e0e1c39686430ab50e5e0a482d915f2191c7ee8ec726a6063c13e8a2315f60054590438b9dc6024a1abd3a101250d567449454836f0d147818e830d9105265168149137a2c1c04a894f06ae2c5c2138b1f17fa2c02076c1f701d905260a48b1f06ae0e2caaf8095087505261ab8b1f16021c041028b17160e02544a783550e2613ec587814916320e140db82d705ba2be4743812d27ce050c51193b5261106de04a894f014a109ca2a804f14f105265878701012a253c0fb8b17014a2c1c213837f02920d4ca2a87b100861d0c8c780cf010e288c0db92a128763a8490c435596022c5c04a894f163a0d542a4882d05ae3f3c58c804325010e2e58380951ea6236c580814906a90df65808afb1a960c848208b2086af0d5c58e8379886a0d6e2da835a86af2c1c2e2855f093e2c7a0a4c2e714f103be0a48cda812b0d5c8c9809506f201544de82e5163a17543d688450e0603bc58f854b2616239c58c8af9000653a2077c09506ae464c1bc8055137a0b9458e85d50f5a1d540fa8b0700a21e640af82ff042604dc0778af8812b02540d6c4ed00aa00040d64273899239da04ac35706f20d24139809486f716a4463427380aa0004057820927120c741fe9279217e0dea04ac0550002394420e80af2712464c0d68277012a168c5278a69119226620d6c2511461025602a80af00020824518809500fe09dc13986ed06fa40ac26481ad1956087c81941ad83e20d2402a9193138e16fc0bc81ad0ebe1eac9cd8f5f17c50df605782770dda0154000820927120dee27884fa86f30d5c02a919314f22b744d680af0e0607d4000938914260de41f18a31158a2b4403f837b15c2163426e907920ee2b6c0ea8a9686f701540008ab7015e4e241bf837907c60d14286947d1c690de650983491c320c7c4548a9686c31bec8b7435786c20d5c1038b0106f610dc1bc437b8412123a1bcc36106ae081c5808b75171a0de45c88385072e36e21bcc70f0412464c3228fa111663dbc05792c5088e0254434943522ce07ac25a947d0a1a13c21b0ccfd0caa464c5c98b750a922dd402a89db232627f4553855f00a2387463e8a2b05f90d5e67e8b9486ab2c0458e8b1710f2253a193c7071a290c368a3844d09850c1e0c28f30860b2f7c5f18b93181229a2181c12d0e950c060f990aa85ff07d487742f5825a0ee20b7d0f9214e29ca090c2f51166026404a825900063e0c02a82ff0242191c65588fb16da0a8444489911b3d048617f82f51166094412e825900063e0c02a94250ee20c04181816f056a0a8c317837f138e135c6e88c311a22377c090860302aa08d44d14303800622cc02a8677090250ec7ce430180aa000c7c188b306020e0496f4301a32636ea17fc2f504ba096400190b085eb000c7c188b300aa20fc8c983e307021f142af862085734a743e242ad9696181c55042a793b2012c551413599ba059c09a42998f02026a148c2e927310a3e0f781f113b201544b242858c4e145212fc1f92191092e218842512f1091e80680b91e5508fe15181828463000ca5c421d8e2610020d9c29116d904762cd870d0172489a078c5a50c561a343448b3281c310141f540938006024ca0880e1000201541e28a3a81c3504400080932262015421d80932822000486186ed1d31024e1c080930562000c049811d053a092a049c003012650440008d3b023a03848c4867727be14dc11f81b281c3000c0498231282200048c4811d01e219dc07093df043a000402a828f272a016c4c1802f2a49024ea08800100aa4e540019189023a19dc9fb93df01260a8410ec9c116162ca469c4093823a000c9ef8677043a5044000918904964ffc143828d051e024c244825f061a091c1028f7284bf47bc7ff845c843b50440008055272a04740788003043a3d741e2843b194e3a2c10281eb047e064c45b8d9a847f04b4a69421da822000402a93950006462469d80f11eba0f1421d8ca71d16081410e823f04c203d4a69423fa3a2260210ec08d0136086613091d1071d047600194110002015415a82b326aa34ec08e8219272a534c9fb846284335044000800301e20ad49aa82a3138218c43169411000201541e284a508d23ffc3e4411d8432504408e800100aa1bbc37886970a2a4e5429f4219a822000415182b32412329c15a80031fa63cc208ed4110002000c15189c126aa0ad407885fb0c4618a423484a481e3000c078825d023a3984a08800100aa4e548c690712abe4fec69c93f727be2c2a08ed41100020154078825d272a000c8c6907101ea054c151928f023a08646c08d091ada389c9fb89de84335044000955f27f503c6a0880012abe000c10c89c1023a087412582b31a7603c402e93fb251e396444d86231b8503c600080551b1e360464e8d091ada146c0cf80f1047e400a125d411000201540a9861d1b2636046848d6d23ae08fe9ca93f6843b00044e0955f056a4f7c33b813101250476001845f043a0ad49eb82b52822000433b93df2abe0ac40968d3b023a06cca5784f0843b08fc10e85fb08d108fe30e937e843b117ca08800100aa4e549ff94bb1c7a167c6e194e10c8618ca10cc2a128220004001821180aa07367ae8ca711c506e600182b6833b143c519951482d7) (ReplayFast.packedGroup 6 0x28fc532820b068111a68c9892f22aa11a222ec055132d103e531845d081d11a65168a3e88c3109c5f2445d806e265c8c9892f14960134685440f94c600dc4cb8a61145a283c2078a4b125e298451f870305ca07d45fa879911ca2884109913114b1103e5168a3f0e0600dc4cb85ed0f5e20bc5258cd12a4e2962204c13b03ea0b6c31f85d50f5a1d543fc850302bd00de01b83b7a6aa28fa01bc3b7141e00dc22e8a59081e102222ec3b700aa3e8c1fc843a876f283c7d1841d00aa24bc7698a4b14b2013c5168a3f16de1cec3a087e10f5e0edc207c2d9081d0ede02a892f03ee02941a983b70dc240c452e4457aabe28fa226c33d2961112e4cb82eb141d111e51f82dd80aa24bc2238ed314b2292c16e83b7009e283a16ec2d705ba4ad45174447888e11261738a0e888f298402a892f149610662188dc4806f106402a8fa30876523c3878205292623442e08037249910665258055125e106453044099496298402a892f081210665108bf5141d102602a892f14c2241c3d687970e1e29742e080bb08121bd4a458a2f027a5222204c409081f0bcc51744098176170402a892f120e1eb43cb87f9291e29748b982131932102420d84b72425102652e838321190ede0fb80a5076e23344e488b10dc21cec53187e121ce23421dbc42714950aae04381248387077c1db419d800230ca0b8d0090125041e02a81451e8e3df40b880351eba392a077c45f28263efa030d4430e5e0534077405983ee480a02bc05f1eba02d404d400d8006003402c870d2326394c94783810bb6015c61e8a33033a041c0a88061205a3d12083c1070aee15ec2048fbd0c8e09dc9d0410788363aeca1440578006016494785db070236f4729840f0e1a0aaca5481c30d22106404b9025016a015c0308107211d10662ed8381232647042788f2d1ba605440f1827720d90aae8c9870d23060aac7a593c5294d103e00191930c5e45fc8c194a70555102e24285ff16650aae02c82511c09041e10f866e807f191c9d0400da32603d402c8e53001a464c8bf8435274d00368c9803f23e200341bf8059068646648d684192a96041c0dc403f807e1c34223840b081e19c4155921c881f00fc02c85e92431102e01f870d088e49ac1bf8449112e3cb4205840f2a2619b40dc44498e1a00fc93580590bcd00fe1bf8035007e000c0a844198e1a1064336866700ba2a0420544478dde19144b04419a8d617ec2da93e8881f191c178840b8e1a054433a83eb8cd6125a1efc5990da1042608481b8805f40b401791c2856f137463d4193840a415a05ec1930172354405e82b6832702e46a8812d0262048c15a80830e0e464c33d86f50d1a0dfc0a881671eba064c23b42b781720f7c1c083eb23260f14a3c870b0e0e0adc9f98e7321420c9caae846117dd0ade15b8083253253547f143eb8c6204c484c848901064f0ca6a91b487bf0544959817284533eac114439588160e521dccd291a1909be137912e875b397ca4540e981d21f0202cc0b928d2016408e870d0cda188c71b43a18b36183a02cd1930b3605a4307402f805e0162186c2db10ed097e322825e838f1ce437586e90619070e2f18efb210d06ee271818703fe071a017c031005e06ea06ec0dd038602d4a53439788fa0dfa1aec70f1d990d5e34c90628043008428f920a861f51e4a8a86330a5a39ca074c0e9061e39a212fcf7d21e20814387948f20163e8a0fcc9eb05ca2df20f4c055038b0004a06413fa7da38fc207843b0b6e04fa0b1c6f11d1a418a09fd3ed25e2115a092c1f727f902d6001801783f231d405a8163038a07e40928171027e11ec00b4163801605040df874a816b000c05a800b060502d60e281f900aa374c00180b5024a05c47eb813f299904960b1825e816b07e40f4802f016a04920e2c12d297e05047bb81f906862a1c0e24025804a0d5c4de835d16020b9453c435d8e9e00921a5c1db0601052617b870a804b0d2c5808025012a3d4c1fc820b0876052417b835c804b2c5c5878095129e0d2c5808b07085a0d5c4de820b1f122c741cb8b210b1a009458c8d4d0eae20bc0728a78872f082c3888148804b0d2c5809141099202544a7842d06ae26f402681490df616340128a2319821d0c4199047072d00962c6834b160245042648095129e10b40a4886716361a0c1cb87cf00490e5e37d883310ba173c356854106fb182ca4f40258292191404a894f085a0d5c4de804d06962c040f987590e860c040ec81db095a055c21e810b067e00921a5c095129e0d5c4de81f302920df41a587b10f561d0c41d870f160e01341d089c9019a2c5c5878087144607fc82093c51f120e5c59043a1812a253c2168b0e872f2c6c72d8b1c86fb0e5c3d887430f5a1d541a48095129e0d5c4de81f307422c741be8b07009a10c406884a103b601fc0ab810b033e288c0ff915887430e5c3d88743069202544a78357137a07cc0a4837d07422c841928a2303fe2c3c583842d009a27247c48b16874318b43e34397863a0d2404a894f06ae26f40f981490baa0d4c58e86fd16420df4347859f22710d5e0a482f90292487c1ab839707410eae773864129090e5e5808a7902920b641cb8af91f7651621d0c3570a822c041d08b210dfa02544a781f7160e29e402785cc87531de411c435794f205247bf83a90dd60d5a1d4ca79160e))) (q (q (ReplayFast.packedGroup 6 0x7dc87b8c6f18e229f41ec81fc8593464c4a382bd032a038c2cf8713086a0b2487b8a7d21821cf43af84f7099213a48638a9d066a0c3c3e342bd8b3e464c4a384230bd22b5a132c091210229f43d687970f62120c02a89b5066a08ec7ca8c9711fa05e413e8a8d057a04e413244839ec2015416b883f08fb4dcc23dc8fd0c9e192c74141b78c9e06da146c1e9128d02de18e954f00ef01dc85e828d016e53346f840af95ea2abc50d8af1157e11ec02a89b5015e11f42158acc88fb43143d7882f0b9e1634566447b95e22abc4a390a7159902be0578a1a88f32a740ea8aec815f2abc57a8479128e2bc455f832504124144215858d20fa29f40578437091d02be23c8947157e2bc4828842b064a163483e8a7d015e137437e81f502a62b5c83c8aed00024b1403f907703aa2a7223ccaf1214e414223bc549145a181c2379041095e11ce38180bf00be10c40269155151a11c416b834308e6110c22e821314fa16ac3f34473a082553c6274471886201341b781db01d511be4d989b50a92269a234d4172461086e4d98945009a2af20e2d0c5064a43f447a405b93c6016c0e289f3122e10c46e4843b145a27644d480070a9a2fd40ce89bb108244c20e2c1c511660f8a0e2ca2d13b2086c4fb805b13e627b42d481c501da0c9423489a888db0dfca1d44698a9a109481c81e901d911760c282871ff1086e10d860b00b627cc4d4845713ea4d944ec904101da0a3c330421b843649fc264834526ca115c70d805b13e6276438190410afe037c07689f113a2023400d8fd90f52042c3cd8f350371086e10d936529c6115e0018345216218b4382859d04363f4202dd193000e339a018c71323260dfc02d805f0062238c2418b3088970e1473e4449a0a23762222c40509724d0427a84f31d4246021b0c58d06c10c5623c95488493000c6c54245970e10c44b24013810e004a110c1eb02a10866387914e836b1424110931e82cf1c3c459805f05f206d415a88b300be0be40b386691fa1059e459805f05f2059c0dac8b3039a017a0b3c8b300be0e0438690890172059c1c38fd1025a0ac410182a1036a09841228d9f043202320dac2490629059e02d88b300be059c7b980b92112155438686671466143c2bc857724a639d40da82f4881f2e8492743b78c86155469143ab8b6e16cc2da94b326f50ae615c87d6849716ec1258bcd084e25f2044c6fd296e02221d0d04d15650dde37c92f50d61099613281dc868324940288976858b051408384a285270e0493440b38166471a144c5cf1e4a3302115c8b327f1051e01d82c50a6641b4115814705260a220f5c02720d901e66cc8d9507aa3692039c80d00f20f1c674807303d5071e26f81c6800f1fb40038e5713510b76216842b131508a6114809285931c4c6af42b9a70a051c8b142a58272014a0dfd46312ae06fa145d4f10b7a27e42118920851351bc836950f1bf623e4332932884ef01046c540278b6e009c11f83811d6909be4e5822a847f000c137855504ee191ca4294a9203208fc4d0427784de15542db908f29520e1c122919684df1c347fd85b70b36464c38684c10c1d089e4db916d1365087e89a8f0120164eb476c8f57257507f605180d1203643620dfc94712d60b644ac41838e5648ea0aec2151f2e1b941604127854a03b2084c3811b51010616b804102124a3c08482d70741042600082d71d56042400082d7088a3b8c02082b882130b5c16e90410686087c2db82931bf6387c13b8147024e0a24084911080830d0416b80411cdd04beab289b705d22ac2020c1fd00020b5c1a081510a6641040ae8041025e087c0c1824304dd060e386948b0c8e14cc13b8183059206fc83d412f8c8e04bc023404182ba0b5c000834102a22a04145804083fb000416b834102a241040f0815d29ca04bc54085fd075504be323870d0a66522c164869120f604bc0dfc00d29d50576386815d05ae00041a081510a66089c9ec93a3048a0d0c2a8851482bb07f416b844500020d040a882dd026627f4299812719aa37ec1bb815d0ca20b2c0df82b51c5d07f600082d706820544299870d03fa04cc0938cd5076e089c9ec946f0b2e4e8c4e38db12952091428a85ff01e50ede00082d7068205443238377824e37ec1508046868323641bf42dd85ae0cec41f429782764b8a13cc6b90d861bd2076c297232624bc0768997141e012c67340ed852e103c507827914ba18e48c9892f149603b422b4297881e1954507950714c20a5c13c8a5d0c72491442687b3068228fc1bb892f10fa0b721bbc40f0caa283ca838055132e111c5254341852e241c2ea845d125d0a5e207844b052e0eda16ed355132d0a5e224840e84f309e43899193125e292c2078341147e0b744cb8bfd084e29642da841d0a2109e61a08a3f081e0b742078a4b14c215241a08a3f132e0ba413c8a2f0ca2053c32a8a0f0abe01443cc8213052e555c000837718a50d06525840f0caa0d04497919300aa29844cb8549141e111e2af805103390d0605f8a4b26aa265c026935519cd09e613c8997081e4d542234279881e18ec52582e3068229842a488650c324914109892f109220bc2348a21015e09e489885a3149a3e12234ca4b081e0b8c1a08a610c761524922884d0f66175451f8717109220bc30c892f041216ac95f8f848683103c23487010df2) (ReplayFast.packedGroup 6 0x6e51680b709ba252404384a708ba13245588059291e081410e8131015e3a1c57992b100361eb44228c0715810166558894903de129c22e887b099226dc0788059033205ec54f832d20aa47bc74e80eb0bdd01664db8ab11292029456c80eb00b20fcc05740598142029417482910c7223bc3d687b100b24aa402680c50ff2074c277918a81d726dc3b883a302762ac44a494a5086a2b040758af2833304ec0f781dd0e561da43d8875d0ff20a440d380af021618bc1f98487151e10f444c40f183de0c74457819924f252bc74e8a7f04fa2a3c3b882be816f09cc05b40cfa32600143248aac816f13248a084c901e2136426980b7019e24fc55b8aa715ba021c21681e3015e378c7dc89ac83c72a9c56e8ab7291e26b402684a105ae3a4c4e340cf899203c426c84d3083218c422640b78832033c553893915420f9428081c7134a2aa42208aa5086a02da067c419019e24fc55b8087085a1c247dc902909ee26b40ef81e3086a013481a8ad1076617bc0528d450e761f8486c90190049033e0f884190e1214040e383d9134e242c4d7842d010e40a427b81df086a40d44d583b3014a0e141ff87eb0e8a033a1ecc4190d1a1c2481484f703be4d1c23a862b07b233ca23ac0af05d2362c0b48e2288332b6c55d8943085a021ca2b89431576106421a8aeb08ea4d7c55544758a0226c40268de3094202bc16b82db169a2a2220cc943157614044d8804d15a610ec05284411a8a2b8c3a0935f0f5e2aac20c8291015e18ac1ae9211089f176c9f14419863a0c7c54c859f21c503c60788a130996285c20c862d0899106650680f11426132c50b84c908323ee44c6444d868a22da20cce77124e10642598a18883302bc6f186191416113450340f181e222d49af80af141a249c280898d14160ba420c8a190b3e0d1423240f1899250ac0f088b5294a18ac0788a15293e19142278e15199233ca078c48d08ea0e0407844758c5611d43c28169230911d623a86bd250a513a23ac6f30c863a6a239ca15038e285a22ecaef038e2ba20c9cf711ef2064a1fbd0c52586416a1f9c6470c5e0bc48c143df85ae0104167c12d059d0f6632183de83a71ff43a1849103b6074c06743d38c022f221dec4dd258e0c9487f43b5907e0e8e17e8d8a872b464c0028aad14324d2c57942c194a23172106c20d05810cd61bf80f2864f0cb422e41b7836e4d4a01bc0b5006d0b762cf876c84671bfc6634029846600a214cc8b30531007e321801e84cb108c13242cd885a171a164d0111a1d040617287988197040406542bd8a6a0e52147c1ed051d06ce00881b2852307d4148429f8e0617b2107c20f07450a36737855e84cb134c1da40c383de030a0d6c2dd1ddd038e14382cc819712648d89446816f1a342da9127016e0ef431285b1064e4a0a05bc7070b3e1b42058cabd074224ec5068ab308a20da453a40af945a02c455780b715e21c0c0579041143607c407183510f621d9456682c901962b7c26484e11d3e2bb44a3808f00aa044c4da40cb81c602bc8208a1b01962afc1648adf09b20dcc1bf8e3081c702bc8208a1b0e12032c05b855f157e2abc18f8a9d0d1e2b3407190e30daa1674313863106fe145456f8f5b09b20a7a071c0af2082286c557831f153a2b343478abf016202dc57884c909d2138456f8aed06e605f40d6894701c609944da828d015a042c15e873f0e7a1d043f987db0f5e0fdc483858305ae037c7ff860b15ce10fc23a42bda182033453e80431eee50b2146c0b1015e410450d8aaf063e2a7456684c909d22b7c2708aed02fa06b40718265136a251c55f8373016e2bc43ae87630ebe1f843a087d30f5619fc86080cd07e6241c56b8a7d00860ecc16b8241250217aa132c2bd1f0e440a0d6cadf015e410450d8aaf063e2a740f880b715e21c0c02a81ad090626d453e801b022616ac3d4826500a63d240ed826a815f2afc05b8af1155e2bd405780b5136a11cc14640cb816e02c45578af1063a032c56f834515ea02bc05a89b503ea2b342c684d7061f2cb4a0e40cb863a032c56682c9955e02dc57890411436412c3d887430a0226d405888b5057b251c8a28cc081970c7455f80b1155e02dc578870315ea02bc05a89b503ea0d443d7882f01962b342c6941d0b9e16a423b8ad7086e251a065c0b722ae02ba058c0b715e2107455f8431084a251c0588ad6816f464c4a38acd057a372455780cb1436410457a80b714fa464c4a382c92a9e0c7405180b5136a10d48a28ad706de16bc16b883f0fa21f9a164d193128e028c8208af50dfa02d44da81f706a21ec43a19511083a0c0455f40b78196286c82080b5136a2b348c980b700022afc8a288d915be0dfc1b983431889032e55780cb15ea2b3416484dd2326065407186fd18124fc423c42c981962bd45669193032a038c55783250dfa251c53e9085057b10b455f40cb959a06545579193128e038c15e82c915ae029406584e909c22b7c57687d906e62afa065caaf05922b5c8c98947057a0654071859f0e26032c7fd8a7d21821cec3f090db09662bb2065c713166251e455f9193128e2abc1648ad7014a07dc15e819501c6167c4da805f228a11040658ae70e7a1d7c18785db07020cd4a398c0d11ae2a741b990c715be134c0e38aec866b2abc0fb8a7d03fa30c41e98c2a861f167c5579193128e)) (q (ReplayFast.packedGroup 6 0x1ea43fc8f4904d6099c3728213052e4a7c572403ba66a1bbc143832705ae0c4422182d10076011c2ab415b80c226cc545812901222ab437e8005128a455455e412981be4d3450c40e3812200144a28061136607cc0048add26c2042ca6440df812201844d9800915ba037c1928323155a2a6c1ac8a8b26c64d6405740df945a033c03089b300122b740898d2101222ab406f8a9b038a05f45758e9d05364ab46bf40df812201844d9800915ba2ab49a580af0dfa06549b6949b09b6044c7ec866f2559033e04880611366002456e833906860cb45568a1900c62a6a048caf3068a2bcc048862d00c2002456e8005116e2bac067835d15ca10fc0f6821b00be115463940cf95e6024431690411432002456e88b715d6133c030800105ae1c144d98113000a033c34791390daa05a416486931579033e5168aad00c226cc0048add15e6410450c8113000a25140f98a9b17fe22fc7ea4091945a018457989b3000a002456e8aad2082286418880af0e02044c10d94f480c3018405a8a1880c3037c54d806115ca033c057863900122b740ca8a2d17fe038c16b940b02860244575887f0216238a048c129019e28b40578aad0e02065406f8bff153600144a281ef00122b740cc8af309b602443b34129819e02bc0048add0c262bcc0cc80cf015e002456e8a2d01c6502c0ca80df17fe081454d806115ca18e4575887f02163a1a071c0cf015e28b45568701032a037c5ff8a9b00c22b9431c800915ba00144a281ef069e4c943d88af30f9e06644618aea81bf037c579806115ca033c057863900122b741028a2d155a4c9419282d72816407c0a1935301c62bac377853b03220c6a06fcf99155a018457280cf015e18e40048005128a07bc0db940b23f2182c06f82dd1b15033e0308a2d155a1c3c7d1812915e60c9420e8005128a033c0ec821c82532b940048add157a0814002902915960dfc575813f1b81033e00289451596021c55686fd064a420a04ec64505f20b12048c087159501861028005128a2b2c043819500de32a2004c291000a0184004821b0121002627584e90011024603080011861018605a850100132864516806115d6137c57980091596001467a894480c300144a28aad15e60c940be821c801328b4556832504b23682002c005155a0ce400282311559001604e8a1901222b741a4800500aa00240578311157a018406788b5038e2bcc5758c951e0102760488add013a07ec04c812900aa00046729388813b02442758adc812302745458009015e02448208af30c260824002815b15364cd41978185050e1ba4378869906262bac2ba8ae51c1a4b220adc009015e02448208af30c26001402a8349062207d43428321052242ba04ec009015e02448208af30c260014380805506920c440fa863b25e6480c08583211c762a6a048c005001202bc380805506920c4450c839502261c24565801b1fb22a6c048868f0dea11ec1d1406382f60712004c70f00c62b741a4805500123e84104902b25a62af45658ad506e60dfc6c592ad043e4f9c9838ae480c7018c1038aac80c718bc55e805506921c3c00483f306ba4b4c1c392ad070250e4115406182a60bf42af81ba8013015400082d7000a07d41f1800915962b545728061057e2b72030cabd000a04ec565801b15aa018c0f48a190226056c3a8875308061d7c04e81d9035201fc962400980aa00041f18ad515961c3c55e82d7000a3e840308f6f088a0afc56e837f00120e3ca0680f72676286215fc70f22fe4dac15f8a191cf62bca15fc70f22fe4dac2c08a1915e60cdc575429180362b2a139c1f51d6e47d210ecaad15961bf400d94b484032b141738bd283db19042858673199a0d14942849a83c72dec1928a5482d73b8c0b541d38a624a820ddd24f0769069e5e282e916f1068e342834c83330814814411f89ba3a7a078c2e90272239c32f82ff1d62080492e40eb89a2375a062c1ef010e0d8205bc2e70a9623141a986e50cb9006e00d9041003602dc06280f109ae02d44db894906fe2b0402f837301d503c695e801b018a02d405b84c9135a2a9c49f917d015e2adc2168bfc81d7013461540c58992450406284d1016e006c264819901d6068c55540eb826603c40758aea81e304cc07880eb128503c68bf80af0df203c409981ff0826047c8bf80af1bc62aec0d1c13301d5047e05a890b1362089c04589a3136607dc0dd83530d0a10bc03f87a9282a047c8cf879b0b4642a44cf40f1a2fe04cc05780f101d62aaa0ccc8bd003503c605a82e9136203ae1a194c8818b02dc00d8949227e2ac406288d915e503168bf80af016a26dc6f18ac0816f07a400d405982160c74a64401b818a006c8c9805519fa016426884dd142e28644c68a0b141a16042158a6d18ce02ba02cc0b7018a006c67e80552326287457989b71562134c38181ed15de11742c080af0c7204bc25792a90346477200dc0c5016e132400d8a1d09a2016450b401b818a02dc26e84d300362bba062c0b710f6284c26e8ae08037132400d8059a282249c5058059131a0314a5280eb05b60fcc50340eb924e07dc253847301d628642ea87ad0eaa353450640eb883a129c2398927086a283492b8cf9142103162538473015e48845064059941607dc2538473291e081410e80af143204c4743871527ca1eb44228c071419) (q (ReplayFast.packedGroup 6 0x363c6f280f906ea0e044384231847a092c21b88b3070207ec11892a1116610dc11e838103f6464c67e80551f3a210415c423199fa10dc459841d00aa464c05f8d911b0a4fe46c0851f07aa08c402d8ba316e20dec5d541fba98607ec1ae424b8e1e33f421b88b300aa464c74680710b220f242bb948b0cd21914070929d1f3a363a121c621107d08f61c091930abe33f421b88b300aa1cc2118cc271b02472c6c8422b80ca1c9c11e421d9272330c5504217884643ea100c6770401083e2db852e840f3484647808c8403024c9ef80ae825304a44f541cf879a01c465d4127839e049a0fdc5310aba156c2ed83eb02a103f671780f301fa170a0f6d193238208820f4d48b274507363238f9a8307276c4e9831f133102f605e8edc82bb0cc49e140bd81b20e040018c05051a0d1405e40d98bbe176c383800d075a08fc9f181671f363aaa04acf8d0129005600a81e917ba04f41038be1000a0b8406c8be3030607ec5348b93218a1eb43cb81cd130a1ea47a4815d004a45cc10b912d0f5620ec3cd87b10eca080419286f9120207b40ea8b670d0a233c85c8c3f0502221c10741ed800a00541038be105c207a45ee80d917c6060c0fd8a69172643143d6879722e6085c3d887cf039a0804192898503de23fc5ef830520b64f4c0ad8089010e3c720c1c01503d22f7409e820717c20014170863b01b22f8c37c81cd130a07ec53481ef11fe4d544fd804b1e4e3bdc0c190690a4a151c5b3875106521e543fa8801225a124413e8367295e1a045ef88130ad2416a0f4c1ed13f6081c5f080d917c61be40fd8a69039a261410293551726080419290c50f621d940f49201035e0764085906b0086463a0f6c00503da28b45c94015800a2d0c00a89fb03da4d745c9418382f60bac02586f903de18e409d90691dee54cc76181830ea2153c2a185470c1a0284052879b23420d8c2b590b8802b4d545a1820717c203645f186f903f629a45c98201002a4fc41828e9d16cd086e021816c802b03645f1820103f629a45c98325000a081c5f082e716860bbc37c81cd130a07bc043801516ce0cb46bf4015a18a1eac41d87a90f361ec43b283250d0a00540d190b907b61acc44392430f263c62100c1fb040229a206cc20704363e645c98be101b22eec0fd8a69000a0b9c0b287b10e8607344c2804f198200da10dc00513f607b45c9833d000a07b47b38b92840f00141038005039a26145dd804f291e3e8c264841d031e2f8c01b81fb14d207344c2808719821cf43a0875f0f5e086a0c7c2f9031e53fa10dc1cd130a07ec53481ef2a2e43145b3836b1725081e4fd81ed26b22e4a100c4dd006d07ee0fd80b513f507ee9a68b9303da00120b4c7550ff22114015c27320d200ac0b441cd84920b5c0e68f831725073602a81cc83db0b9412441e9810e00da0e6c9fb03770b9400241998dba1b8c2e941698dfa4c2c8c58d430c7214648f385250c1a206438f871b1022141c40785ad0dcd056e1fb93d3095242ca094c9d7002a273a08cc2cd0495040620e80ce816f13c4a4740958852272201bcac5174a00dc027805112f6015402d4037974a02dc56280370002016c9ac8b81020225ec8c983e3012a2f445e585ab0a9a10944634101a6b22e041728c2702022f4408c8bcb084e02946e4836f17aa113c2364119886a16d408c85e882030b945fa810110f200941099131179500de5d280b7158a01547d1921f006e25ec5c081ef02522f4421d854d17ea1c0c01291310426425c17993d4825302dc90f8b8100aa25ec562823f111600945e5906705e62cfa05bcac517a602dc8c9897b025237245d2804f086a2f2c052815b2abe2e0410088b082b702dc5628ba5232625ec0278d0a825302dc8c9897b02522f2c2138ba482530de405bc129083a02dc8618129000228b45e8815b17960f8c4f7415b884a2e92094d50517a22f4c094805b145a319c5c04129816e04a49758b80825301544bd80b501da07bc5e98bd10dfe54145628201118a48ac2d58bcb004a44c45d28213009e425a05bc7132a0a2b1438b80b700b6111c5d240b7816e1c245ea40b797a22e04100805512f654145e9870103ee0d4c3d7882f158a02dc2188ba4816f1c046e480b719de13cc35281098abe377a071ce9501c60144027891a81c724fc02689ac819f236c06740df8066024a067d53500064874067800302121ffa067c00300023aac7718ecf092e41743b782430e4a5484229849c812346e47b891ea80c33b8c767893120b900ee4c9899b131900be459805f001200b601688b3005e0732016c001016a0a62004c1670abd0016067809100c226cc0048add01be2864094802d1516001405786130c76038c1718aeb05221a0c1bb400580c226cc0168a8b027204a406f8a191fca2ab4956809100c226cc00286fd04364272016c129019e0244002894500c252c455686fd00762a6c3428291005a0b5c18886472306182c358885f0f664faa016c0910d0a033ca588aad0dfa00144a28061136607cc0048add1ebe1eac41d86b111e6182c05782f1005900ee06794b1155a04a406f8a19012200144a28061136607cc0048add1d3a2bac26680890076184c6bf82f1015d04a606f8a19019e024403089b300122b74002894502522ab437e83211536056c1938e9d050e29ec575886d014608ec01d8c690f5a) (ReplayFast.packedGroup 6 0x5943d887430eca05f420e802912e6466c043831f235243045aa81df248e2c22101ca2d16f203ac529802b178613540b48baa81d741045e384eb00562f0c0758baa80b300ac5e1917f14a6016426484e917562f1c0b48a2d16f105a60f88c0907ee0c941ee90b280b345fca47914113ce2de402c811f178d0166387802b000618ac8c28ecd07021904599402b89be00ac5e3868d0e120164a1594570006077c7b7801f0505016691f8203035e0922015c203038e2f04015821922fe01649a68b7880b3279c5e286f902760d24174816900b2014a10cc20313ce48fc08f8b7884072eac26f948f247e02d410c8b7882d32f1437c89e703e623a44758b79035e4fac47787ad0f66012c0b440ab81562eaa015c973005233f45bc802b0bf22f1a015c97300aa279c0ab802924e600aa0d3c31d04063e9a08fca53005607d437e869d06923e9c1a887b102ae25cc078c11f175500ae0fa86fd0d3a0d247d383510f621d94529823101e200ac00a40f189b64bda015ca53046230241a4869d049a10740fa86fd1f4e0d443d4879b0f5a21143cb87f90eaa1ecc47488eb08be071c26f8bc1294a2f140d388ef005645c4025843d01e2461c3f8830916a908c603f841d14a62eac04389c512e508660558a52842f22cc014825901cd06fe459802924d106de3e282191f3904a60948994820f2cec16f89c2803301941f6851f0032238202bc01704ed00c6018919311b6017a018c0311b1610d4807919300c2015c7ae810702ce51e41e494872326009c7dd90a300bd041e8c9805f016a041c02b8d8b201e1c4c030918d0bce487453390712326032411e81be820f464c02f8205086a39fc8808539020d04d60308260807700ec981846682332a0428840aba70201544b980870692065408c8135063e3e9c5aa81b7271a02ac092413582324e0402a8973010e420c055c0a501562eca08cc05512e60464055c00500aa25cc1029381178a0d2417380ab0176085c0ec8179026a415cab3421780aa25cc04381f1077a2f1c280801509b24fc44548b54834b021c10b4135a2a62eac20e82aa81572f145bc81f105ce47d43d687970abe4e0404982131dc604d405590f1178245cc1778b38826b2c245bc81f105ce47d43d48f4900aa25cc0518093042609b42d1901517663b8c0ca81a5026a015404989731612028c1028b79049a3eb464e87090bea010c07a816c834b25cc0ca85dd1756021c04d8c9c826b021c5d540c3816a28340fb87010caa0d241778d8b0192030c0d2800514ea16ac1188243158251c486284db011222b43d48abb0cae468474e813484870d2432a82ef1b16069453a80c9000a02d450681f708be1c04537834508fa02e455c88df152623b455d82c30a2508c61a48655034a29d406480050186196430988ad158211f4476421b85de0b12104c6851fc106be064938a834b4e3416b87c5032600cc3e2938d05ae41c43798e9882ef0cbc221413595260b9c5ab40c981924e343e2814300c2464c16b8205016a10d497481931eba0f1402b803111c604c409a8dd309720e3a064c8db0f89030e3e280b500aa06949c682d702ee08241738ac1141a51c486287b10eca1d0c55984dd010e030c0d780c90216086a104cbad179202d452a841d214e108c5e2835b1769069620e85370f8905de49d82e712e904062708331062d02e62c1836902ed018605c810100c104760f781f71479018603084351b91018608e8061070206941d2838100c221ba0d2c25b023a06941ef800322d60e042cf80610b8a37242ef82090cfa2e8c5d78b711b0603b405286fd210630a46cb8d951b46021411a87b88413096c1ef838104ba094c6cf800322d6167c23185c9244610e20d2c38104ba094c12d811d0b36167c6e4800302a245ac03085df0bb217841cf8d811b1e35fc6a98c9d0a3601940d284f504123804957947326823fd48ec937484132ebc5b8832511c1069664e8d8d074e0694470411d80c2000c1c08dc90bbe08c470582310bb21784019811d0006464c2cd82090bbe024c12e825b201e20fc05a83810b3e01848c98399104a08f69e782750e2908c62ec85e10066047400191930b360824807938d0491047603083b71bfa0472104cc411e2e53b2030c05d0b36000c0308eaa83f7004472741dd92c624ec1728914832f05ec0ee415780523722082cd81184e364444a8d5281f3016c08980ec81534f6c2e740678b1a016a007c00f0b2900a68c980670abe22cc21b800300520e040fd92a080cf0e041248029000633f421b88b300aa019c121406b8a92153405740678052000c21b88b30e1e54bc1188ebe8053000c07c802919fa10dc459841d00aa464c082805b160a2e8c5b88bab015207d4559823d06ea0a7c2a585410a8a41443d687b10f5254bc1c087550fd23d245d39061202a43549ad813b0426019c03591c91a922fa40ab819711c1041667e800304e60924104805523261f147ce942b020a3242133c2670f8909ce1c080291015092e82091590d3508f602a919300b62acc5828b71175616ac46340f9805208244599432817f16341874029800609741c08055116610dc67e823d01f215041258c270e1e195405f8d81005234e47bf92a719220fec12890732741092e125929d04cf32447ce424baa5e1c3c118cf7f287103e611e8cfd086e22cc02a824b0462))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc455181611712086c1bc8b7e8437153c02d8e1b009e0294213830107521cfa0b0c09d0ca2081410d411b813a046c1f9803682370274179805b023603b4147814f0ca2044c9778cc505e22d2413e834726562e2a08dc09d03fe046c387917f22fa087caa6411b86120ca4184841d016a386c1538aa300b62e24197803720824c545c586f903fe027432880f10e2649dc5b8854f084e23c40b08b7f1096042c2da945302361bd4a3c951500fe092a184c0b51c362a8c02d8b89065e00dc8208b8b01e22dc42a78309109a23c218dc31b01e10cbe5c480b500b603c446c9157170e107470d831b86362dc2194c24516e10b860be80f110021cac82d80a5076628245bf409d813a5094124409d96560814170809d17110b8655182e104910c9e17c924e863f1f2c1d8431b8a921bfc1848835109a519c7c243098e8a1d6c18081db228501ee052807a860b002ca4d82051ac5038e69e80e3189d0bfe3168705060a131417f4305800653fa17fc66900063f4217ec45f06690bbe234846e813302646bf416989a605a20d2c1ef03490826191820882070184081405583ee015213dc06104f50baeaaf856e85c701846a842df80c23fea16ec0610b410b4603085e4859b01848f240738ae601ca08dc1f302350a9e15380f080f7108403d412d825a10ca164c5c126f90b164f582c39582012c0df42bf875e3afc20280f8857303e415c8e5c80b303a401b40298052016215dc02913390876014821c848b00a412242b98052107a058c02901610aae0149256853f00a41a0429d805245d209fc029027d0a2e014828a814f00a405340e38052038a14dc0290d5d03d601480f4853300a46e9429780524532148c029276906b601481ac851b00a41f24283805237ba140c0291049001e014800684eb00a4709427380523d72136c029294d0996014946c84a700a48e0424d805247c204dc0290135090e014891a847f00a4490423d805221d2118c029128108a60148932844700a449e4221805224d210cc029124d085e0148938842300a449b420f80522442101c02912a907f6014894c83bf00a448c41dd805224920e6c02912e107260148962837f00a44bb41bb805224ea0d9c029122906be014896e834f00a44a541a3805224fa0bbc02912cd059e014896882bf00a44bf415d8052242a0abc02912e90526014890c827700a44a9413380522472095c029121d04a60148922824300a44a4411f805224aa08ec02912110416014895081f700a448940f9805210ea078c02912c903ae014896c81cf00a44a140d3923e00a600180288133390c11a8c4e80530e04459802901ce097404c8251037e048410b8f69116600a46bf84fd16d20412064c0f9006d02ae03092e7047e0184729838102a24f2c1108f9b0c8e36b2031c0610a5d002600080030012084202ec05d17420acc33b825902cd01760018033053a2704159800911660e049ff806300ba157ca3c8f5d078a09646f3824f04b6171481f8c8b015618148299486815736046a993210ee63642031cd8b27fe0aea004d089006222cc07a8033056a00241004047839a011a01fc70d00c248747bf8ffb007d017e03093230451015e9ae81571b92015c031805f086a0184550896313ae2dc45b9805500960294068873f0e761de47a480ab01920e0461a8c2b07da0f545f681fd185a2bf47a58dbf0786422a064c2d7154201841099015046e2bf42a0820e8157055c02b89631b9210d45b980a500aa2a8403189d70096034439e875f0e7620043f08b71015641045be80c916ee134486d909f15fa0c9c5a340c9868607fc0c384e301920724099913a81930d0c0e581c92ad21b6c1f740ab92c62dc451e80ab16fa0cdc4678b771d3a2d1a055ca3d0e2601840558b750c6222ac0ae8b771762427c5a340ab810e044c26c92f704ca0c7446f8b7680c70bbc06940578006015c1a486550155015e1a4815700ae034c0ee8d8a80af015c0ab80d300be018c05780d913d1018e06483491b92055c03140d985ca3fda031c70d00be018c33c94850aaa176c0138897056a4d14444827d0251034e0a18205006205d2064c3490c8e02ae0648d8a80c703644464059975e2eb44b78ba721222e9202ac1f3023a02d44eb402b80aa279c001900f16f2018c0788bc70006403c5bc805513ce02ac01580151756135c08f81ff01a6182c31180eb03462d540c28ce30a2a37e40028059167205dc0d991e3044653349d98ff280b301544f38059015503ae02a89e70006403c07540d380aa279c001900f16f203c45e386fd01561c3c015801506ba2f0409d80fb01a64ada07dc053021606e41bf845918f103c602a89e70156000c01580152082294c08980f116f218b41ae8bc102760d1445b8bc3025605f436f81bb00a503c60a480aa80ab02ac90f80ab1f46107405a8a5300aa25cc5bc80fb178e069c86280f10f6103ee0c780aa81d706ec5bc40ab81562f145168b790e0203ac5298003005600544f381af02264d440298d1b178204e459c80fb1e1902ae0758a53145a02ac5bc40eb816a000c124833b035d018e1a18a53005600541a2832d178e018c5aa4059827241045e380b513ce07d437e83530f5a1d54aa6802912e6012c0af402b84062f1c2748203178e1c245d584f700b228b45bc802b178603ac52984d3178a080c5e38501035e) (ReplayFast.packedGroup 6 0x3401880031082362c151800f0ab6074c7ce40418062002407a82af02e500c607a804104b20144128825d0062015c1bf826d00b1015e7b3837f04da00dc02b84f0806300c4102825900a2097407a8d3f1a620934148868902860a540dc4051816a00c61bf80f527fe0034018837f012e410412e8ddb04b203d400a8037014e16342178dc900a20e24a649041078e101406e92a1177d0146006825d1bb600c48208015006e163412c80f529920dfc07480011e762efc33482be80630974018805080af391403c405186fe09b41c4803680830dfc9ff403186fe03d49ff4029805e00360018041086a00c40068eab28fa403c1c080271b164a841ba4027805205ca006c02707020034030838e8083009c02f900f0ede0024006806111b60e041e883a506ea362a013c05100060104004802700c605ac7cd8ee3083a0e04950805680c7000c02fc0091d550146a298040808f085c02880fa8083000c2f78041070200c40a883ab00c60ac429993a3101a1c4c0b681e91cdd01062f7800d026900fe05080d0801b00340018030801b000c020800d1d561c34123803f1f36011c32386750bfa0462020c05f263a0e0404e8d8b008207b204ec0cf083a0e04a1d8057020e362a02fc37f015602940a8809d04a603dc389837903d62224a3e82df1d7e017c4d340ab813a09da052c151180a033a04ec0f502e500b60168000812300a47ff405d958228348538aa0807b1c0c1af4035800600a6959813100124a0410281751ee2064c014948f1c063ee4a4191411b1618149c680351d7e47ac065930501e500d69ee85f701f900a61028009016a04c4182819302ea4acc014871302a2051c16f82248053002409882051ac60ad401a80b5060a064c09192b3250200f47a990c30a6e063437684f1271a00a40e7827b059a08b404e403d801204c41028d63056a00d426481931ee205d49599281021602d427980f900ba02447cc9029244a00f475f938d1c4200dc5de8b75149e07345dc816503e2021c0be80d4807b0af49cf8405007a1afc35d868f01ea029401b8605197102961c7808d0149024607c805d001204c41028d63056a00d405a830525664a042788091057a417404ec2050012358c95980b5012607eca1d80b081230efc0c980b51d7e177475d82c9012602c202ec009026208146b182b50abe00d69408205016a1c3c7d1805d245202ac07c85dd031e13c2014c035040a40a48088fa324c200dc00f8029035e2eb49c682e7018500d604886e9040a40a401a839b013a02f4285870f040a00dc982837f1f7e000c362409d806a0e6c285809d01221c3c374820520520e0405e8037260a3e9407e841109e6105c1df93ae817b137ca4180e1031500d604886e90dee02d4076828f040a007c00580351d42358c752817903220b5c085808d06a61ec43b281ab0992520c07084bf072e475409880370552390204ec0910e1e1c4c1029029003e03e49389101053205d426f837f05ae1a4c0144091840a2cc40489439097646fa048c20501220be402e40919da6027404840a586fe34f204ed45b0891024605a90c3080a2cc41028401045e4254046840d006e40a41bf80910a164c1407782b11a79017604885310a7219e200fc0f1013a2e0c551814f00b602d410280ed051e2dc402780bd1692042402e870f08ae0bcc7d18b8b16561074342813d0c7e029426f803708c22dfc7698b8708b61534a1f8ee115fe168c05d8d27003e0e0c18f8492803f0be405d83811d7617742dc84b70be21bd400f81410c823b7c9d780ee814b053c02d805d1f4610741798b7101e2115c38780bd016a03b41478205154602745c280db014a2dfc7698b8708b650fc57f8ebb242632644e5826f1ed634aa02ec09d1706053c02d820500ba1c2428090290a6e00dc5c2813f24950176084814f00b6040426f8b8500ba236c21a841d014a2dfa02ecb7117122a8c2a7814f00b602d405e808d01e2013c2af8e4300ba31f2084c14f00b62a8c5b8948f1712153c7018160820300dc04e8b8316e22e2431c8aa30a9e02f45a4814f00b602d40768b8b262a1be496b8208817b2dc40a7805b016a2a8c08080bd058e070ca478b890a9e523c701810883872dc40a7805b0386107446d82448387040405e814f00b602d410284f102623a1c5958b8501e22a8c5b8804f01da0a3c0528b7f1da62e1c10d950105ae4f3c57f81c31bc250b205ec101170a053c02d8205013a2e0c3848501006e10fc05e813f1b9d02f61988709043e02f417182d0843f2dc41228dc88203053c02d809d043e1404080421f843e2e1c5b8814f00b602d4076828f154603c422d943f03aa2bfa10fc1910d3203c45518b71009e053c02d80b501da0a3c102809d17061c4c9cf8f8916fe0e142308c65027a00c45158b2a814b2dc404e8b8301e20294551804f029e016c05a80ed051e272439d873f0f9a05f4395813d1656408c179854f1711086e5b88aa30a9a1714078804f029e016c05a80ed051e02745c1821b08ae0bcc7d18b8b08b62cac07c943f027a2bfc898824104260b843bb823684372dc4551854d0b8a05862af8dd8829f03c4551804b02a6342a08dc4e3062d02765b8816100b602745c3824502362e2470d831a813b027410d9135029e0bc49f3414f829e54ac38985b5086a514ca4585ff1bd615ec756421b81e2)) (q (ReplayFast.packedGroup 6 0x8c01786cb0771015e385802300a613d4820808d00ae3a1c9e7405788fa324a029c003068a014c36c82b50e122cc41a28f6900a6438c46f803d20820074060921306fe218c064820680a70d1417f803d0e1241040018a2d0b3a01fc0298dd507962cc49b68d8b112600ea029c05300ae1adc377802300be02e440e8393017a00f403f870900460d1402f80b91a0238fc516800305fe0bf45f740bd8172207429e80030e124efc16940578046017c05c8d010e122ea420d4053868a02e440e803d06fe014c17f87092082421c7d587f700ad02e61a2859d0e12142c1428f3e80ff008c1a2805f0d1a22dc03f840726ee340203fc709068a0bfc45b868d210e00f41bf859d00a6410437a91d928d6193432985390d82015e51693f7012600ac50681bb154203cc05c8a7480a7008c0298e4d00bd014e00e83450db21c2436b868b050a000c7b482ff007a41041bf82b50546049c0da8fb9107d00f631883810046017c2748709068a22dc79f87850fc613ec20581e105a9008e29b802308ae000c12a8c6d294213a4081824904f601440db89fd1c3610ac88440238a6e528408486b909d2008c01b904101da115c1a284c929821c2402d82651ea600f4029805708f6000c9b84057803e015c381803700b6044c64982a51681014e00f81130c4e182c17491f50e0247e43d887a91fbe014c31a86e50eca3d240ed81d70dea06a46808a7100fe030411d80bd04d64b6c57b403d81da044c01e4109a94213a40118037208203b422b83450992530469f853700b6044c7b3803d803e02342c5805702be2dac01e4023a94213a4011810906fe33c2084c3450e121b4c34594c1242639c2011d4a1004631b4678410789c607fc27c818709c607fc1a181cb2ad253248a481631c9d040660182351a2503c606e80f10a9e0402008c2f901ba081400880091ac500461c0800b002209cc08b948f04be051408340dd825a27ac0848b7d01ba04bc1798b3d05b22b02097c10916fa03745e482e71581037606e810916fa06fc01589070f621d0c097812d13d602d452b8035175e3b2c660412f805604bc5e481310a962b02098c0dd02122df40df802b05ae241c3d7882f025a27ac05a8a5724560db40cc8bb7161a405c11d824122a22d62097c12d0b2504260158ac1025a27ac80782fb1792152c1758717016a295c0df8baf010e04247f6412d825a054c09781f9158104be3a7812d858604bc096802b05ee11440df81f300560bdc1768ac117922cf42a59294825b0b0c0df812d005504be16181bf0056403c096cb7d0e06048c06ec0dd175d048e0fa83530f5a1d541aa4119a08202d40008123025a0464617412d816a000482089b7169e0482091c0b500024d348208b7d158206fc4f5800301b10466027829e82130964656410786ba0c54a9540719e2200a41934023820e138490990410d9a1b2c0388022820f138436686cb29dd003600682b880570034015400f801a003a082c00d1a2d00560068014800b00340024101801a0f4a07fc00d05dd03f600683a081f3003414e40f7801a089a07ac00d0515035e00680d681e700349c040f1801a12ba077c00d03cd03a600682ac81c3003414b40dd801a06b206dc00d148d03560069050819f003477340cb801a19a2061c00d09c902f600682708167003480040b1801a157a055c00d0ab5029e006823e814b00345c740a1801a059a04ec00d148901e60068b9c80e700345c3406f801a2e62036c00d0209018e0068a2480c300344ee405f801a03e202cc00d1621015e0068bd6808300345cf4031801a2c8a017d0410d9a1b2c1368e25208209b436686cb0062142492c8261005e1ae479887d48063410436193cd28d61b3436585151f7a00c2017c6c3279a51ac13c86b90d9a1b2c7d582851f7a410427084f5005e00c61e08022805f02cc16580728047026c130401d84ba09640188465070200bc020805704ba376c018845f04a2096407a80231a663434353801d07720fa41f080631a21007668385671a1a016400e80091805008e017804100ae09746ed803104a2096402f80611b6e008c22f806d10621eec41087b70efa147c6b0806f1b8e47b427580ec80df13ac136406d87aa0f846e3806380c6372202cc51f00b101866d7802f0062017c26f825904a200c4020825d005e015c02f8ddb0d4e01840de83e11b92018c1ea80f500da025c7b38e2d0912228c148806f093244d43b880031b0901b6275809a80c701c4a91826d1312139c0e0951f1e7603fc882850f19560a52030c5610ace15946ab807109be0f2a02fc0f50915016678a8830808300bc12c80f5037100be020803105460abc128825904ba03d404d825304da01b49048f67001a18bc02c9177263a00bc6cf8171115d01666ed80011112264402d805f1afd0106018862f05460abc128825904ba03d404b833b10da376c0208059001204b4444805b00be35fc6c683cf0d56275202fc00d062216340978a0280b344141818cab0769010627591228063010412c803104a203d402c904100c2017c6cf40618546325a02fc009000605cc444818280b3002402082590062094407a82a300ae016405a886d13fe000c44440599ece0ff48f784f11109015e12c8d9e808303d4020837f22bd0146006831080830104018848104b23d9c00080512876000c1338d8a80a3) (ReplayFast.packedGroup 6 0x18402b8289198200445cb83e907aa1cec3a18001100220cc0cc8f411736137c63d4061807a00d400f837306e205dc030840f2875018601180eb003e00542c680c31bb5017e01e8035003e0dcc02f817722fe047a02fc03d006a007c1b98015004600e403080290186017c8bf80d71bb5017e00f802d06e2008c524858d01ca06c473c883300be1d0c20291c50199018601e8035003e0dcc6198001016a103c5204057805a01062c68288807b019405880df007100d61c08009185500b6215842f0391005601c80a10056013c6858073005600d400a8373014200e402780b5013a0e040438cd3005a317201ac073006a01bc011804109be00f405880e900ce02d404e84dd1d5d00f601a806f09be01cc05080390056013c0118041291e45fc00082b7013900d601580a100e610b403080e900f200f410280b5094e028401c802b009e008c039803500ae027405080410072330439f873b0ef2200482d8e87076602cc5ad82372262036a030c03d016a027405081ef00c2005401c802b009e01d201ec0a1007a00e203ad17f013a05f4011804109aa0284039842d010e330439d873d10021d7c9e981a90c5e10f408583810911019e0508001007200ac0278065816203a463e40618056018400080a1108e00e2030c45f094e008c05a80b700460104266845f094e03a405880b50046483a02bc0a1013a0104052806f066e201c3a081a4807b349403040398072008c5584039842e001455084310072195407480b1007a160c00180571552019405a8a0b00ce2a9c98e827301362a8c1468cf680cf1bfc30984db232a210c424883b105e456c35640658072195407480b100c9015e01c865501d202c402b8065843a067202bc003012100f600280390caa03a4058915d154500e600280231562085c01e8a911546031450580af22fe2a9c551803915420874000837306fe30aa029c09f0e4101160f9834b02b100f6057803d15620cc417f403d807a02bc5358a0b000a085c022816f003d01160ea803d807a282c0c28023156200e4002821d00020ccc55191130b1a0b7463f403d800a085c01e8431154100f6555817d0072269401e8aa7022606540118ab1099a085c0028aa30b1a0a34056876315421f4c96c403d815e085c002803d154a008c8bf8ab114161a0c03d801e807b085c0028aa3085e006c057802322fe2ac4505828d0b1a05bc12083f314120ecc1fa914b20b500e605780231562085c05a8a0b03de081400280f91546021c0b783610176170483f8a90801b1b942d3820c8017008c0ee804504161c5c27f802303ba0114a2e841d0046077402293590252016c053858d0df600e400680d30016047483c8e5b03be216c41781b30a92172c2d5803d0291011602d800d01a6002c08e816901f500e600680d30016047426a8038801b014c20e8f5300460774005811d001a03ec86287a91e92015c10785c91d3a08ec022405780460774005811d01f643143d5883b064a029c1c8805a80a7029c01181dd001a0524005811d00ae03ec192805280af029c9ac8339025252c40ae8233033604aa029c06720f9011609580a7029216ac0ae821504d10036006803980460772006c0530366002c08e805b09ba029c2c680450df6098c2539563047600340e384df026600e480b81df00be112a006c00b023a0c8c26e80a7278221743ef86fb0b1a558c0d9824306e64bec1f880650ada1e2c3c1872907760fe41c0800c80a70754107404580160474053805b01ea163426e803d8b8202ec05386fb0016047480b907f0476558c107400b80b6029c01181dd0b1a4d3402b870f22fe090c02984d70016011410793c50d0a0e74069885d10a600f40bf87cf0f3610f418590752a5608ec1d98e8100f9015e094834300ae090c00e8d3680af029c02d858d0016184c35a885910b62114417865b0365014e0998045041e002c22f80a700b6135c1ce885d0f9e448406984e303660dfc1b983431c610116022833300ed011600580a7029216ac02d84d7008a034c415842b0365011619984e31b41002e07d8321041e0c7405381ff00b6163403b814900160114883818101a63a2c41181de808b016c0c29113014e0114745807503be208c1ab80d2808b062412b8dda8017029c22f831d0642083c03b81490b56016c2c681ff030a1bec5ed81370016025c7408cab0266046c095863f01a60c643418823087e205c87581df0ffa107488a8494801707fc190820f17b6029c2d5805b0b1a061418e91130df6441c06986831046077c022800b1d4205340a583cb026604ac20a863f083a43aa022c1ff22b24ecc1509208807b029c37d80fb1ef60744859403ba14e016a017c045007d008e0018023006a00ba011c02f068a1c2c15a8053007a00bc1bf870909c2004c02b904127524db415d8d3f0106038c0469013071d004e017802300a6138427a803d2082000c36782490d9628b41c082ff006a0aec70d883f13fa09d401d80b90025015ea4c847f0d121b4a017c00300ae008c01e805309ea1c2c017837f09c201fc05c8fbf068a0bfc4fe8d8a81734eb478693ed205e115203fc03d00a600bc1bf84e100fe3efc9d68345037101fe01e870b068a0bfc5f7402f807a0dfc0178057801205ca017c03d0046014c8208057019200bc365838880af014c240862d1a36014c3668d2100ae))) (q (q (ReplayFast.packedGroup 6 0x60058005002a07d4018800d000e06548bf802d0002006c8248005156600dc45288a70862007a000c015005a0c8418e8007001a00143818027001600045498077156603f4008842f286e476c54182130006110a000c015001a0014381800b086200940138031005a0014000800722fe00bc2c68ddb06fe030ca1d402f8016005416d8031004e2a141b291e3195623ea016c119000d00960268122800f0034005801503ea009c002802f20921ec40038a1d006a2b3a003c005002a002c0fa802f001a006c00384311565001e00a800b03ea0034017801b007a0094076800d005e001400a800b03ea41243d88f43010a229c45287a90f361d0c01682630e06009c0008ab3000e00ec627803f03b20d7c196810d045642ea012c015001607d4006802f003603b400290490f621d0c3d68755004e21ec26a80371592071c5638ab3000e03340d08024807b005400581f500620034017801b01da001482487b10f9e1eb43aa870f004e056ca0280a9061e2b24371854110f615f401b860b1566071c5e78ac7284a353200dc005003610bc05f402f805a0034018800b002a07d40138005063a22bc120802f007a0c940768a07085e163416d8139282a4f9467086e50f5a28443cb8dca807b0c740188027115e00b4120802f001a00540058005143a2b3c3b88087085e128402682c4805b00340188005002a1c0c013800b0022028c01e88af008228745678087085e049486087710e763d240164041802a0c94457831d014600142d5870328e20aac218830d0fce0dbc50382d70fa100f60068011001600540fa8027000a41243d887af105e00f40028ed1006a287201ec0050016003400880a3002a07d482487b10e862acc01dc431060100d6002801b085e3a7a006c031037600348bf81a304460e0459b400d8376000400a8027000a0a0410c800d00220a4c20e80e120f900360058015004e048410c81f5001a068c0e2803d02f600d2006c00b002a009c0908281043200c438783f304420a0c00680e702d2088a006c13904c600140fa90490f621eb43cb87f90eaa08f40e384df03aa08c427b8211225a1024846841d0d0a45440cb804904fe40e41c68069001900d607381d5042100c6018800b002a02bc17481f5000a4f9400081bb22ca10741494031806202bc002800b002a378c0138ac127de1ebc41781f50e0603f455991a3003610bc008830f063a01dc5974031800a002c05780151bc6009c02e8ab2805b0cb4016802f850e23ec0f28312805b08ec1208f650021009e9b28345002a002c17f80af05d20922005c0271ece002c00a81f7004626dc00289a7086203dc02d90a7131a00bc07f802c805f008c00a802f011626dc002800b00b6429c4c6818519c603dc6ed8003059a030c082402780460c740138015005f002c0fb89b7000a03dc02d801b085e0c3a013c023136e002c002833f065626344d180c500b500960f9804d25f1007e3d887430f5a1d540fb804508e20554087811501a2033401f8052802328b40218015008e012c00880b50232007c02c805b05ca11c200fc011016a000402180470096013c0118381005e30ac6ed837307d200942758c308023012c0118047002a010c0088031070200bc02040118086011c0258023002a07dc218854d002222e458a88bb01da431419287ad01521de400f8025006a01c401340358086011c025804f002a02c401a8b12804f0054023804b0086013c0118011162a03b4862854d0f5a1de401d82e504710046021804b0a9a011c218804f004600541c0802f1bb61634514808709420b9417389bf0022009a025c023008e0054015804b160a2c348538a1e807726fc01d898e809700540238043016a000400180d9137101066ed80590702018c8628325010e13743d88f4307c201046ca4047834e07f41c0806d0086008c101858d1bb600be061838b27ed007e2a68431009e07dc38190c5064a16242c284db0f621eac81c8f430eca1d0c41d86e30b4e0204042802f01a21ac40ec8611003e06aa01ac093042600d2021c043140a02d4000802314fe001453b858d0702376c061943b14e9010e0218a2d0029010e1148005004629fc8538a768083107412c83e6807b43143d887cf0eca0c9426d86830112023c23588028073163406e40218042206c5f640278276289c592804f004d00d617394f6805b32dc00bc2d7002e01443e2806b01623762013c42f0081007e0888f4c802b0054021801f0006009a00fc0150072007c0e4804b13ad007e01c804f008d005601e8015004600e400f802d00ae15042a681c901ba015437d858d012a2dcc01a917f147a021c66090f9018a137402f40358072005402b854d003e008c06e858d03921bec01e8055012a2dcc2a0802d16ea135c01a8a3d010e330487c80c500bf1cf43a18afd168e1f6c41d883304820fd42e883b30dc617ac1be86ac806b007c0118039002a015c2a680dd16ea135c2c681c90df600f402a809516e61504016803506e21c3c05a81ff0002017c419885d1da2174457e86e30b4602ec356860b293e349c160405f8392015401180dd0e861f3c066806101a1015e00a801f005a00f401a802300be072406e80550b1a015c2e78a3d106645fc3a187cf16ea033406884d700c30f5c0ec80a320b22bf40838b7680bf005400f802d007a00d4011837300be) (ReplayFast.packedGroup 3 0x28b4009801501e203640f182f501fd00160028ddb00421ef43dd882710421a9c2828616801b00346c9400b8562003c12d800701620c746ed83810016001406a400f8012001c0588010800f006415a8019004a000c0048173000e006c9ac82a3001e4b72012c009098e000400480190c5a006c06e93590566000c00a80991efe22241908553060e273a011c1011a35007e6d986951855006e00d8381019e032c28a853100524a8200dc0190c5e00242364019800619dc0658ca480230e04a1d400d846a30da005c01d0012390c1278db3195a344c61980191ab9001e29980aa800b00ac6ed8023007100060008f670672)) (q (ReplayFast.packedGroup 2 0x24007800b00024d547db82cf11da51c43478f308027000c00282b5003a0024007800b000e02c46bf8099001a00040dd8a0d26aa3edc82f80c711264e3427a90568023067c077400d800e0cec00b4005800e02c40018dd90016003c015800701620e0410093df006602bc0ab80990a8a007c00e800d000a) (q (ReplayFast.packedGroup 1 0x344c6c7819f001a0a6c52a8a0d26aa0b9c00a4001800a001c0588009003a0ad400180130002008c6c58007046a00340088bec8003004c0018005056a) (ReplayFast.packedGroup 0 0xa001c058800b001e00047218009003a0ad40018c33195a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29589 : (runProg 6 (evenMask 217) (s29589,get4 s29589 0) p29589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h82 h86 h88 h90 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29589 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z789 79),Z5054,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2001 u47 47),Z6729,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2953 113),(R (R Z7647 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z249,Z4080,Z249,Z249⟩,⟨Z1248,(R Z5236 u84 84),Z1248,Z1248⟩,⟨Z2179,(R (R Z6877 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u63 Z3126 63),(R (R Z7788 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4663,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,Z5457,Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z7036,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z645 79),Z4880,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R Z5718 u102 102),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,⟨Z2750,(R (R Z7502 u24 24) u88 88),Z2750,Z2750⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R Z5093 u102 102),Z961,Z961⟩,⟨Z2033,Z6789,Z2033,Z2033⟩,⟨Z2994,(R (R Z7681 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z305 15),(R Z4212 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5258 u84 84) u100 100),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z6949 u24 24) u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3188,Z7828,Z3188,Z3188⟩⟩,⟨⟨Z486,Z4748,Z486,Z486⟩,⟨Z1504,Z5493,Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R (R Z7123 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3321⟩,⟨⟨Z689,(R Z4924 u84 84),Z689,Z689⟩,⟨Z1822,Z5752,Z1822,Z1822⟩,⟨(R (R Z2800 u102 102) u114 114),(R (R Z7518 u24 24) u88 88),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3595⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨(R u86 Z1051 86),Z5141,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2087,(R (R Z6824 u44 44) u108 108),Z2087,Z2087⟩,⟨(R u127 Z3045 127),(R (R Z7723 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z354,Z4368,Z354,Z354⟩,⟨(R Z1366 u31 31),(R (R Z5276 u84 84) u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2343 u111 111),Z6979,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3214⟩,⟨⟨(R u79 Z543 79),(R Z4778 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u86 Z1541 86),(R Z5623 u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2647,(R (R Z7314 u24 24) u88 88),Z2647,Z2647⟩,Z3395⟩,⟨⟨Z712,Z4980,Z712,Z712⟩,⟨Z1913,(R Z5776 u100 100),Z1913,Z1913⟩,⟨(R u127 Z2852 127),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3641⟩⟩,⟨⟨⟨Z194,Z3880,Z194,Z194⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5162 u102 102),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2141,Z6846,Z2141,Z2141⟩,⟨(R Z3095 u44 44),Z7752,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z397,Z4544,Z397,Z397⟩,⟨Z1403,(R Z5297 u84 84),Z1403,Z1403⟩,⟨(R u112 Z2377 112),Z7009,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z591 u44 44),Z4848,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5677 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R (R Z7410 u24 24) u88 88),Z2700,Z2700⟩,Z3454⟩,⟨⟨(R u79 Z743 79),Z5011,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1936,Z5850,Z1936,Z1936⟩,⟨Z2899,(R (R Z7562 u24 24) u88 88),Z2899,Z2899⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z5061 u84 84),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2007,Z6742,Z2007,Z2007⟩,⟨Z2961,Z7651,Z2961,Z2961⟩⟩,⟨⟨Z265,(R Z4124 u84 84),Z265,Z265⟩,⟨(R u90 Z1264 90),(R Z5242 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2186 u108 108),Z6883,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z7798 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,Z4733,Z455,Z455⟩,⟨(R Z1470 u31 31),(R Z5470 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2530 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u79 Z656 79),Z4901,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1772,(R Z5723 u102 102),Z1772,Z1772⟩,⟨Z2764,(R (R Z7506 u24 24) u88 88),Z2764,Z2764⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z5101,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2040,(R (R Z6795 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u90 Z3001 90),Z7687,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4220 u84 84) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1326 90),(R Z5262 u84 84),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2300,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z2300,Z2300⟩,⟨Z3196,(R (R Z7835 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z492,Z4756,Z492,Z492⟩,⟨(R u90 Z1527 90),(R Z5598 u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2607 49),(R (R Z7147 u44 44) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3326⟩,⟨⟨Z693,(R (R Z4928 u84 84) u102 102),Z693,Z693⟩,⟨Z1830,(R (R Z5756 u100 100) u102 102),Z1830,Z1830⟩,⟨(R u63 Z2814 63),(R (R Z7522 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3614⟩⟩,⟨⟨⟨Z156,Z3862,Z156,Z156⟩,⟨(R u86 Z1058 86),Z5147,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2107,Z6831,Z2107,Z2107⟩,⟨(R u127 Z3056 127),Z7733,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4472,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1382,(R (R Z5280 u84 84) u102 102),Z1382,Z1382⟩,⟨Z2348,Z6985,Z2348,Z2348⟩,Z3219⟩,⟨⟨(R u79 Z551 79),(R Z4783 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1606,(R Z5654 u102 102),Z1606,Z1606⟩,⟨Z2664,Z7333,Z2664,Z2664⟩,Z3415⟩,⟨⟨Z720,Z4989,Z720,Z720⟩,⟨(R Z1920 u102 102),(R Z5788 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2871,(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),Z2871,Z2871⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1151 u24 24) u31 31),Z5175,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2145,Z6859,Z2145,Z2145⟩,⟨Z3106,(R (R Z7761 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R Z403 u88 88),(R Z4577 u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1413,(R Z5302 u84 84),Z1413,Z1413⟩,⟨(R u112 Z2386 112),Z7014,(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u127 Z3248 127)⟩,⟨⟨Z605,Z4856,Z605,Z605⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5692,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2712 49),(R (R Z7480 u44 44) u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3460⟩,⟨⟨(R u79 Z751 79),(R Z5019 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1941,Z6715,Z1941,Z1941⟩,⟨(R Z2908 u88 88),(R (R Z7566 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5065 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2016,Z6747,Z2016,Z2016⟩,⟨Z2971,(R (R Z7662 u44 44) u108 108),Z2971,Z2971⟩⟩,⟨⟨(R Z273 u22 22),(R Z4155 u102 102),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1273,(R Z5247 u84 84),Z1273,Z1273⟩,⟨(R (R Z2212 u44 44) u47 47),Z6893,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3162 127),(R (R Z7810 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z466,Z4739,Z466,Z466⟩,⟨Z1493,(R Z5478 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2535 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z660 79),Z4909,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1788,Z5732,Z1788,Z1788⟩,⟨(R Z2776 u22 22),(R (R Z7510 u24 24) u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z979,Z5125,Z979,Z979⟩,⟨Z2049,(R (R Z6802 u24 24) u88 88),Z2049,Z2049⟩,⟨(R u90 Z3010 90),Z7693,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4252 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5267 u84 84),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2326,(R (R Z6958 u24 24) u88 88),Z2326,Z2326⟩,⟨Z3200,(R (R Z7844 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u90 Z501 90),Z4767,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1533 90),Z5606,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2623 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3372⟩,⟨⟨Z697,(R Z4932 u84 84),Z697,Z697⟩,⟨(R Z1843 u44 44),(R Z5761 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u127 Z2834 127),(R (R Z7527 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3618⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5152 u100 100),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2115,Z6835,Z2115,Z2115⟩,⟨(R u127 Z3063 127),Z7741,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4516 u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1390 u95 95),(R Z5285 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2356,Z6994,Z2356,Z2356⟩,Z3224⟩,⟨⟨Z562,Z4810,Z562,Z562⟩,⟨(R (R Z1630 u24 24) u31 31),Z5662,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨Z2670,(R (R Z7390 u44 44) u108 108),Z2670,Z2670⟩,Z3432⟩,⟨⟨(R u15 Z726 15),(R Z4993 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1928,(R Z5799 u102 102),Z1928,Z1928⟩,⟨(R Z2883 u24 24),(R (R Z7553 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3946,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,Z5192,Z1168,Z1168⟩,⟨Z2155,Z6867,Z2155,Z2155⟩,⟨(R Z3118 u108 108),Z7767,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4596 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1424 90),(R Z5310 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2399 u102 102),Z7020,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z614 u108 108),(R Z4861 u100 100),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1712,(R (R Z5708 u100 100) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2731 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3467⟩,⟨⟨(R u15 Z761 15),(R Z5024 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1945,Z6720,Z1945,Z1945⟩,⟨(R u49 Z2920 49),(R (R Z7638 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z937,(R Z5070 u84 84),Z937,Z937⟩,⟨(R Z2028 u111 111),Z6785,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2989 u26 26),(R (R Z7673 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u86 Z287 86),Z4168,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5253 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2230,Z6929,Z2230,Z2230⟩,⟨(R u127 Z3166 127),Z7817,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4743,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1497 u95 95),Z5488,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2543 49),Z7107,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3317⟩,⟨⟨Z681,Z4914,Z681,Z681⟩,⟨(R Z1814 u100 100),Z5744,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2781,(R (R Z7514 u24 24) u88 88),Z2781,Z2781⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3845,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z5135,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u112 Z2076 112),Z6807,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u63 Z3024 63),Z7708,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4333 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R (R Z5271 u84 84) u100 100),Z1341,Z1341⟩,⟨Z2330,Z6974,Z2330,Z2330⟩,⟨Z3209,Z7852,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z518 15),(R Z4773 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5614 u100 100),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2634 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3380⟩,⟨⟨Z706,(R Z4956 u100 100),Z706,Z706⟩,⟨Z1896,(R Z5769 u100 100),Z1896,Z1896⟩,⟨(R u127 Z2846 127),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3876,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5157 u102 102),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2133,Z6840,Z2133,Z2133⟩,⟨Z3086,Z7746,Z3086,Z3086⟩⟩,⟨⟨Z386,Z4524,Z386,Z386⟩,⟨Z1399,(R Z5291 u84 84),Z1399,Z1399⟩,⟨Z2366,Z6999,Z2366,Z2366⟩,Z3228⟩,⟨⟨(R Z587 u44 44),Z4836,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1655 u95 95),(R Z5671 u100 100),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R (R Z2695 u84 84) u114 114),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3437⟩,⟨⟨(R u15 Z732 15),(R Z5003 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1932,(R Z5815 u102 102),Z1932,Z1932⟩,⟨Z2888,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z2888,Z2888⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4016 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5215 u84 84),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2168,Z6873,Z2168,Z2168⟩,⟨(R Z3122 u108 108),Z7774,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4624,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1436 90),Z5436,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),(R (R Z7029 u44 44) u108 108),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,(R u63 Z3265 63)⟩,⟨⟨Z618,(R Z4868 u102 102),Z618,Z618⟩,⟨Z1735,(R Z5714 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2739 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3510⟩,⟨⟨(R u79 Z785 79),Z5033,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1977,Z6725,Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z7643,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z790 79),Z5056,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2002 u47 47),(R (R Z6734 u24 24) u88 88),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2955 113),Z7648,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z256,(R Z4084 u100 100),Z256,Z256⟩,⟨(R Z1259 u26 26),(R (R Z5237 u84 84) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2180,Z6879,Z2180,Z2180⟩,⟨(R u63 Z3127 63),(R (R Z7789 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4664,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1454,Z5461,Z1454,Z1454⟩,⟨(R u49 Z2513 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z646 79),Z4881,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R Z5719 u102 102),Z1765,Z1765⟩,⟨Z2753,(R (R Z7503 u24 24) u88 88),Z2753,Z2753⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3814,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z963,Z5095,Z963,Z963⟩,⟨Z2034,Z6791,Z2034,Z2034⟩,⟨(R u90 Z2995 90),Z7683,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4216 u84 84) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z5259 u84 84) u102 102),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6951 u24 24) u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3190,Z7830,Z3190,Z3190⟩⟩,⟨⟨(R u90 Z488 90),Z4749,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1510,Z5507,Z1510,Z1510⟩,⟨Z2594,Z7129,Z2594,Z2594⟩,Z3323⟩,⟨⟨Z690,(R Z4925 u84 84),Z690,Z690⟩,⟨Z1824,(R (R Z5753 u100 100) u102 102),Z1824,Z1824⟩,⟨Z2806,(R (R Z7519 u24 24) u88 88),Z2806,Z2806⟩,Z3598⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R u86 Z1052 86),Z5143,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2089,Z6826,Z2089,Z2089⟩,⟨(R u127 Z3049 127),(R (R Z7724 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z357,Z4428,Z357,Z357⟩,⟨Z1369,(R (R Z5277 u84 84) u102 102),Z1369,Z1369⟩,⟨(R Z2344 u111 111),Z6980,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3215⟩,⟨⟨(R u79 Z544 79),(R Z4779 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5635,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2656,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z2656,Z2656⟩,Z3397⟩,⟨⟨Z715,(R Z4981 u100 100),Z715,Z715⟩,⟨Z1917,(R Z5780 u100 100),Z1917,Z1917⟩,⟨Z2855,(R (R Z7542 u24 24) u88 88),Z2855,Z2855⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1129,(R Z5163 u102 102),Z1129,Z1129⟩,⟨Z2142,Z6847,Z2142,Z2142⟩,⟨(R Z3096 u44 44),(R (R Z7754 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z400 u88 88),Z4548,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1404,(R Z5298 u84 84),Z1404,Z1404⟩,⟨(R u112 Z2378 112),(R (R Z7011 u44 44) u108 108),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u63 Z3238 63)⟩,⟨⟨Z593,(R Z4849 u100 100),Z593,Z593⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5678 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2701 49),(R (R Z7439 u44 44) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3455⟩,⟨⟨(R u79 Z744 79),(R (R Z5012 u100 100) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1937,Z5851,Z1937,Z1937⟩,⟨Z2902,(R (R Z7563 u24 24) u88 88),Z2902,Z2902⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z5062 u84 84),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2009,(R (R Z6743 u44 44) u108 108),Z2009,Z2009⟩,⟨Z2965,(R (R Z7655 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z270 u22 22),Z4148,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u90 Z1265 90),(R Z5244 u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2188 u108 108),(R (R Z6887 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3152 127),Z7801,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,(R Z4734 u84 84),Z459,Z459⟩,⟨(R Z1471 u31 31),(R Z5471 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2531 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z657 79),Z4902,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1773,(R Z5724 u102 102),Z1773,Z1773⟩,⟨Z2765,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),Z2765,Z2765⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z5116,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2042,(R (R Z6796 u24 24) u88 88),Z2042,Z2042⟩,⟨Z3003,Z7689,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z328 79),(R Z4224 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1327 90),(R Z5263 u84 84),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2313,(R (R Z6955 u24 24) u88 88),Z2313,Z2313⟩,⟨Z3197,(R (R Z7836 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u90 Z495 90),Z4757,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u86 Z1528 86),(R Z5599 u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2610 49),Z7150,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3327⟩,⟨⟨Z694,(R Z4929 u84 84),Z694,Z694⟩,⟨Z1831,(R (R Z5758 u100 100) u102 102),Z1831,Z1831⟩,⟨(R u63 Z2815 63),(R (R Z7523 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3615⟩⟩,⟨⟨⟨Z158,Z3863,Z158,Z158⟩,⟨(R u86 Z1059 86),(R (R Z5148 u100 100) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2108,Z6832,Z2108,Z2108⟩,⟨(R u127 Z3057 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z375,(R Z4479 u102 102),Z375,Z375⟩,⟨Z1387,(R (R Z5282 u84 84) u102 102),Z1387,Z1387⟩,⟨Z2353,(R (R Z6987 u44 44) u108 108),Z2353,Z2353⟩,Z3220⟩,⟨⟨(R u79 Z555 79),(R Z4803 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1627 u24 24) u31 31),Z5656,(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨Z2665,(R (R Z7338 u44 44) u108 108),Z2665,Z2665⟩,Z3417⟩,⟨⟨Z721,Z4990,Z721,Z721⟩,⟨(R Z1922 u102 102),(R Z5789 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2880,(R (R Z7549 u24 24) u88 88),Z2880,Z2880⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3886,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5177,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2146,Z6861,Z2146,Z2146⟩,⟨Z3108,(R (R Z7762 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R Z404 u88 88),(R Z4579 u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1414,(R Z5304 u84 84),Z1414,Z1414⟩,⟨(R u112 Z2387 112),Z7015,(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u127 Z3249 127)⟩,⟨⟨Z608,Z4857,Z608,Z608⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5700,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2713 49),Z7486,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3463⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5020 u100 100),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1942,Z6716,Z1942,Z1942⟩,⟨(R Z2909 u88 88),(R (R Z7583 u44 44) u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z5066 u84 84),Z917,Z917⟩,⟨(R Z2024 u111 111),(R (R Z6779 u24 24) u88 88),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2977,Z7665,Z2977,Z2977⟩⟩,⟨⟨Z275,(R Z4156 u102 102),Z275,Z275⟩,⟨Z1277,(R (R Z5248 u84 84) u100 100),Z1277,Z1277⟩,⟨(R (R Z2214 u44 44) u47 47),Z6899,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3163 127),(R (R Z7811 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z472,Z4740,Z472,Z472⟩,⟨(R Z1494 u95 95),(R Z5479 u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2537 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨Z669,Z4910,Z669,Z669⟩,⟨Z1808,Z5735,Z1808,Z1808⟩,⟨(R Z2777 u22 22),(R (R Z7511 u24 24) u88 88),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z980,(R Z5128 u100 100),Z980,Z980⟩,⟨(R Z2056 u48 48),(R (R Z6803 u24 24) u88 88),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z3012 u114 114),Z7695,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z340 79),Z4320,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R (R Z5268 u84 84) u100 100) u102 102),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2327,Z6961,Z2327,Z2327⟩,⟨Z3201,(R (R Z7845 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u90 Z504 90),(R Z4769 u84 84),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u86 Z1534 86),Z5607,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2624 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3375⟩,⟨⟨Z702,(R Z4934 u84 84),Z702,Z702⟩,⟨Z1871,(R Z5765 u100 100),Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R (R Z7528 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3619⟩⟩,⟨⟨⟨Z164,Z3873,Z164,Z164⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5154 u100 100),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2121,Z6836,Z2121,Z2121⟩,⟨Z3068,Z7742,Z3068,Z3068⟩⟩,⟨⟨(R Z379 u24 24),(R Z4517 u102 102),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1392 u95 95),(R Z5287 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2357,(R (R Z6996 u44 44) u108 108),Z2357,Z2357⟩,Z3225⟩,⟨⟨Z565,Z4811,Z565,Z565⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z5663 u100 100) u102 102),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨Z2671,(R (R Z7399 u24 24) u88 88),Z2671,Z2671⟩,Z3433⟩,⟨⟨(R u15 Z727 15),Z4995,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1929,(R Z5800 u102 102),Z1929,Z1929⟩,⟨(R Z2884 u24 24),(R (R Z7554 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3980,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5211 u84 84),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2156,(R (R Z6869 u44 44) u108 108),Z2156,Z2156⟩,⟨Z3119,Z7768,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z415 1),(R Z4600 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1430,(R Z5311 u84 84),Z1430,Z1430⟩,⟨(R u112 Z2494 112),(R (R Z7022 u44 44) u108 108),(R u112 Z2494 112),(R u112 Z2494 112)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z615 u108 108),(R Z4865 u100 100),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1723,(R Z5709 u100 100),Z1723,Z1723⟩,⟨(R u113 Z2732 113),(R (R Z7493 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3498⟩,⟨⟨(R u15 Z763 15),(R Z5026 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1946,Z6721,Z1946,Z1946⟩,⟨(R u49 Z2921 49),Z7639,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z5071 u84 84),Z940,Z940⟩,⟨(R Z2029 u111 111),Z6786,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2990 u26 26),Z7677,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z4172,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 Z1317 90),(R Z5255 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2235,(R (R Z6941 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3175,(R (R Z7818 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R Z483 u26 26),Z4744,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1499 u95 95),Z5489,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2544 49),(R (R Z7113 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3318⟩,⟨⟨Z682,Z4919,Z682,Z682⟩,⟨(R Z1815 u100 100),Z5746,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u86 Z2783 86),(R (R Z7515 u24 24) u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,Z5136,Z1023,Z1023⟩,⟨(R (R Z2079 u100 100) u102 102),Z6808,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z3025 63),Z7710,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4335 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,(R (R Z5272 u84 84) u100 100),Z1343,Z1343⟩,⟨Z2331,Z6975,Z2331,Z2331⟩,Z3211⟩,⟨⟨(R u15 Z519 15),(R (R Z4774 u84 84) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1538 90),(R Z5615 u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2635 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3392⟩,⟨⟨Z708,(R Z4957 u102 102),Z708,Z708⟩,⟨Z1897,(R Z5771 u100 100),Z1897,Z1897⟩,⟨(R u127 Z2847 127),(R (R Z7535 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3635⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3877,(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z5158 u102 102),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2134,Z6842,Z2134,Z2134⟩,⟨(R Z3092 u44 44),Z7747,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z390,Z4528,Z390,Z390⟩,⟨Z1400,(R Z5293 u84 84),Z1400,Z1400⟩,⟨Z2367,Z7000,Z2367,Z2367⟩,Z3229⟩,⟨⟨(R Z588 u44 44),Z4838,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1656 u88 88) u95 95),(R Z5673 u102 102),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R Z7407 u24 24) u88 88),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,Z3439⟩,⟨⟨(R u15 Z735 15),Z5005,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1933,Z5835,Z1933,Z1933⟩,⟨Z2891,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z2891,Z2891⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4024,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1181 u95 95),(R Z5219 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2169,(R (R Z6874 u44 44) u108 108),Z2169,Z2169⟩,⟨(R Z3123 u108 108),(R (R Z7777 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4652,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1439,Z5447,Z1439,Z1439⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R (R Z7030 u44 44) u108 108),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z621 15),(R Z4869 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1736,(R Z5715 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2743 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3512⟩,⟨⟨(R u79 Z786 79),Z5039,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,(R (R Z6726 u44 44) u108 108),Z1978,Z1978⟩,⟨(R u113 Z2946 113),Z7644,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 (R u79 Z791 79) 112),(R Z5058 u84 84),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z2004,Z6737,Z2004,Z2004⟩,⟨(R u113 Z2956 113),Z7649,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z258,Z4096,Z258,Z258⟩,⟨(R Z1260 u26 26),(R (R Z5238 u84 84) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2183 u108 108),Z6880,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3128 63),(R (R Z7790 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4668,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1464,(R (R Z5464 u100 100) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2518 49),(R (R Z7063 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z647 79),Z4886,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,(R Z5720 u102 102),Z1770,Z1770⟩,⟨Z2755,(R (R Z7504 u24 24) u88 88),Z2755,Z2755⟩,Z3525⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨(R (R Z964 u81 81) u84 84),Z5099,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2036,(R (R Z6793 u24 24) u88 88),Z2036,Z2036⟩,⟨Z2997,Z7684,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4217 u84 84) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1324 90),(R Z5260 u84 84),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2241 u111 111),(R (R Z6952 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3194,(R (R Z7833 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z489,Z4750,Z489,Z489⟩,⟨Z1516,Z5508,Z1516,Z1516⟩,⟨(R u49 Z2597 49),(R (R Z7132 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3324⟩,⟨⟨Z691,(R Z4926 u84 84),Z691,Z691⟩,⟨Z1825,(R (R Z5754 u100 100) u102 102),Z1825,Z1825⟩,⟨(R u63 Z2808 63),(R (R Z7520 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3602⟩⟩,⟨⟨⟨Z147,Z3860,Z147,Z147⟩,⟨(R u86 Z1053 86),Z5145,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2090,Z6829,Z2090,Z2090⟩,⟨(R u127 Z3050 127),(R (R Z7726 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z360,Z4444,Z360,Z360⟩,⟨Z1375,(R (R Z5278 u84 84) u102 102),Z1375,Z1375⟩,⟨(R Z2345 u111 111),Z6982,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3217⟩,⟨⟨(R u79 Z545 79),(R Z4781 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5636,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2660,(R (R Z7317 u24 24) u88 88),Z2660,Z2660⟩,Z3399⟩,⟨⟨Z718,(R Z4982 u102 102),Z718,Z718⟩,⟨(R Z1918 u102 102),(R Z5786 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R (R Z7544 u24 24) u88 88),Z2859,Z2859⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1141,(R Z5164 u102 102),Z1141,Z1141⟩,⟨Z2143,(R (R Z6851 u44 44) u108 108),Z2143,Z2143⟩,⟨(R Z3097 u44 44),(R (R Z7759 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z401,Z4552,Z401,Z401⟩,⟨Z1411,(R Z5300 u84 84),Z1411,Z1411⟩,⟨Z2380,Z7012,Z2380,Z2380⟩,(R u63 Z3241 63)⟩,⟨⟨Z599,(R Z4850 u102 102),Z599,Z599⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5679 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z7448 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3456⟩,⟨⟨(R u79 Z747 79),(R Z5014 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1939,Z5872,Z1939,Z1939⟩,⟨Z2906,(R (R Z7564 u24 24) u88 88),Z2906,Z2906⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5063 u84 84) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2010,Z6744,Z2010,Z2010⟩,⟨Z2966,Z7657,Z2966,Z2966⟩⟩,⟨⟨(R Z271 u22 22),(R Z4152 u100 100),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u90 Z1267 90),(R Z5245 u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2189,Z6889,Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z7804,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z460,Z4736,Z460,Z460⟩,⟨Z1490,(R Z5472 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2532 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z658 79),(R Z4904 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1774,Z5725,Z1774,Z1774⟩,⟨Z2767,(R (R Z7508 u24 24) u88 88),Z2767,Z2767⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z969 u81 81),(R Z5117 u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2043,(R (R Z6798 u24 24) u88 88),Z2043,Z2043⟩,⟨(R u90 Z3004 90),Z7690,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4228 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5265 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2318 u47 47),(R (R Z6956 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3198,Z7838,Z3198,Z3198⟩⟩,⟨⟨(R u90 Z497 90),(R Z4758 u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5601,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2621 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3352⟩,⟨⟨Z695,(R Z4930 u84 84),Z695,Z695⟩,⟨Z1834,(R (R Z5759 u100 100) u102 102),Z1834,Z1834⟩,⟨(R u63 Z2820 63),(R (R Z7524 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3616⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,⟨(R Z1075 u81 81),(R Z5149 u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2110,Z6833,Z2110,Z2110⟩,⟨(R u127 Z3061 127),Z7737,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4480 u102 102),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1388 u95 95),(R (R Z5283 u84 84) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2354,Z6992,Z2354,Z2354⟩,Z3222⟩,⟨⟨(R u79 Z556 79),(R Z4804 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1628 u24 24) u31 31),Z5660,(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨Z2666,(R (R Z7348 u44 44) u108 108),Z2666,Z2666⟩,Z3418⟩,⟨⟨Z722,Z4991,Z722,Z722⟩,⟨Z1925,(R Z5793 u102 102),Z1925,Z1925⟩,⟨(R Z2881 u24 24),(R (R Z7550 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3930,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5190,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2153,(R (R Z6864 u44 44) u108 108),Z2153,Z2153⟩,⟨Z3112,Z7764,Z3112,Z3112⟩⟩,⟨⟨(R Z405 u88 88),(R Z4584 u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1421 90),(R Z5305 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 Z2390 112),(R (R Z7017 u44 44) u108 108),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 Z3250 127)⟩,⟨⟨Z612,Z4858,Z612,Z612⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5706,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3464⟩,⟨⟨(R u15 Z759 15),(R Z5021 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,(R (R Z6717 u24 24) u88 88),Z1943,Z1943⟩,⟨(R Z2910 u88 88),(R (R Z7592 u44 44) u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R Z5067 u84 84),Z922,Z922⟩,⟨(R Z2025 u111 111),Z6782,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2979,(R (R Z7668 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u86 Z276 86),Z4160,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1287 u81 81),(R (R Z5249 u84 84) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2215 u47 47),Z6920,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3164 127),Z7813,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z474,(R Z4741 u100 100),Z474,Z474⟩,⟨(R Z1495 u95 95),(R Z5480 u102 102),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z7093 u24 24) u88 88),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,(R u127 Z3299 127)⟩,⟨⟨Z671,(R Z4911 u100 100),Z671,Z671⟩,⟨(R Z1812 u100 100),Z5736,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2778 u22 22),(R (R Z7512 u24 24) u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3832,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,(R Z5129 u102 102),Z990,Z990⟩,⟨(R u112 Z2064 112),(R (R Z6804 u24 24) u88 88),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3018,(R (R Z7700 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),Z4324,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5269 u84 84) u100 100),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2328,Z6971,Z2328,Z2328⟩,⟨Z3203,(R (R Z7846 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R Z507 u66 66),(R Z4771 u84 84),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u86 Z1535 86),(R (R Z5608 u100 100) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2632 113),Z7305,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3376⟩,⟨⟨Z703,(R Z4935 u84 84),Z703,Z703⟩,⟨Z1873,(R Z5766 u100 100),Z1873,Z1873⟩,⟨(R u127 Z2840 127),(R (R Z7529 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3620⟩⟩,⟨⟨⟨Z172,Z3874,Z172,Z172⟩,⟨(R u86 Z1111 86),(R Z5155 u100 100),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2130,Z6837,Z2130,Z2130⟩,⟨Z3071,(R (R Z7743 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z380,(R Z4519 u102 102),Z380,Z380⟩,⟨(R Z1393 u95 95),(R Z5289 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2358,Z6997,Z2358,Z2358⟩,Z3226⟩,⟨⟨Z579,Z4812,Z579,Z579⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z5669 u100 100),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨Z2678,(R (R Z7400 u24 24) u88 88),Z2678,Z2678⟩,Z3434⟩,⟨⟨(R u15 Z728 15),Z5001,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1930,(R Z5801 u102 102),Z1930,Z1930⟩,⟨(R Z2885 u24 24),(R (R Z7556 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3983 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5212 u84 84) u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2157 u44 44),Z6870,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3120 u108 108),(R (R Z7771 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4612 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1432 90),(R Z5312 u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u112 Z2495 112),(R (R Z7027 u44 44) u108 108),(R u112 Z2495 112),(R u112 Z2495 112)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R Z616 u108 108),(R Z4866 u100 100),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1733,(R Z5710 u100 100),Z1733,Z1733⟩,⟨(R u113 Z2733 113),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3500⟩,⟨⟨(R u15 Z764 15),(R Z5027 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1948,Z6722,Z1948,Z1948⟩,⟨(R u49 Z2932 49),Z7641,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R Z5072 u84 84),Z941,Z941⟩,⟨Z2030,Z6787,Z2030,Z2030⟩,⟨(R Z2991 u26 26),(R (R Z7679 u44 44) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z300,(R Z4204 u84 84),Z300,Z300⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5256 u84 84),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z6947 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3177,(R (R Z7824 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R Z484 u26 26),Z4745,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1500,Z5491,Z1500,Z1500⟩,⟨(R u49 Z2546 49),Z7114,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3319⟩,⟨⟨Z683,Z4920,Z683,Z683⟩,⟨Z1819,Z5750,Z1819,Z1819⟩,⟨(R u86 Z2788 86),(R (R Z7516 u24 24) u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1046 u22 22),(R Z5138 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,Z6819,Z2083,Z2083⟩,⟨(R u63 Z3036 63),(R (R Z7713 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z349,Z4340,Z349,Z349⟩,⟨(R Z1362 u31 31),(R (R Z5274 u84 84) u100 100),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2339,(R (R Z6977 u44 44) u108 108),Z2339,Z2339⟩,Z3212⟩,⟨⟨(R u15 Z531 15),(R (R Z4775 u84 84) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1539 90),(R Z5616 u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2636 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3393⟩,⟨⟨Z709,Z4959,Z709,Z709⟩,⟨Z1911,(R Z5772 u100 100),Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R (R Z7536 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3637⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z3878,(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5159 u102 102),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2135,(R (R Z6843 u44 44) u108 108),Z2135,Z2135⟩,⟨Z3093,(R (R Z7749 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z392,Z4532,Z392,Z392⟩,⟨Z1401,(R Z5295 u84 84),Z1401,Z1401⟩,⟨Z2368,Z7001,Z2368,Z2368⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z589 u44 44),(R Z4839 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1657 u88 88) u95 95),(R Z5674 u102 102),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R Z7408 u24 24) u88 88),(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,Z3451⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z5009,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1934,Z5840,Z1934,Z1934⟩,⟨Z2896,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z2896,Z2896⟩,Z3675⟩⟩,⟨⟨⟨Z244,Z4052,Z244,Z244⟩,⟨Z1235,(R Z5220 u84 84),Z1235,Z1235⟩,⟨Z2171,(R (R Z6875 u44 44) u108 108),Z2171,Z2171⟩,⟨Z3124,Z7778,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),Z4656,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1445 u84 84),(R Z5454 u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z7032,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z622 15),(R Z4873 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1737,(R Z5716 u100 100),Z1737,Z1737⟩,⟨(R u113 Z2744 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3517⟩,⟨⟨(R u79 Z787 79),Z5040,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1984,Z6727,Z1984,Z1984⟩,⟨(R u113 Z2947 113),Z7645,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u79 Z792 79),(R Z5060 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2006,Z6738,Z2006,Z2006⟩,⟨(R u113 Z2958 113),Z7650,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z262,Z4116,Z262,Z262⟩,⟨(R u90 Z1262 90),(R Z5240 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2185 u108 108),Z6881,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3140 63),Z7792,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4672,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1465,(R Z5466 u100 100),Z1465,Z1465⟩,⟨(R u49 Z2524 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z648 79),Z4888,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1771,(R Z5722 u102 102),Z1771,Z1771⟩,⟨Z2756,(R (R Z7505 u24 24) u88 88),Z2756,Z2756⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z5100,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2037,(R (R Z6794 u24 24) u88 88),Z2037,Z2037⟩,⟨(R u90 Z2998 90),Z7685,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4219 u84 84) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5261 u84 84),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2295,(R (R Z6953 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3195,(R (R Z7834 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u90 Z491 90),(R Z4751 u84 84),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5589 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2598 49),Z7135,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3325⟩,⟨⟨Z692,(R (R Z4927 u84 84) u100 100),Z692,Z692⟩,⟨Z1828,(R (R Z5755 u100 100) u102 102),Z1828,Z1828⟩,⟨(R u63 Z2811 63),(R (R Z7521 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3613⟩⟩,⟨⟨⟨Z150,Z3861,Z150,Z150⟩,⟨(R u86 Z1057 86),Z5146,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2096,Z6830,Z2096,Z2096⟩,⟨(R u127 Z3051 127),Z7728,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z366,Z4464,Z366,Z366⟩,⟨Z1376,(R (R Z5279 u84 84) u102 102),Z1376,Z1376⟩,⟨(R Z2347 u111 111),Z6984,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3218⟩,⟨⟨(R u79 Z550 79),(R Z4782 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1546 86),(R Z5653 u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2662,(R (R Z7319 u24 24) u88 88),Z2662,Z2662⟩,Z3412⟩,⟨⟨Z719,Z4984,Z719,Z719⟩,⟨(R Z1919 u102 102),(R Z5787 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2865,(R (R Z7545 u24 24) u88 88),Z2865,Z2865⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3883,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1150 u24 24) u31 31),Z5169,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2144,(R (R Z6858 u44 44) u108 108),Z2144,Z2144⟩,⟨Z3099,(R (R Z7760 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R Z402 u88 88),(R Z4564 u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1412,(R Z5301 u84 84),Z1412,Z1412⟩,⟨Z2381,Z7013,Z2381,Z2381⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z602,Z4852,Z602,Z602⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5690,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z7459,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3458⟩,⟨⟨(R u79 Z748 79),(R Z5018 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1940,Z6713,Z1940,Z1940⟩,⟨(R Z2907 u88 88),(R (R Z7565 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5064 u84 84) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2013,Z6745,Z2013,Z2013⟩,⟨Z2968,Z7660,Z2968,Z2968⟩⟩,⟨⟨(R Z272 u22 22),(R Z4153 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1268 90),(R Z5246 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6891,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u127 Z3154 127),(R (R Z7809 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z463,Z4738,Z463,Z463⟩,⟨Z1491,(R Z5474 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u79 Z659 79),Z4906,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,Z5729,Z1783,Z1783⟩,⟨(R Z2775 u22 22),(R (R Z7509 u24 24) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z978,(R Z5118 u102 102),Z978,Z978⟩,⟨Z2046,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z2046,Z2046⟩,⟨(R u90 Z3007 90),(R (R Z7692 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4248 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5266 u84 84),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R Z2319 u47 47),(R (R Z6957 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3199,(R (R Z7843 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z498,(R Z4759 u102 102),Z498,Z498⟩,⟨(R u90 Z1532 90),Z5605,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2622 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3357⟩,⟨⟨Z696,(R Z4931 u84 84),Z696,Z696⟩,⟨Z1837,(R (R Z5760 u100 100) u102 102),Z1837,Z1837⟩,⟨(R u63 Z2826 63),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3617⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5150 u100 100),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2112,(R (R Z6834 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u127 Z3062 127),Z7739,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4488,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1389 u95 95),(R (R Z5284 u84 84) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2355,Z6993,Z2355,Z2355⟩,Z3223⟩,⟨⟨(R u79 Z557 79),Z4806,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1629 u31 31),Z5661,(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨Z2667,(R (R Z7372 u44 44) u108 108),Z2667,Z2667⟩,Z3420⟩,⟨⟨Z723,(R Z4992 u100 100),Z723,Z723⟩,⟨Z1927,(R Z5796 u102 102),Z1927,Z1927⟩,⟨(R Z2882 u24 24),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3938 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,Z5191,Z1167,Z1167⟩,⟨Z2154,Z6865,Z2154,Z2154⟩,⟨Z3115,Z7766,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z408 1),(R Z4592 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1423 90),(R Z5306 u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2393,Z7019,Z2393,Z2393⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z613 u108 108),(R (R Z4859 u100 100) u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5707,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3465⟩,⟨⟨(R u15 Z760 15),(R Z5022 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1944,Z6719,Z1944,Z1944⟩,⟨(R Z2911 u88 88),(R (R Z7624 u44 44) u108 108),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3774,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z926,(R Z5068 u84 84),Z926,Z926⟩,⟨(R Z2027 u111 111),Z6783,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2987 u26 26),Z7671,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u86 Z281 86),Z4164,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1315 90),(R Z5251 u84 84),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2229,(R (R Z6927 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u127 Z3165 127),Z7815,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z481,(R Z4742 u102 102),Z481,Z481⟩,⟨(R Z1496 u95 95),Z5481,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2542 49),(R (R Z7094 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨Z676,(R Z4912 u102 102),Z676,Z676⟩,⟨(R Z1813 u100 100),Z5737,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2779 u22 22),(R (R Z7513 u24 24) u88 88),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z995 u24 24),Z5131,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u112 Z2065 112),(R (R Z6805 u24 24) u88 88),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u63 Z3023 63),(R (R Z7707 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4328,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1337 90),(R (R Z5270 u84 84) u100 100),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2329,Z6972,Z2329,Z2329⟩,⟨Z3208,(R (R Z7847 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z512,(R Z4772 u84 84),Z512,Z512⟩,⟨Z1536,(R Z5610 u100 100),Z1536,Z1536⟩,⟨(R u113 Z2633 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3378⟩,⟨⟨Z704,(R Z4936 u84 84),Z704,Z704⟩,⟨Z1894,(R Z5767 u100 100),Z1894,Z1894⟩,⟨(R u127 Z2841 127),(R (R Z7530 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3875,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R u86 Z1112 86),(R Z5156 u100 100),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2131,Z6838,Z2131,Z2131⟩,⟨Z3080,Z7744,Z3080,Z3080⟩⟩,⟨⟨Z383,(R Z4520 u102 102),Z383,Z383⟩,⟨Z1394,(R Z5290 u84 84),Z1394,Z1394⟩,⟨Z2365,Z6998,Z2365,Z2365⟩,Z3227⟩,⟨⟨Z586,Z4827,Z586,Z586⟩,⟨(R (R Z1654 u88 88) u95 95),(R Z5670 u100 100),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R (R Z2694 u100 100) u114 114),(R (R Z7403 u24 24) u88 88),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3436⟩,⟨⟨(R u15 Z731 15),(R Z5002 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1931,(R Z5814 u102 102),Z1931,Z1931⟩,⟨Z2886,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z2886,Z2886⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4008,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5213 u84 84) u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2159 u44 44),Z6872,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3121 u108 108),Z7772,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4620 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1433 90),(R Z5434 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),(R (R Z7028 u44 44) u108 108),(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,Z3264⟩,⟨⟨(R Z617 u108 108),(R Z4867 u100 100),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1734,(R Z5712 u100 100),Z1734,Z1734⟩,⟨(R u113 Z2738 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3508⟩,⟨⟨(R u15 Z766 15),(R Z5028 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1950,Z6723,Z1950,Z1950⟩,⟨(R u113 Z2940 113),Z7642,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z960,(R Z5092 u100 100),Z960,Z960⟩,⟨Z2031,(R (R Z6788 u44 44) u108 108),Z2031,Z2031⟩,⟨Z2992,(R (R Z7680 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z302 15),(R Z4208 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1320 90),(R Z5257 u84 84),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z6948 u24 24) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3182,(R (R Z7825 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R Z485 u26 26),Z4746,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1503,Z5492,Z1503,Z1503⟩,⟨(R u49 Z2547 49),Z7115,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3320⟩,⟨⟨Z688,(R Z4922 u84 84),Z688,Z688⟩,⟨Z1821,Z5751,Z1821,Z1821⟩,⟨(R u86 Z2794 86),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1048 u22 22),(R Z5139 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2084,Z6820,Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R (R Z7718 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,Z4344,Z353,Z353⟩,⟨(R Z1364 u31 31),(R (R Z5275 u84 84) u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2342 u111 111),Z6978,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3213⟩,⟨⟨(R u79 Z539 79),(R Z4777 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u86 Z1540 86),(R Z5618 u102 102),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2645,(R (R Z7313 u24 24) u88 88),Z2645,Z2645⟩,Z3394⟩,⟨⟨Z710,Z4965,Z710,Z710⟩,⟨Z1912,(R Z5773 u100 100),Z1912,Z1912⟩,⟨(R u127 Z2850 127),(R (R Z7539 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3639⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z3879,(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R u86 Z1122 86),(R Z5160 u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2136,Z6844,Z2136,Z2136⟩,⟨(R Z3094 u44 44),Z7751,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z394,Z4536,Z394,Z394⟩,⟨Z1402,(R Z5296 u84 84),Z1402,Z1402⟩,⟨(R u112 Z2375 112),(R (R Z7004 u44 44) u108 108),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z590 u44 44),(R Z4840 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1659,(R Z5675 u102 102),Z1659,Z1659⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R Z7409 u24 24) u88 88),(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,Z3452⟩,⟨⟨(R u79 Z742 79),Z5010,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1935,Z5844,Z1935,Z1935⟩,⟨Z2897,(R (R Z7561 u24 24) u88 88),Z2897,Z2897⟩,Z3677⟩⟩,⟨⟨⟨Z247,(R Z4056 u84 84),Z247,Z247⟩,⟨Z1247,(R Z5221 u84 84),Z1247,Z1247⟩,⟨Z2172,(R (R Z6876 u44 44) u108 108),Z2172,Z2172⟩,⟨(R u63 Z3125 63),(R (R Z7782 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4661,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R Z5455 u102 102),Z1447,Z1447⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z7034,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z634 15),(R Z4874 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5717 u102 102),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2745 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3521⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5041,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1999 u47 47),Z6728,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u113 Z2952 113),Z7646,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29589 ok29589)
