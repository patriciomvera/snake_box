import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s25244 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 1564827) (lf 131948912050228) (lf 1564827) (lf 1564827)) (node (lf 1053955576127045770) (lf 8560117989505461846028) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8255332435)) (node (node (lf 92918464454791) (lf 702640713149677584) (lf 92918464454791) (lf 92918464454791)) (node (lf 102816082665643) (lf 138554572243056) (lf 102816082665643) (lf 102816082665643)) (node (lf 51133398212635) (lf 14093533244) (lf 51133398212635) (lf 51133398212635)) (lf 70926889558125)) (node (node (lf 1187857) (lf 14630469656) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1004418176765280294) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564549) (lf 8707854109065387671632) (lf 7852564549) (lf 7852564549)) (lf 3178761)) (node (node (lf 18143619751945) (lf 11274715176) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723570810925) (lf 134155384815676) (lf 68723570810925) (lf 68723570810925)) (lf 110016824881924623630630956) (lf 3506497))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 6509830161) (lf 100063611715638) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 93469628776486) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727597867109)) (node (node (lf 5033517067) (lf 102264245534736) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723149) (lf 1004393985495842824) (lf 59927477723149) (lf 59927477723149)) (node (lf 68725987057693) (lf 127556637229126) (lf 68725987057693) (lf 68725987057693)) (lf 141304224653533)) (node (node (lf 7674566190327676371080) (lf 774704902110019612) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737953558569) (lf 1004423674591936554) (lf 35737953558569) (lf 35737953558569)) (lf 16040927463) (lf 3375385)) (node (node (lf 10537361555) (lf 138549740404776) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 1099000918181838922) (lf 565315) (lf 565315)) (lf 1135037413930598572) (lf 3359055))) (node (node (node (lf 13221601413) (lf 107212853674012) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 1135009369001033786) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12470512451469747699730) (lf 108863060230186) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 7986667575)) (node (node (lf 9887652997286160605194) (lf 1134986279257047056) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8781505959233624260750) (lf 14966423564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555735073) (lf 129757136912476) (lf 53332555735073) (lf 53332555735073)) (lf 2105535)) (node (node (lf 12013707411) (lf 102265050841116) (lf 12013707411) (lf 12013707411)) (node (lf 1515702) (lf 13959299135) (lf 1515702) (lf 1515702)) (lf 13282196222757368004648) (lf 3309863)) (node (node (lf 51129505521685) (lf 11543429164) (lf 51129505521685) (lf 51129505521685)) (node (lf 1630279) (lf 101164197019656) (lf 1630279) (lf 1630279)) (lf 16040943791) (lf 3490139))) (node (node (node (lf 11208351879) (lf 119859854639194) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 131955220676686) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613973) (lf 129754318340146) (lf 1613973) (lf 1613973)) (lf 8389615675)) (node (node (lf 1140973579) (lf 426008) (lf 1140973579) (lf 1140973579)) (node (lf 64325255864371) (lf 1004413777510744084) (lf 64325255864371) (lf 64325255864371)) (node (lf 106994141370981130044981282) (lf 1098979471933276216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658034785)) (node (node (lf 10182836931262867980292) (lf 131951865233436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738222026797) (lf 1004417078058942514) (lf 35738222026797) (lf 35738222026797)) (lf 109412288176133265261412394) (lf 3506485)) (node (node (lf 8117288054694580748428) (lf 119858445107246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14027366537) (lf 7305658327697637818380) (lf 14027366537) (lf 14027366537)) (lf 132507192107241) (lf 3178857)))) (node (node (node (node (lf 90119) (lf 3277173) (lf 90119) (lf 90119)) (node (lf 1564815) (lf 704564) (lf 1564815) (lf 1564815)) (node (lf 44535523139655) (lf 101165002326036) (lf 44535523139655) (lf 44535523139655)) (lf 16846332147)) (node (node (lf 11342520453) (lf 756683906530738192) (lf 11342520453) (lf 11342520453)) (node (lf 129205167038635) (lf 119853210615894) (lf 129205167038635) (lf 129205167038635)) (node (lf 104576584825608357357895706) (lf 16375513148) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727329366077)) (node (node (lf 44531361882121) (lf 16912449560) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 1099000915765919782) (lf 135802102669479) (lf 135802102669479)) (lf 16443613413) (lf 3293449)) (node (node (lf 10330320810210796666888) (lf 819747499211669544) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 532543) (lf 1004423676336767044) (lf 532543) (lf 532543)) (lf 13429788193594314358828) (lf 3195205))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 138550679928886) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 107763280150566) (lf 62127843434513) (lf 62127843434513)) (lf 13724936103172250681396)) (node (node (lf 13624254603) (lf 79172890787856) (lf 13624254603) (lf 13624254603)) (node (lf 15906218125) (lf 122604673794056) (lf 15906218125) (lf 15906218125)) (node (lf 16980353243) (lf 120959835799626) (lf 16980353243) (lf 16980353243)) (lf 1153060609606975708)) (node (node (lf 936836693155217544) (lf 8855211860285916020764) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524279136297) (lf 14966734898) (lf 66524279136297) (lf 66524279136297)) (lf 16040911015) (lf 3244315)) (node (node (lf 12550627475) (lf 1135001672419278892) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 1062972121699680338) (lf 1614019) (lf 1614019)) (lf 7584211047) (lf 3211601))) (node (node (node (lf 1006706695) (lf 13087014964) (lf 1006706695) (lf 1006706695)) (node (lf 100616656707719) (lf 786496) (lf 100616656707719) (lf 100616656707719)) (node (lf 1089990970752647314) (lf 129753781469226) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 66528440393833)) (node (node (lf 95117487743115) (lf 85768349646872) (lf 95117487743115) (lf 95117487743115)) (node (lf 92487031319405306755432466) (lf 1004410478438940684) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12987084341976450695200) (lf 134156257230956) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2056383)) (node (node (lf 12013756563) (lf 9297996768450533867548) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 14765514844) (lf 33539064487979) (lf 33539064487979)) (lf 15638257833) (lf 3162411)) (node (node (lf 51129237020685) (lf 11543707692) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027664488512300269574) (lf 111059801817096) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8855513644349823500462) (lf 3342685))) (node (node (node (lf 13356032135) (lf 702640708586242064) (lf 13356032135) (lf 13356032135)) (node (lf 15637749927) (lf 786518) (lf 15637749927) (lf 15637749927)) (node (lf 16443285653) (lf 108863999754296) (lf 16443285653) (lf 16443285653)) (lf 16980599019)) (node (node (lf 5301723143) (lf 100059853537304) (lf 5301723143) (lf 5301723143)) (node (lf 33538930286613) (lf 1062972117538930708) (lf 33538930286613) (lf 33538930286613)) (node (lf 1876163) (lf 9002947957855609290808) (lf 1876163) (lf 1876163)) (lf 8657838145)) (node (node (lf 85771907383428) (lf 85768350122012) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064504349) (lf 1004410481391730744) (lf 33539064504349) (lf 33539064504349)) (lf 15906726059) (lf 3326265)) (node (node (lf 990879889489035404) (lf 138550143057966) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1712265) (lf 9395732492) (lf 1712265) (lf 1712265)) (lf 141303419347153) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 983092) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929432590) (lf 114359142055956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880243)) (node (node (lf 1006739467) (lf 837748699420852240) (lf 1006739467) (lf 1006739467)) (node (lf 1053944579064430763) (lf 122605479125012) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8191345281055680184474) (lf 115461874925636) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 114852675792889672658288700)) (node (node (lf 10035389081661512728584) (lf 8053850136) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925158) (lf 105014769451050) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876165) (lf 3326221)) (node (node (lf 1946378259) (lf 92367030321192) (lf 1946378259) (lf 1946378259)) (node (lf 1564859) (lf 1004417079401119814) (lf 1564859) (lf 1564859)) (lf 139104396091621) (lf 3342661))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 11544100996) (lf 1080966172667019322) (lf 11544100996) (lf 11544100996)) (node (lf 16174948559) (lf 120957419880486) (lf 16174948559) (lf 16174948559)) (lf 16980549875)) (node (node (lf 13624369291) (lf 119856431841296) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 1004417075240370184) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138553297944732) (lf 120960238452816) (lf 138553297944732) (lf 138553297944732)) (lf 1056887)) (node (node (lf 3422724115) (lf 95667980976156) (lf 3422724115) (lf 3422724115)) (node (lf 31339638497305) (lf 516156) (lf 31339638497305) (lf 31339638497305)) (lf 9076870068535266164902) (lf 3359007)) (node (node (lf 14698373275) (lf 837764095133827116) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 76974940848136) (lf 1613893) (lf 1613893)) (lf 7449960495) (lf 3342675))) (node (node (node (lf 2617368583) (lf 548928) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531660455) (lf 131948912312384) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1728661) (lf 8117504234619358806058) (lf 1728661) (lf 1728661)) (lf 66528306077753)) (node (node (lf 95118293082253) (lf 11274616856) (lf 95118293082253) (lf 95118293082253)) (node (lf 133603213598867) (lf 9932627988) (lf 133603213598867) (lf 133603213598867)) (node (lf 876645) (lf 8117504239017405317170) (lf 876645) (lf 876645)) (lf 1958079)) (node (node (lf 1220629) (lf 85768349941788) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 15838576703) (lf 102816351084699) (lf 102816351084699)) (lf 1925227) (lf 3440943)) (node (node (lf 85837127663781805736280084) (lf 95663954493486) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13893165191) (lf 127552476479496) (lf 13893165191) (lf 13893165191)) (lf 62129856913489) (lf 3440993))) (node (node (node (lf 22541129293831) (lf 9663873040) (lf 22541129293831) (lf 22541129293831)) (node (lf 15637749897) (lf 14630518874) (lf 15637749897) (lf 15637749897)) (node (lf 12618104422856248672326) (lf 120958627840056) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16846315707)) (node (node (lf 11745239183) (lf 1135009369000722456) (lf 11745239183) (lf 11745239183)) (node (lf 11363464596172608782356) (lf 14966636582) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1990851) (lf 909835981346619452) (lf 1990851) (lf 1990851)) (lf 3187075)) (node (node (lf 5838675991) (lf 774711498374479912) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 1004423675531460664) (lf 68723570860061) (lf 68723570860061)) (lf 16846250155) (lf 3506491)) (node (node (lf 86441664369572614215221262) (lf 1135007169977434164) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979639883) (lf 115458116829196) (lf 58829979639883) (lf 58829979639883)) (lf 1153054011731837136) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 2214797329) (lf 131948912312372) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092566125297862) (lf 134150351650836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9224480056519836713138)) (node (node (lf 2885804043) (lf 79171280076816) (lf 2885804043) (lf 2885804043)) (node (lf 1417261) (lf 122609103093823) (lf 1417261) (lf 1417261)) (node (lf 1810525) (lf 134153572876356) (lf 1810525) (lf 1810525)) (lf 139105067245789)) (node (node (lf 88520417976457) (lf 7600815248872875294748) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 1004411579963850794) (lf 1515577) (lf 1515577)) (lf 7047274567) (lf 3178773)) (node (node (lf 3959644179) (lf 119858042454056) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705601592) (lf 1099000917913403462) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1135039063399416036) (lf 3293511))) (node (node (node (lf 10000343173) (lf 13087211544) (lf 10000343173) (lf 10000343173)) (node (lf 15302230148) (lf 12483035194) (lf 15302230148) (lf 15302230148)) (node (lf 1728595) (lf 891803990382575654) (lf 1728595) (lf 1728595)) (lf 8121147507)) (node (node (lf 15944059559947) (lf 138548129792016) (lf 15944059559947) (lf 15944059559947)) (node (lf 855780147877691534) (lf 1099000913752653832) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 778327) (lf 127557442535506) (lf 778327) (lf 778327)) (lf 2105595)) (node (node (lf 5570256915) (lf 85768349843484) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023577) (lf 13154902084) (lf 66524816023577) (lf 66524816023577)) (lf 66528037642341) (lf 3522847)) (node (node (lf 33537051025429) (lf 927836086473326636) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459221259480481796) (lf 91268592222216) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16175194343) (lf 3490135))) (node (node (node (lf 9597689991) (lf 1597560) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 1135039055815114816) (lf 1384489) (lf 1384489)) (node (lf 1810629) (lf 108863597101106) (lf 1810629) (lf 1810629)) (lf 13872528070710125199416)) (node (node (lf 774704907479523466) (lf 11543085080) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 133053390676114) (lf 1004403881905946644) (lf 133053390676114) (lf 133053390676114)) (node (lf 843843) (lf 936849882932019256) (lf 843843) (lf 843843)) (lf 8658067569)) (node (node (lf 83417800140907063963435012) (lf 113260167282716) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004372998078618) (lf 16376389748) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7315742763) (lf 3162419)) (node (node (lf 88521223348365) (lf 837765194645454894) (lf 88521223348365) (lf 88521223348365)) (node (lf 1712327) (lf 891787497708158984) (lf 1712327) (lf 1712327)) (lf 111225898279995991999184976) (lf 3539297))) (node (node (node (lf 9739988966106397196292) (lf 702640710196887568) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747488267) (lf 16107044960) (lf 32438747488267) (lf 32438747488267)) (node (lf 51133398278219) (lf 13153894460) (lf 51133398278219) (lf 51133398278219)) (lf 2072701)) (node (node (lf 11745222791) (lf 8053587992) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1004410480183771174) (lf 1499191) (lf 1499191)) (node (lf 7852597349) (lf 9003056050843736145988) (lf 7852597349) (lf 7852597349)) (lf 3285391)) (node (node (lf 12282159251) (lf 95668786282536) (lf 12282159251) (lf 12282159251)) (node (lf 35738221912093) (lf 122608834625596) (lf 35738221912093) (lf 35738221912093)) (lf 62129722712109) (lf 3375425)) (node (node (lf 1564833) (lf 1135009369000722484) (lf 1564833) (lf 1564833)) (node (lf 12175328519691862294538) (lf 134149814779916) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7986913395) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3506545) (lf 90117) (lf 90117)) (node (lf 1826971) (lf 8053588020) (lf 1826971) (lf 1826971)) (node (lf 1053962173196812426) (lf 91269397528596) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8255332403)) (node (node (lf 9731907719) (lf 702640714760290320) (lf 9731907719) (lf 9731907719)) (node (lf 96218878664843) (lf 16912449656) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033349713947) (lf 14764703804) (lf 50033349713947) (lf 50033349713947)) (lf 70926889558109)) (node (node (lf 9346855575561) (lf 786456) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 1004423674323501094) (lf 101717107957927) (lf 101717107957927)) (node (lf 15906709733) (lf 9003002014245277368400) (lf 15906709733) (lf 15906709733)) (lf 3211529)) (node (node (lf 31338296188949) (lf 92365419610152) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723570810909) (lf 1004411581708681284) (lf 68723570810909) (lf 68723570810909)) (lf 13429734148749317144620) (lf 3522881))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 6510092321) (lf 113261912113206) (lf 6510092321) (lf 6510092321)) (node (lf 1712209) (lf 97867675353126) (lf 1712209) (lf 1712209)) (lf 68727597867061)) (node (node (lf 9597722763) (lf 8855274904083629555728) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 14966390792) (lf 11611234445) (lf 11611234445)) (node (lf 1567305453124927516) (lf 129755660517446) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 139104664527069)) (node (node (lf 936828446616682632) (lf 94568469331996) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953558553) (lf 1062972119015325738) (lf 35737953558553) (lf 35737953558553)) (lf 16577798375) (lf 3424537)) (node (node (lf 10537361547) (lf 837764092583641132) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 1004418179583852624) (lf 581699) (lf 581699)) (lf 1135039063399366828) (lf 3457359))) (node (node (node (lf 1220741) (lf 1134999473395925027) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 13825065024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12470512453668770955282) (lf 114360618450986) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16577880247)) (node (node (lf 9887652997285959254020) (lf 85765396856856) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 1004400582834143244) (lf 1466419) (lf 1466419)) (node (lf 70925010313249) (lf 134155183489116) (lf 70925010313249) (lf 70925010313249)) (lf 2056439)) (node (node (lf 14161191059) (lf 7600896313666168111132) (lf 14161191059) (lf 14161191059)) (node (lf 12416630952) (lf 14966980688) (lf 12416630952) (lf 12416630952)) (lf 13282196226605860044840) (lf 3326247)) (node (node (lf 33537319477261) (lf 119858310889516) (lf 33537319477261) (lf 33537319477261)) (node (lf 56630687948871) (lf 9127297032) (lf 56630687948871) (lf 56630687948871)) (lf 16040911055) (lf 3539291))) (node (node (node (lf 13355835527) (lf 13087211616) (lf 13355835527) (lf 13355835527)) (node (lf 1333122668064743462) (lf 13825409102) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 2007189) (lf 134152364916786) (lf 2007189) (lf 2007189)) (lf 8255266907)) (node (node (lf 3154255887) (lf 131948911951896) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834773) (lf 1004417076045676564) (lf 33538661834773) (lf 33538661834773)) (node (lf 1892581) (lf 8117477220718175928376) (lf 1892581) (lf 1892581)) (lf 8658034753)) (node (node (lf 10182836931263069331460) (lf 10469965852) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35738222026781) (lf 1062972119552196658) (lf 35738222026781) (lf 35738222026781)) (lf 16040960235) (lf 3424567)) (node (node (lf 990879889489084564) (lf 11677728814) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1908933) (lf 93467883945996) (lf 1908933) (lf 1908933)) (lf 132507192107217) (lf 3211625)))) (node (node (node (node (lf 155655) (lf 3309941) (lf 155655) (lf 155655)) (node (lf 1826959) (lf 14630469684) (lf 1826959) (lf 1826959)) (node (lf 61028197556295) (lf 9932603412) (lf 61028197556295) (lf 61028197556295)) (lf 16443662547)) (node (node (lf 11342585993) (lf 92368640737296) (lf 11342585993) (lf 11342585993)) (node (lf 129204227498123) (lf 131948912312406) (lf 129204227498123) (lf 129204227498123)) (node (lf 138003542139083) (lf 108864805060676) (lf 138003542139083) (lf 138003542139083)) (lf 68727329235005)) (node (node (lf 44532435656717) (lf 113256140750872) (lf 44532435656717) (lf 44532435656717)) (node (lf 100617327796375) (lf 12819185706) (lf 100617327796375) (lf 100617327796375)) (lf 15906676933) (lf 3326217)) (node (node (lf 10330428900450345598996) (lf 11274813480) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516155) (lf 1062972120760156228) (lf 516155) (lf 516155)) (lf 139104396091627) (lf 3227973))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 12482773050) (lf 417827) (lf 417827)) (node (lf 62128917192721) (lf 108862791794726) (lf 62128917192721) (lf 62128917192721)) (lf 13724918087124272316468)) (node (node (lf 11476787339) (lf 1134986279256588304) (lf 11476787339) (lf 11476787339)) (node (lf 129753983303820) (lf 1004410478170505224) (lf 129753983303820) (lf 129753983303820)) (node (lf 14832853149) (lf 129755928952906) (lf 14832853149) (lf 14832853149)) (lf 1153060609606910172)) (node (node (lf 1204243) (lf 9297933718055750565916) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 12348547128) (lf 66524279136281) (lf 66524279136281)) (lf 16577781959) (lf 3391773)) (node (node (lf 14698111123) (lf 837764092986343468) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 1099000918718709842) (lf 1630403) (lf 1630403)) (lf 7584211023) (lf 3244369))) (node (node (node (lf 1543577607) (lf 138546787147828) (lf 1543577607) (lf 1543577607)) (node (lf 127005875314855) (lf 16107044928) (lf 127005875314855) (lf 127005875314855)) (node (lf 1810643) (lf 134151828045866) (lf 1810643) (lf 1810643)) (lf 66528440393785)) (node (node (lf 95118293049483) (lf 92362466721816) (lf 95118293049483) (lf 95118293049483)) (node (lf 102816619585683) (lf 1004418175020449804) (lf 102816619585683) (lf 102816619585683)) (node (lf 106390194929471084095471648) (lf 828760191998033970) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 2023663)) (node (node (lf 14161240211) (lf 10469507100) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232299) (lf 14967079004) (lf 67624059232299) (lf 67624059232299)) (lf 16175145189) (lf 3244331)) (node (node (lf 51131384569877) (lf 138550008840236) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736546106338197510) (lf 114358336749576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1974385) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 756683904919994384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 16107044950) (lf 101716168335497) (lf 101716168335497)) (node (lf 1098999269451923604) (lf 111063023042616) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 16980599003)) (node (node (lf 5301985295) (lf 100063611633688) (lf 5301985295) (lf 5301985295)) (node (lf 64325524332597) (lf 1099000914557960212) (lf 64325524332597) (lf 64325524332597)) (node (lf 1925351) (lf 8560280143281303289912) (lf 1925351) (lf 1925351)) (lf 17249050865)) (node (node (lf 1677910035) (lf 1080949679992864796) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860085) (lf 1004411580903374904) (lf 68723570860085) (lf 68723570860085)) (lf 16040943819) (lf 3359035)) (node (node (lf 270351) (lf 100059853537332) (lf 270351) (lf 270351)) (node (lf 1908873) (lf 107761535320076) (lf 1908873) (lf 1908873)) (lf 9445818464107210014928) (lf 3391851)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 2214830097) (lf 16912449588) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644899552838074382) (lf 120956211920916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16846315731)) (node (node (lf 1812045835) (lf 79169132593168) (lf 1812045835) (lf 1812045835)) (node (lf 1053937981860438154) (lf 122606687084582) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 9224371956933029675162) (lf 120959433146436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672121417788)) (node (node (lf 79724190736521) (lf 131949449314328) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 122606955495466) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892455) (lf 3375377)) (node (node (lf 1946378251) (lf 1134999473396121640) (lf 1946378251) (lf 1946378251)) (node (lf 1564855) (lf 1004418178912763974) (lf 1564855) (lf 1564855)) (lf 132507057823917) (lf 3162439))) (node (node (node (lf 4630618117) (lf 13086654488) (lf 4630618117) (lf 4630618117)) (node (lf 15302230184) (lf 1135009369000771642) (lf 15302230184) (lf 15302230184)) (node (lf 14027448465) (lf 127554489745446) (lf 14027448465) (lf 14027448465)) (lf 16980549861)) (node (node (lf 13624500363) (lf 9664462864) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 1004418174752014344) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1826911) (lf 127557308317776) (lf 1826911) (lf 1826911)) (lf 1007735)) (node (node (lf 5570207763) (lf 837755296490618908) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 1564732) (lf 66524279119897) (lf 66524279119897)) (lf 1908841) (lf 3408159)) (node (node (lf 8043618171440365453450) (lf 8855274919476792344620) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 178127595151426) (lf 6789032397843495747592) (lf 178127595151426) (lf 178127595151426)) (lf 7449731119) (lf 3359063))) (node (node (node (lf 4764852231) (lf 1597504) (lf 4764852231) (lf 4764852231)) (node (lf 1035923583082487942) (lf 8053850176) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16443482323) (lf 101167015591986) (lf 16443482323) (lf 16443482323)) (lf 13872528070710259515448)) (node (node (lf 95118293049477) (lf 92367030124568) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266796662930) (lf 12819005460) (lf 102266796662930) (lf 102266796662930)) (node (lf 942181) (lf 9002947954557074407474) (lf 942181) (lf 942181)) (lf 1827007)) (node (node (lf 29138736029715) (lf 1080949679992602652) (lf 29138736029715) (lf 29138736029715)) (node (lf 138001260109979) (lf 15839256684) (lf 138001260109979) (lf 138001260109979)) (lf 7449976939) (lf 3457327)) (node (node (lf 85837127663781805736280076) (lf 1135002771930906670) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15503777927) (lf 129751499767816) (lf 15503777927) (lf 15503777927)) (lf 70926084186217) (lf 3473761))) (node (node (node (lf 22541666164743) (lf 79171279847440) (lf 22541666164743) (lf 22541666164743)) (node (lf 1044936279962468488) (lf 131956025983066) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12618104422856248672278) (lf 127555697705016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846250203)) (node (node (lf 13892722831) (lf 524312) (lf 13892722831) (lf 13892722831)) (node (lf 93091568025198314593337364) (lf 1004400584578973734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089999768121016514) (lf 990906273405468732) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3195139)) (node (node (lf 3691175955) (lf 774711499179786280) (lf 3691175955) (lf 3691175955)) (node (lf 35738221977645) (lf 1062972119954849848) (lf 35738221977645) (lf 35738221977645)) (lf 15772246187) (lf 3522875)) (node (node (lf 1319067) (lf 12482723892) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 120955675049996) (lf 50033081278475) (lf 50033081278475)) (lf 1153054011731804368) (lf 3309933)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 4362346521) (lf 138546787385396) (lf 4362346521) (lf 4362346521)) (node (lf 8191291231262545068174) (lf 828743699323617300) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2007157)) (node (node (lf 5033287691) (lf 1080943082922737680) (lf 5033287691) (lf 5033287691)) (node (lf 33538124898317) (lf 122609505796159) (lf 33538124898317) (lf 33538124898317)) (node (lf 68725987057755) (lf 114362497499206) (lf 68725987057755) (lf 68725987057755)) (lf 139105067180253)) (node (node (lf 114909770817677) (lf 756690505747988508) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953558581) (lf 1004413778987139114) (lf 35737953558581) (lf 35737953558581)) (lf 7047274535) (lf 3277077)) (node (node (lf 6107127819) (lf 11275075624) (lf 6107127819) (lf 6107127819)) (node (lf 96718788228421268288241696) (lf 1004417079669555274) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9298240007368016167084) (lf 3342663))) (node (node (node (lf 1122437) (lf 138551552344088) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 131953878499386) (lf 1368103) (lf 1368103)) (node (lf 50033618214931) (lf 101166478721066) (lf 50033618214931) (lf 50033618214931)) (lf 8121147479)) (node (node (lf 24740957921293) (lf 8043708236831480463376) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 1004384090159480844) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778319) (lf 129756465823826) (lf 778319) (lf 778319)) (lf 2105591)) (node (node (lf 5570453523) (lf 1080949679992504348) (lf 5570453523) (lf 5570453523)) (node (lf 66524279021593) (lf 14966882372) (lf 66524279021593) (lf 66524279021593)) (lf 66528037642281) (lf 3162407)) (node (node (lf 51129237069845) (lf 94564442964012) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459221259480481796) (lf 747672308961034248) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16175194319) (lf 3539287))) (node (node (node (lf 10134560903) (lf 16912449571) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174537) (lf 13825130574) (lf 31338833174537) (lf 31338833174537)) (node (lf 2007261) (lf 114361155321906) (lf 2007261) (lf 2007261)) (lf 8389615731)) (node (node (lf 774704907278172292) (lf 11677319192) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1089973376620322962) (lf 122605479100436) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 843811) (lf 990893079265771576) (lf 843811) (lf 843811)) (lf 8658067553)) (node (node (lf 10182728842672787832836) (lf 10469687324) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126004372998013082) (lf 122607492366386) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7449960523) (lf 3227955)) (node (node (lf 121506840682637) (lf 11677466670) (lf 121506840682637) (lf 121506840682637)) (node (lf 1908935) (lf 8117504215927661133832) (lf 1908935) (lf 1908935)) (lf 13577380161132323242088) (lf 3162467))) (node (node (node (lf 9740061023700435124228) (lf 6862891436130552741904) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827026554891) (lf 983136) (lf 58827026554891) (lf 58827026554891)) (node (lf 67626206978131) (lf 13288128572) (lf 67626206978131) (lf 67626206978131)) (lf 68727732084845)) (node (node (lf 13892706439) (lf 138546787123224) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 1004411579695415334) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047258181) (lf 9003074065242245660740) (lf 7047258181) (lf 7047258181)) (lf 3293443)) (node (node (lf 12282159239) (lf 7600842277067709333544) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311917) (lf 122609103093820) (lf 68723839311917) (lf 68723839311917)) (lf 68726792478765) (lf 3408193)) (node (node (lf 1826977) (lf 524340) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 828739301277106188) (lf 129207314800843) (lf 129207314800843)) (lf 8255348851) (lf 3375473))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 155653) (lf 155653)) (node (lf 1237135) (lf 138546787123252) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 93468420816916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7718199347)) (node (node (lf 11342520455) (lf 9297861653864642740240) (lf 11342520455) (lf 11342520455)) (node (lf 129204361732267) (lf 113256140816462) (lf 129204361732267) (lf 129204361732267)) (node (lf 67626072694811) (lf 15570108476) (lf 67626072694811) (lf 67626072694811)) (lf 70926889492573)) (node (node (lf 44531361898505) (lf 16107044888) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957911) (lf 1044957720237375526) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443580645) (lf 9003074085033454960744) (lf 16443580645) (lf 16443580645)) (lf 3227913)) (node (node (lf 31337759285257) (lf 1134999473396023336) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570745373) (lf 1004417079266902084) (lf 68723570745373) (lf 68723570745373)) (lf 13429788193594314407980) (lf 3547567))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 10805813393) (lf 12214599734) (lf 10805813393) (lf 10805813393)) (node (lf 62128917192783) (lf 101166210285606) (lf 62128917192783) (lf 62128917192783)) (lf 13724936103172250681444)) (node (node (lf 10403029131) (lf 9664200720) (lf 10403029131) (lf 10403029131)) (node (lf 15906218155) (lf 1004403881100640264) (lf 15906218155) (lf 15906218155)) (node (lf 1567320846287716380) (lf 134153707094086) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 9445872513900345131228)) (node (node (lf 936836693155233932) (lf 7600833263271384809500) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524816023607) (lf 1099000916034355242) (lf 66524816023607) (lf 66524816023607)) (lf 15638257831) (lf 3490073)) (node (node (lf 12550643867) (lf 94562295382060) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 1099000918584492112) (lf 614467) (lf 614467)) (lf 1957999) (lf 3490127))) (node (node (node (lf 1613957) (lf 1597492) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 704576) (lf 100617059377319) (lf 100617059377319)) (node (lf 16309248211) (lf 120957688315946) (lf 16309248211) (lf 16309248211)) (lf 16577781943)) (node (node (lf 9887652997286160605188) (lf 85766202163224) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 32439284441139) (lf 1004403881369075724) (lf 32439284441139) (lf 32439284441139)) (node (lf 12987084341976450695248) (lf 129757942218856) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 2056431)) (node (node (lf 12013723795) (lf 837755299040804892) (lf 12013723795) (lf 12013723795)) (node (lf 1515688) (lf 14094426194) (lf 1515688) (lf 1515688)) (lf 13282196226605860028456) (lf 3375401)) (node (node (lf 51129505521677) (lf 11543511084) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834057990151) (lf 107761266884616) (lf 47834057990151) (lf 47834057990151)) (lf 16040911023) (lf 3178845))) (node (node (node (lf 11208417415) (lf 138551552344160) (lf 11208417415) (lf 11208417415)) (node (lf 12416524455) (lf 138552290541646) (lf 12416524455) (lf 12416524455)) (node (lf 14832672917) (lf 12348522552) (lf 14832672917) (lf 14832672917)) (lf 8255135803)) (node (node (lf 5301739535) (lf 8053489688) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299827) (lf 1004418175557320724) (lf 64325524299827) (lf 64325524299827)) (node (lf 1925349) (lf 8560199078488010473528) (lf 1925349) (lf 1925349)) (lf 8657969249)) (node (node (lf 10537312403) (lf 138548935098396) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311931) (lf 1099000916571226162) (lf 68723839311931) (lf 68723839311931)) (lf 16846266603) (lf 3506487)) (node (node (lf 990879889489084556) (lf 131953073193006) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613961) (lf 97865930522636) (lf 1613961) (lf 1613961)) (lf 141303419347177) (lf 3228009)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 8191210140627507527822) (lf 786484) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 43435743043599) (lf 107762072190996) (lf 43435743043599) (lf 43435743043599)) (lf 16443662515)) (node (node (lf 756683911430455428) (lf 94567664025616) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167022219) (lf 119854821277786) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410684874907) (lf 111063828348996) (lf 120410684874907) (lf 120410684874907)) (lf 68726792364093)) (node (node (lf 44532435656713) (lf 6443155480) (lf 44532435656713) (lf 44532435656713)) (node (lf 135801968418983) (lf 14966669354) (lf 135801968418983) (lf 135801968418983)) (lf 1941733) (lf 3178765)) (node (node (lf 10330428896601853558792) (lf 927833887450071080) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516151) (lf 1099000917779185732) (lf 516151) (lf 516151)) (lf 132507057873069) (lf 3260741))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 11611218053) (lf 927843783054721082) (lf 11611218053) (lf 11611218053)) (node (lf 1513271052884099088) (lf 114360350015526) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 13724936101522781798452)) (node (node (lf 13624270987) (lf 113259361976336) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 1004411577682149384) (lf 1433647) (lf 1433647)) (node (lf 139103053766813) (lf 134153975529546) (lf 139103053766813) (lf 139103053766813)) (lf 1139548161054703836)) (node (node (lf 1543675923) (lf 783712100559470620) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542169) (lf 12819300408) (lf 35737953542169) (lf 35737953542169)) (lf 16577781927) (lf 3490077)) (node (node (lf 12550627467) (lf 102266124582956) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 1099000919389798492) (lf 1663171) (lf 1663171)) (lf 7584210991) (lf 3162451))) (node (node (node (lf 2617319431) (lf 138551552344116) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 983104) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728709) (lf 8560118005998136262698) (lf 1728709) (lf 1728709)) (lf 70926621122665)) (node (node (lf 86321394720901) (lf 819747494782369816) (lf 86321394720901) (lf 86321394720901)) (node (lf 133603213631667) (lf 1099000914021089292) (lf 133603213631667) (lf 133603213631667)) (node (lf 12987084341976450596896) (lf 7674674294856513683506) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 2023647)) (node (node (lf 14161436819) (lf 927827290380304412) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 15570108479) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16175145129) (lf 3309867)) (node (node (lf 51131384569869) (lf 95661807009838) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504384708614) (lf 115457848393736) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 62129856946281) (lf 3375457))) (node (node (node (lf 1122313) (lf 79168327057424) (lf 1122313) (lf 1122313)) (node (lf 12416524425) (lf 983126) (lf 12416524425) (lf 12416524425)) (node (lf 65426781003847) (lf 114361557975096) (lf 65426781003847) (lf 65426781003847)) (lf 16980598971)) (node (node (lf 9731956875) (lf 102258876825624) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 1004396186532397094) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990887) (lf 8707854095871248138296) (lf 1990887) (lf 1990887)) (lf 17249042672)) (node (node (lf 1677910023) (lf 85769960816668) (lf 1677910023) (lf 1677910023)) (node (lf 33539064438813) (lf 1004413779926663224) (lf 33539064438813) (lf 33539064438813)) (lf 16040943787) (lf 3391803)) (node (node (lf 221207) (lf 12214255668) (lf 221207) (lf 221207)) (node (lf 1044949476048404616) (lf 108861046964236) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1153054011731837160) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 4362346525) (lf 113256140750900) (lf 4362346525) (lf 4362346525)) (node (lf 114912858300615) (lf 127553281785876) (lf 114912858300615) (lf 114912858300615)) (lf 16846315699)) (node (node (lf 2885787659) (lf 9664102416) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578930204810) (lf 1826879) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 9224371956933029609626) (lf 127556503011396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 114852675792886373586534460)) (node (node (lf 114908697059469) (lf 756690502795198492) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651826838) (lf 882810541734133802) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449944167) (lf 3457297)) (node (node (lf 3959660571) (lf 113260972589096) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 1004423676470984774) (lf 1564847) (lf 1564847)) (lf 139104396091565) (lf 3211591))) (node (node (node (lf 4630683653) (lf 1597464) (lf 4630683653) (lf 4630683653)) (node (lf 125355869667460) (lf 113262180548666) (lf 125355869667460) (lf 125355869667460)) (node (lf 16174948497) (lf 129753513033766) (lf 16174948497) (lf 16174948497)) (lf 138554908754148)) (node (node (lf 7453250302387237781643) (lf 131951059927056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 1004423672310235144) (lf 96218744414351) (lf 96218744414351)) (node (lf 794719) (lf 129756331606096) (lf 794719) (lf 794719)) (lf 974959)) (node (node (lf 5570224147) (lf 85766202359836) (lf 5570224147) (lf 5570224147)) (node (lf 35737953443865) (lf 1826876) (lf 35737953443865) (lf 35737953443865)) (lf 66528037642343) (lf 3440927)) (node (node (lf 1286173) (lf 9297996777246626889772) (lf 1286173) (lf 1286173)) (node (lf 178125514752004) (lf 81372987424776) (lf 178125514752004) (lf 178125514752004)) (lf 110620845065368920025317422) (lf 3424599))) (node (node (node (lf 4764917767) (lf 1597526) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981128999046) (lf 138546787385408) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14161584277) (lf 11945869362) (lf 14161584277) (lf 14161584277)) (lf 13872496543863466164280)) (node (node (lf 702640716170477700) (lf 1134999473395925016) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133053390700723) (lf 14966489108) (lf 133053390700723) (lf 133053390700723)) (node (lf 876647) (lf 882806686598266936) (lf 876647) (lf 876647)) (lf 9445859000902036996286)) (node (node (lf 29139004497941) (lf 85769960554524) (lf 29139004497941) (lf 29139004497941)) (node (lf 855786745484361882) (lf 15839518828) (lf 855786745484361882) (lf 855786745484361882)) (lf 8255283307) (lf 3506479)) (node (node (lf 86322065875085) (lf 837765192497971246) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035941177349128326) (lf 134149546344456) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129722695761) (lf 3490145))) (node (node (node (lf 13745036271621) (lf 79172890460176) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400875) (lf 14630715482) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248573974) (lf 129754720993336) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16846250171)) (node (node (lf 11745222795) (lf 6442975256) (lf 11745222795) (lf 11745222795)) (node (lf 11363716797751741530132) (lf 1004403883113906214) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1876069) (lf 1098992666072973372) (lf 1876069) (lf 1876069)) (lf 3219847)) (node (node (lf 5838659603) (lf 94569274638376) (lf 5838659603) (lf 5838659603)) (node (lf 35738221977629) (lf 1099000916973879352) (lf 35738221977629) (lf 35738221977629)) (lf 9224444023324234301610) (lf 3326269)) (node (node (lf 1319063) (lf 102261024309300) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 127552744914956) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1153054011597586640) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 6509830169) (lf 1135039055815114804) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092566125297806) (lf 8560117993903508357140) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727597867123)) (node (node (lf 2885902347) (lf 1134986279256490000) (lf 2885902347) (lf 2885902347)) (node (lf 59927477723179) (lf 1004379691844468744) (lf 59927477723179) (lf 59927477723179)) (node (lf 53332555816989) (lf 115462009143366) (lf 53332555816989) (lf 53332555816989)) (lf 141304224719085)) (node (node (lf 114909770817673) (lf 774704901304713244) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772813337) (lf 945860936517435434) (lf 31339772813337) (lf 31339772813337)) (lf 7449927751) (lf 3293461)) (node (node (lf 6107389979) (lf 131952670539816) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601568) (lf 1004418179181199434) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1080994218402152620) (lf 3162443))) (node (node (node (lf 10000375941) (lf 107212853116956) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 138550948364346) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470512453668972421186) (lf 11408998442) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 8121147447)) (node (node (lf 9887580933094851559428) (lf 1134986279256768528) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 1004393985764278284) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827035) (lf 134154512400466) (lf 1827035) (lf 1827035)) (lf 2105583)) (node (node (lf 10134659219) (lf 1134992876326256668) (lf 10134659219) (lf 10134659219)) (node (lf 94300641405253634983526424) (lf 14966898758) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 13282196226605860044900) (lf 3211559)) (node (node (lf 33537051025421) (lf 1135001672419377196) (lf 33537051025421) (lf 33537051025421)) (node (lf 1876165) (lf 93467615510536) (lf 1876165) (lf 1876165)) (lf 16175194287) (lf 3359067))) (node (node (node (lf 11208302727) (lf 1080977167783411747) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999399) (lf 119860592590926) (lf 57728185999399) (lf 57728185999399)) (node (lf 1810581) (lf 120958225186866) (lf 1810581) (lf 1810581)) (lf 8389615723)) (node (node (lf 774704907479523460) (lf 100059182432280) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538930286643) (lf 1004410478975811604) (lf 33538930286643) (lf 33538930286643)) (node (lf 942187) (lf 1044936275599523896) (lf 942187) (lf 942187)) (lf 8658067521)) (node (node (lf 10182836931263069331474) (lf 119857237147676) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9224227823600260169882) (lf 1004410480989077554) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8255266891) (lf 3391797)) (node (node (lf 121506572181645) (lf 113261375242286) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630345) (lf 81373255860236) (lf 1630345) (lf 1630345)) (lf 13577380161132323242064) (lf 3195235))) (node (node (node (lf 9740061028098481635332) (lf 702640711002193936) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 90068884478223274941366282) (lf 16912449632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133398278171) (lf 13556596796) (lf 51133398278171) (lf 51133398278171)) (lf 68727732084797)) (node (node (lf 13892968591) (lf 13825064984) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855654) (lf 1004413778718703654) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852630117) (lf 8117513262709334491216) (lf 7852630117) (lf 7852630117)) (lf 3326211)) (node (node (lf 13745439023113) (lf 819747494782468136) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311901) (lf 122609640030268) (lf 68723839311901) (lf 68723839311901)) (lf 68727060930605) (lf 3440961)) (node (node (lf 1269911) (lf 5771886644) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 7305739392490930634764) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7852679251) (lf 3441009))))) (node (node (node (node (node (lf 548869) (lf 3178869) (lf 548869) (lf 548869)) (node (lf 1826967) (lf 13825065012) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 97866467393556) (lf 1695823) (lf 1695823)) (lf 16577896691)) (node (node (lf 92918464454789) (lf 756683905725431824) (lf 92918464454789) (lf 92918464454789)) (node (lf 102815948431499) (lf 981897974907617358) (lf 102815948431499) (lf 102815948431499)) (node (lf 104576584825608357357961242) (lf 15838576700) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727329366109)) (node (node (lf 18143082815497) (lf 983064) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669491) (lf 1062972118746890278) (lf 135802102669491) (lf 135802102669491)) (lf 1908965) (lf 3260681)) (node (node (lf 31338296188937) (lf 819747495453573160) (lf 31338296188937) (lf 31338296188937)) (node (lf 95509714816837451367415836) (lf 1004418178778546244) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 13429788191944845590572) (lf 3178821))) (node (node (node (lf 873778601320824964) (lf 3359103) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 319523) (lf 12214796342) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 11140562982) (lf 53331750412305) (lf 53331750412305)) (lf 112434676557187077582389300)) (node (node (lf 11476770955) (lf 79171280175120) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 105012487749640) (lf 130303739125901) (lf 130303739125901)) (node (lf 1567320846489067548) (lf 114362765934666) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 1153060609606975724)) (node (node (lf 936836693155233928) (lf 774704904257503260) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339772715033) (lf 12819251250) (lf 31339772715033) (lf 31339772715033)) (lf 16040911047) (lf 3522841)) (node (node (lf 14698127515) (lf 11543150636) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 1004423677276291154) (lf 680003) (lf 680003)) (lf 7584211051) (lf 3539279))) (node (node (node (lf 1105927) (lf 119859854393396) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 14630469696) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698569875) (lf 127554758180906) (lf 14698569875) (lf 14698569875)) (lf 135805928259766)) (node (node (lf 86321394720907) (lf 10469212184) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031301390908245950482) (lf 122604942229516) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12986944728738600452128) (lf 134155988795496) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 2056415)) (node (node (lf 14161207443) (lf 8855274910680699322396) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 14966997074) (lf 1531963) (lf 1531963)) (lf 16175145191) (lf 3506473)) (node (node (lf 33537050976269) (lf 131952938975276) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854511682) (lf 108860778528776) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16040714415) (lf 3277149))) (node (node (node (lf 13355901063) (lf 138551552344184) (lf 13355901063) (lf 13355901063)) (node (lf 11342766217) (lf 14630469718) (lf 11342766217) (lf 11342766217)) (node (lf 16443482261) (lf 107764488110136) (lf 16443482261) (lf 16443482261)) (lf 16980599027)) (node (node (lf 5301723147) (lf 138546787024920) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412501) (lf 1004423673115541524) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990885) (lf 8117504242315940200504) (lf 1990885) (lf 1990885)) (lf 8657969217)) (node (node (lf 10537312389) (lf 927827290917290012) (lf 10537312389) (lf 10537312389)) (node (lf 33539064504365) (lf 105015708975160) (lf 33539064504365) (lf 33539064504365)) (lf 15906726091) (lf 3522871)) (node (node (lf 990878240020267148) (lf 11677925422) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1908945) (lf 101164465455116) (lf 1908945) (lf 1908945)) (lf 132507057856721) (lf 3309929)))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (node (lf 1318945) (lf 16107044916) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929465358) (lf 108861583835156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577880275)) (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (node (lf 837765199746654346) (lf 131949449314400) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 9224371956933029675210) (lf 114362363281476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 114852675792889672658419772)) (node (node (lf 10035389081661512728588) (lf 119854821228568) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7010591510958326464662) (lf 1004403883382341674) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2007269) (lf 3244301)) (node (node (lf 10330428900450345598984) (lf 92365419708456) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516143) (lf 1004413780866187334) (lf 516143) (lf 516143)) (lf 139104127639725) (lf 3293509))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 15369347241) (lf 102261024358458) (lf 15369347241) (lf 15369347241)) (node (lf 1513271053890756624) (lf 115459861659686) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 13724936103172250566708)) (node (node (lf 11476885643) (lf 9664380944) (lf 11476885643) (lf 11476885643)) (node (lf 61026049777679) (lf 1004413776705437704) (lf 61026049777679) (lf 61026049777679)) (node (lf 16980353181) (lf 115462680232016) (lf 16980353181) (lf 16980353181)) (lf 1153060609204256988)) (node (node (lf 1812111379) (lf 783712101364776988) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023605) (lf 14966784056) (lf 66524816023605) (lf 66524816023605)) (lf 15503777959) (lf 3522845)) (node (node (lf 14698111115) (lf 7600896322462261133356) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 1099008066416705644) (lf 1728707) (lf 1728707)) (lf 7449960527) (lf 3277139))) (node (node (node (lf 4764803079) (lf 524323) (lf 4764803079) (lf 4764803079)) (node (lf 819750800968704134) (lf 16912449600) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 2007251) (lf 909820588183748650) (lf 2007251) (lf 2007251)) (lf 70926621122617)) (node (node (lf 95117487743109) (lf 92363272028184) (lf 95117487743109) (lf 95117487743109)) (node (lf 133602945163411) (lf 1004393986301149204) (lf 133602945163411) (lf 133602945163411)) (node (lf 843877) (lf 936846584397135922) (lf 843877) (lf 843877)) (lf 1958111)) (node (node (lf 7748434236364146507923) (lf 85767678853148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 15571083368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1080992019110461608) (lf 3359023)) (node (node (lf 85837127537679366701088780) (lf 11677368366) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15503843527) (lf 120955406614536) (lf 15503843527) (lf 15503843527)) (lf 62129856946257) (lf 3408225))) (node (node (node (lf 13745036271623) (lf 79169132363792) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637881001) (lf 16912449622) (lf 15637881001) (lf 15637881001)) (node (lf 47834326425623) (lf 115461069619256) (lf 47834326425623) (lf 47834326425623)) (lf 16846315739)) (node (node (lf 9731956871) (lf 12482723864) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299797) (lf 12819152934) (lf 64325524299797) (lf 64325524299797)) (node (lf 1990891) (lf 8707908139066776682552) (lf 1990891) (lf 1990891)) (lf 3162371)) (node (node (lf 3691192343) (lf 1134992876326617116) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860077) (lf 1004418177973239864) (lf 68723570860077) (lf 68723570860077)) (lf 16846250187) (lf 3440955)) (node (node (lf 188431) (lf 100063611633716) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 114358605185036) (lf 1663051) (lf 1663051)) (lf 1085498367919587536) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 6509830173) (lf 131948912230452) (lf 6509830173) (lf 6509830173)) (node (lf 131405666967755) (lf 129752305074196) (lf 131405666967755) (lf 131405666967755)) (lf 16309182643)) (node (node (lf 5033271307) (lf 79170608988176) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064422538) (lf 122608834625599) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 9224371956382669815962) (lf 129755526299716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139105067245805)) (node (node (lf 114908697059465) (lf 92369446043676) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653868811560468630) (lf 1004410480452206634) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7986815079) (lf 3490065)) (node (node (lf 6107144219) (lf 11274993704) (lf 6107144219) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 1062972120894373958) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 139104127590573) (lf 3260743))) (node (node (node (lf 9463472261) (lf 13087014936) (lf 9463472261) (lf 9463472261)) (node (lf 15302197380) (lf 119859250413626) (lf 15302197380) (lf 15302197380)) (node (lf 131955422773392) (lf 134151559610406) (lf 131955422773392) (lf 131955422773392)) (lf 2023543)) (node (node (lf 1155085) (lf 9664659472) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 1062972116733624328) (lf 131403384971407) (lf 131403384971407)) (node (lf 778331) (lf 134154378182736) (lf 778331) (lf 778331)) (lf 115457138689183988937637950)) (node (node (lf 3422773267) (lf 10469408796) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023593) (lf 13153894463) (lf 66524816023593) (lf 66524816023593)) (lf 66527500754985) (lf 3490079)) (node (node (lf 15944730714125) (lf 11543248940) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459221259480481796) (lf 666607515668217864) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16175194347) (lf 3473751))) (node (node (node (lf 4765048839) (lf 786467) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652230) (lf 131949449314368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16443400341) (lf 107764085456946) (lf 16443400341) (lf 16443400341)) (lf 13872528070710259417144)) (node (node (lf 774698310208405636) (lf 94562295316504) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133053122240658) (lf 1004400583371014164) (lf 133053122240658) (lf 133053122240658)) (node (lf 942183) (lf 891813885987225656) (lf 942183) (lf 942183)) (lf 8658067577)) (node (node (lf 29138736029701) (lf 1134992876326354972) (lf 29138736029701) (lf 29138736029701)) (node (lf 1126004372998078634) (lf 16376127604) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7315742795) (lf 3522863)) (node (node (lf 121506572230797) (lf 102266258800686) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630405) (lf 828737102253850632) (lf 1630405) (lf 1630405)) (lf 70926084186193) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 1134986279256260624) (lf 22541666230281) (lf 22541666230281)) (node (lf 32438747504683) (lf 138553095848026) (lf 32438747504683) (lf 32438747504683)) (node (lf 1794139) (lf 134152767569976) (lf 1794139) (lf 1794139)) (lf 16846119099)) (node (node (lf 13892706443) (lf 131948912050200) (lf 13892706443) (lf 13892706443)) (node (lf 11363716799950966136852) (lf 122606687060006) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 7315726437) (lf 8707908145663846449220) (lf 7315726437) (lf 7315726437)) (lf 3227907)) (node (node (lf 5838921751) (lf 774711501327269928) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311925) (lf 122608700391484) (lf 68723839311925) (lf 68723839311925)) (lf 1941613) (lf 3350935)) (node (node (lf 1319055) (lf 1080966172666970164) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 129751768203276) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1990771) (lf 3211631)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 4362346513) (lf 12214337590) (lf 4362346513) (lf 4362346513)) (node (lf 8781650092566125265038) (lf 8117504222524730900500) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528306159669)) (node (node (lf 5033385995) (lf 100065222246416) (lf 5033385995) (lf 5033385995)) (node (lf 59926403964941) (lf 1004384089891045384) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725718605853) (lf 120959567364166) (lf 68725718605853) (lf 68725718605853)) (lf 141304224719069)) (node (node (lf 720655664502898824) (lf 6862963500321660567580) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136309) (lf 1004418177033715754) (lf 66524279136309) (lf 66524279136309)) (lf 6912794663) (lf 3326229)) (node (node (lf 85232590957988797898440714) (lf 11275272232) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11806492703664705568800) (lf 1062972121162809418) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1135039063399415980) (lf 3195211))) (node (node (node (lf 1155205) (lf 107212853477404) (lf 1155205) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 1080966172667281466) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12470404365078690807826) (lf 107763548586026) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 7986798679)) (node (node (lf 9887652990688889487364) (lf 79172891050000) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664227982) (lf 12818939916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827023) (lf 127558113624156) (lf 1827023) (lf 1827023)) (lf 2105567)) (node (node (lf 10403094675) (lf 837755296893321244) (lf 10403094675) (lf 10403094675)) (node (lf 12416630952) (lf 14966931530) (lf 12416630952) (lf 12416630952)) (lf 13282160193960349040680) (lf 3227943)) (node (node (lf 18143888187405) (lf 113261241024556) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613957) (lf 97865662087176) (lf 1613957) (lf 1613957)) (lf 16040943823) (lf 3440987))) (node (node (node (lf 13355786375) (lf 138551552344150) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 13825212494) (lf 57727112241161) (lf 57727112241161)) (node (lf 2007237) (lf 127555295051826) (lf 2007237) (lf 2007237)) (lf 8389615707)) (node (node (lf 1171471) (lf 4295393304) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 1004411578487455764) (lf 31339638579221) (lf 31339638579221)) (node (lf 876579) (lf 1062950674377441336) (lf 876579) (lf 876579)) (lf 8658034801)) (node (node (lf 10182836929063844724740) (lf 10469769244) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35738222026805) (lf 1004411580500721714) (lf 35738222026805) (lf 35738222026805)) (lf 7181262891) (lf 3424565)) (node (node (lf 720662262378037388) (lf 11677646894) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1712325) (lf 91268860657676) (lf 1712325) (lf 1712325)) (lf 13577380161132323209296) (lf 3309923))) (node (node (node (lf 9740061028098951421956) (lf 85771570872336) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 90068884532266470469812234) (lf 16107110512) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 67626206978123) (lf 13959299132) (lf 67626206978123) (lf 67626206978123)) (lf 68727732019293)) (node (node (lf 7600842263877932630150) (lf 704536) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 1004417077253636134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315693637) (lf 8560280156475442823248) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 31337759301653) (lf 92363272126504) (lf 31337759301653) (lf 31337759301653)) (node (lf 33538661785629) (lf 127556167467068) (lf 33538661785629) (lf 33538661785629)) (lf 13429788193594314408036) (lf 3473729)) (node (node (lf 1269903) (lf 6442975284) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 7674674273965792755724) (lf 981897982089117834) (lf 981897982089117834)) (lf 7852679219) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p25244 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34726cdc2211b35359e3748d668e93157c3a44d7d875a35f26bfc3ad1afd363e30b8d8e9ae70eb46b94d4b8742352a1a6c38b069935e61d68d789ac30e8c6b04d71897a35c269ec3951a7934ee1c88d3a9a3f12b468f4d2d808634b215dc39505750b061ca82c0884312fc210448f897a123a202c3ad08090ffe1d683fe87fb0eb41fe441b897e106a20cc4bf0831107e25f841e86230e4c188431587260c5218bc393062d0d761c8835c86af0e441ab435587220d52224c3af08910c3e1c9830e86270e4c18943d587560f52200c3ad0801100e1d68402892f12f424b4493897a124a248c4bd0921125625e849499a70eb46694dd5875637524c4c50d131137f62878d909bf70f7c0914df98b7a17ca6fbc18b1beb1f44391c8130e451cce39981f09be700d41dc4df182c237be6d183b89bdb04cc4754deb8a0a153c6f4c4ed0c691ee63eb87b88ec7204c3b14de78b7a17b26f2c0771781094612782510026138c11b4de38c5637861dc8ddf8f1e202a6eec13111d5376e38e880a9bb3162c2c884f29baf06bc2fa4dd580d214bc1ea4dd381f203d401343b987420ee268ac4b50dd21322609cc131906071c5f94991835a3452397c7850e5d261e111899091d319b41ab44cd896a1332467c5b90b6e13ca466c7d11023204c4084329865223a44678325119923a619c832b130d0ca619d8329066e23a26e8c5250a9d36862888da09b9f1d643c348eb874200d40af8da307710c86475832094431bac2ca86a6932312d437484c91ad20e724c4c03f055208d21acc39106b123e601d805d011923ae475833506462622475c991064e2882190c8eb11a60c8447c4dcd803a0232296c05d04a914a629685290da9372e1408356858f08ac1634dc98cda0d626e3c55904520a746ab4d658dd635926e2c519009e15046e1c07d1a671f9c384c7cb0e111d3e2ef8d330e9d370607182b286b70e441ad4dbf872219b41ad4dbd834a07926ddc57301660a526dcc6d70c461a42092c22501a2049215fc395057d36de287823897c72f8c5f4829d17ed280e27d85408b8b0aec2e0c5c50b8213ca1dac3a1076927be114809504fd0eee14f83ba93d713ec1dc48e5978204245f348dd99ea237447289eb067227ba472c3230656280a46eccf511ca237419288de9b6b010c0b44db394e62a0424d8a789b6330a412f8c94876f00cc1db4daf8722182430683568e9308a4050827e877713fc2ac83a104520254019827f0e920eea3c7c7cb0f1d36b62888045046d36ae28786348e3b1f2c38e4da9807e08c26d3c03f047136961d081c91a96358c6d1c7910e3f1ddc38f4da1808a08d26cfc5ad071e038c1584d9d8dba0e6a6cdc4b50dca10ac26546af81a2032c3578061004d36661d083b789fe0eda6cbc0951ab5365627e86890b0d364e1d584bf07a91d6640c8758825327142be8a7c824704a40fb81229b23010c11b4d8f829a112217fc38d05fd363601783b700f2362e38187889b13141c11a4d678712359a6c3c02f076d36161d5806301fa0f5268ec3031a39360e0138d21059e0c4a6c0c03f046935fe05483fe9afb069c0d183fe9af710ac21288ac8e5720a43a7466790421caa06ec6690cce13ca06cc0d9002a03726bcc0a9080135de2b783fd0cde13ca6bac5050a9d35ce05484029ae319bc22284929adf12b43564d6d8a06159c2ce4d6b896a088c6b384cb1ad31e043eac7d70fa9359e111839e869b19940ce834c9acb16dc36a41e98c2e053416b41e783ce07cc0f44d5789c2355c2c34d6385ce04c40b04d618a3e015c1e6470390361c0a6afc6eb0d49357634385869ab700ac08480be9ab313846abc7ed10321f6a6aac559053e160a6a9c3b70b0e35463c587f1901a1fc26a7c6890c591d266a787488df31be4404862c8f3b1e746a7c8190f0d35360e480c29a97140401a83ba9a9317942f086d49a8f185433b82d89a8b04cc0b0471b8ff21c6a6a1c1710c76063c32b8d418e4a1f5c40a4d3d8b7a0afa2fac66b0925162628382328b0b0eb469e44d18b1213442c245ef8bde1af42fa4d3f8aae161a69ec5730166100269dc67506ad34e609f813d041934b613282309a17143411c473b9a5a1cea15ec39505791d0e25f85c708411abe0ea81d90196083409e87428d5b1ab435c86ae8e87035401381d503b2342a20ec4bf08391bfe37f87429a6f1d043ccc7cb0f3134d635b85df104e34ce41487fa9a6320643ce47938a2208e2378c6f10f2534be3c98d2d90321f82695c8190e911e563ca879e8ed31bfc3b447af8df21eba003c007000234a628c83ca8fc7150437ac6f50fc51e5637a87949a4f1e7440c87ec8e7b206c39e42b9872a0ae2692c8190e751d6e3ad874b901a1d2a691c51b0a811c563e985a390021c522cfc5a309ca167a690c17b02f2009a68fc66b034e124a68ec06904a9346e3b5882910390e761c4839c810f050416b40818102021c0134cf599ea346c199831f11d1346e67a8a21063a23e267ac32f06360cb44754ce98c1a0b5a66cc1f503fa0792669c1a3034e100a667c4f90ca21892666cccf19a633341728ce899a70bac16e8cd2999f333c66c82e119e934660fb81ff03c9345e18183409a2b1b0435c828706b5344e64385d51909344663085d518bd343e196832f107134360308d0b80ca0832684c2a1053a2f8a683c2230735) (q (ReplayFast.packedGroup 6 0x74a772c49b14e91ad63e887d310221fe432b86b50bb11d9e2668ee10ece1f62771c0a701b53b661958ed89dc30cac0b7863d060104a60948a789c1314ec7044edf843a063a76ec63b0ca53b660b78ed8828f052c0a3820c9db7242425088c69db31b846fac21d1be93b5e009801b01b53b5610d83770dba0cb41cd4e8587220694106481d81f616ec7424489834a0d6a1a6c65f0dd2067424487c30f7a1e0c3b9881d0f0a0d3417086909da710945314ed18b8e03f420f4ecf9bbe189270ac27706c219940ce8e15069e1db43bd4ecd814e3b2a751cea307713b2e2b482929d8f3b1c45b4ec9834a3722763ca7b085629fa73bc7391ced190638a810e849b05dc32081f10eca0bfa07cc0f9049a0afa762c5090c693b0e02682409d63171c7584ec1840a0c5a75fc3d908413af653d84a112c53aee16c8d470c2e124a75cc179061d3ade20787a38f461f4a75ac14105a53ace6e982be875b0ebc1d684909d6303f415f4eab803a05a23d3c7310f4d1cbe35d86bd1d55074e0ca86610e5e074a757c7230e513ab627d83b89b07013428d8d8285070a0c15e4ea9848a0aec15c86cb1d513aae12282bf1d53081418a4e0381fa380a753c0bf1d4b1c443c8474d84fe013437d874c9d471504750c6f50f113a7e036823b0a6609ca74ec1e71a3207940908039010639e2723ce47073d3a6e33a828906b539ae1c88e6a9d3300e402d80269d2f016c0464e9583fe049a749c7231d231df41cf4e8f8cce074a746c50f04653a2e1188233002a13941494e7b850e39ea744c03b1a153a1e3da87d09d0b0f4420f4e8380ee0442740c0e5021d39fe0a881de904b1b144124e7d8f661f342664e7b8596009a0d0c1a10346020272bc1951cad39e60d081a3004d395e1b88e569cef1fec2ee4e75834a36fa739c1a102ca078a732c5ad01c61f343e9872b0b461fe46cf8e65021d39c635d86c30d5539be38887f49cdb16cc2074e6b8ce20d64734c6110da9399e2d982b09ccb0a7c2ee4e63808608e2730c0330185397e2b882969cbb19d41ad4e5b8a9a379a72cc1951caf19841a74e558ad20a42729c2230dd21332728c6dd073a1a4c727c7f70ef539363d287dc9beb13346fa818e9c9701b409347139b3e1cac3894e498736391e705818e9c8b348418a441181d61042721c54d0be539062c984f29c7f033c06480269c1f16ac7074e3d81e2209614082bc8e5f1a4c39788249c7715342f74e3981e6049a71bc05d04a538d629282529c6705c40c74e318a1a08ca717c1a7092938b60ff81209c57065c24f865f091138a61ee81269c4f38342ee4e25836219dc24a4e238e4e1f0a710c2170995386e10a8e1a9c3f385470ec7810faa133270dc6e70739386638b87809c2f03c415e4e158dd20e72709c03b046d38466b484ca9c1f039420748058f062012706ce070999382e39287809c1316ac2ef4e078faa200a702c5bd0579380e2e382bc9c0316cc1594dcb8f5e1e326e0c7f70f9d36963c087d51a2936763c787349b2f010c6c6c507046d361e1ea83ec80b7016402d820c9b071bec39a4d778a06153a6b5c1f10fb935962dd841e9ac7006c0464d5d8a02378a6a9c5bb0bd534a607281109a0f16ec2f949eb807608c2418c4350bdd20be2de82ba905b053430b82d890572f4c27f8bc48d2b1fdc34a46af807a1aba414c3931b05209e1d08d528b8b0e542e2482187423632264c6e10991207e27e8d5c90370e246b54819805e27aa334c6691ac9204e1c78dc086530e546e5432186520c82406c3891b3920261d08d86900300d46d247ff853e365a3ebc3a31a511f2e1d68d768f8300d46b1439f87120e7a158c38f056109fe114827e84fb08a413e44cb896a132a1e3c3a3078d0f361d183cc86030e341804241844e090211fc227047d090e113824285670e3c15943f7874a0fda17ec38d05f90b2611582c88f0b0e24683439b87120e6a1ccc38907310e5e1c4839687670e841d94441874e11021e4c3a307910f2e1d183ca887b0e9c21e443f874e10fa244c4b70911103e25d840e8e631e1439847838f0a1e0a3b9c7850ee51d9e3c287668eaf1e143ab47278f0a1c9a0f8c7d703e11cb63eb872c8f4b1f5c3d247778fae1f0238bc7d70e2d1c963eb872480231ddc00847758eee1dd2388c7770e211c2e3bb870a8df71f2c37d47f990021ffa3d1c8010f451d4e40087528ebf204c3af47b590261ed22b0c8210ac11fde410881e8edb20843b6475d90421d7239cc8290e711bf641486fc8f7b20a43de47b390521eca3d0c8290f411dae414876a8fd71fe440447c78ff21f1a0cfc80d033d1eae40687aa8e1f203438745b5903616d23d4c81b0f511cde40c87368ddf206437747ad90321eb235bc8310d6d1f7e41586b68fbb20bc35b47db905a1ada39cc8270d6d16d63fb85b48ac31fac2b044e18fba138239bc7db09c11cd63ef84e083e31cdc0f847318e7207c2394c73503e11bf639881f0833f1ca40cf40118dfa004237dc6fb00211bde37b80108de71bcc00846ef8dde00421a7c38b069d121e25b848688e312e42384473897211ca23ac4b908e9104e25d8412882312ec20843f5874a0fd21fcc3a507f1110e1d384429bff12d426444c5896a1312263c4b5098d375e25e8dd69a2b088c68a48e9872223a22fac4bd0be923e613388f89b930e446e44d1d8a5e) (ReplayFast.packedGroup 6 0x10ec1e286ee878f00cc24e890e83130f745c7806d153212cc25f83c7079611bc02983e91736297c47e84c11d5e0622546c03309f60ee43c887110f0e1eb425e84bf088600340958a5d007212f41f48b9b02d229c40da890f884e02f2341cfdb0aae157c3418baf1fbe2c92341cb4b167613740198b4f09f60ee43c387ad08f210f422181751a62025c1fa87890dea1e343e387eb0f221c4426a8fe11bc6189429e85410d0612f4546890f094210941988df51fc701dc05e4fe189ba11e4221812b097a36d40da84a50c46282a5c1c4bf0a36146457c8dd517051c160e281070e0a02f2240c48108fe35aa5ccc4bf161237545cc4fa7897a3e9a7efc50d054a398a5cac4bf0a3614645818dd517293f766988f389e9f00cc06187111e9d381e70385dc9fb7118c56a4fd98c1a3f5e0a082d89fab09b47094fc58a1e396601d82389bb712f425f8d7e8f8712f425f8a5c8e0b1c1403d47bf80ae147c1e547738bfa376c6a24603919a195a243c4bd1a8a18b40da8fc480a317fc38f850107420b9c3e081310c5a18ac10881970c060b24163849f090e0dc40b787bf0f861d8c3b987311dc2014472c4a89896612f425f8a89150e05dc77380e91fa71ed43944fd180be364a37cc6f90f193d362718f4c9f9f283449b849d14153f3628088ea9177042420488ba9ec70a7c7b14fcb897a12fc1ff83fd004213bc2244fc9897a12fc059857308093f1e30682d89f8b19e4258440b88de11b4206840b1ad53f0e6f7815a9f83116c3534fbf884a2412074c0e701d21bba7dec8110cad3eee2878da69f7312f47d04fb7893a24027dac3170681376e6ed862c9f671b1c35f86a89ccf03ac7334fb1897a299c24d8a6e9f5f3e842354fad808636da7d5c8af097e29a42138a5a8e0b1c3c3824fa99c0e177a7becea51ef93e9e0a184489f4b14346c84ac3897a04ac099813115962b0c30b84489f4705046da4b398bfe04c41dc87870f221e343ac871f16713e861d78d8e9f3f14347094f9d8a1a398a7cdc4bd097e3e662b383fc9f2f19dc0d8835a9f2b13fc7b346038c0619841644f938862107a7c8cea10a7d38b60f98e2c9f1f015c11f4f61812e3d827c6c4dd08853e2e220800b079935666ac8f749f130bbc0e38d449f0f15a42ce4f858ace10027c1c3df0bdd3e062b984029eff04240624f7d812e02fa7bdc3a702723de604986ee9eef155c7bac5d50b053dbe04b8f6e9ee7146402783ca9edf155c1fb479788861e5c3eb4f6d8ab20a7c4f74f3186060952781c51b1d85353e28c854096ff1cf43794b6786060b5a5a9c287035a0d525a2c02101b52ce63f58b1d85921f041b8862c962b274c3294b118e72203c32b4ad38042035a55fc13b0c0a110a553c00d059127c62ac858693a71e0c40b484b8dc6194c40cc8170f060e7a38cc6e3073d0146113809900a2004237fc4790885189e37f8790872b135c163423d8dde1c620a6cb5316ae3dcc5a98abf07260e4416a84ef072a0b4c010829710322b4c2fb812b0aee3dbc0a686c90d821a9c11e8b15163a353c588423d85da156411e8689166508f6128822707260e544e98a0513e2212c11e83250e6e201c31348199ee62b4c1c8839305a60b54277839500420a5c2fb812b1e062afc5a98f6f029a2ce45a283a10aee094411386c90d821a9c6a78b67162209b41378559154e2dfc40c851b1b39353e01a839105de1a246a789f9140a202c1b18f3096a70e441c98f6c957f2afc5a94f0d85463c3255fcf17157d3dce1c883931d693dc60c288ea9edf3dbc2808b389edf0e441c98b571edb183416a4f6b8036035a7b4c017004203527b3c3b91aa2160a6a7c5fd1a9d3d96328862a9c47388c0c74f638ab2207a7b0c47907f13d7e28c804f0a7e01ec21483ca9ebb14642ea853e9eb701ec699853e9eb3146429f47958f2a0fda7abcd8b07712bbe01783b91b1601ea128caef1ea209441328b2c84a30e4c1ca82509eab1e6439a4f5384c200bc3c887890e161bd403e832b14053d461c988dc9e9f1e441dc4f4d89d616827a5c7630e513d2627585989e8f013c03e4f458ca228427a1c4ef0c693d067528f129e7f013c0c2807c9e7b007412b4f3b812a02fa79cc78707713cde3c783b89e6b15cc05982969e67156439b4f318e3a0582797c55f07ed3cb61328d909e533ca45134f2b88f22572794c32306562932793c5511af11ebe22087978f5e1e5a792c4bb01d607c2791c52f00d2095a790c5671ae53c7e00d80d49e3b02842af83f885b7025c6ad414d87220e4c0a6861705b53c6e2b385989e1b0e441ca8f0c9e33057c6ed862a9e2f14341548da69e2b0d8c4fc4f13812a030a788c4ff104d3c3e1c98340926724d4499836512793c36053828e9e171464784c04f07993c1e28c8a029e0b181409d84409e070e441c982d505a6139c00b82369e0300ec77fc50f046d3bf62d685dc9df70ddc4064ef98716198439c4e698c2a39a2349c6610d250a0e0138dd305053bde31886330b81091e15e82bf050a091c2794ef58d761b2c2f64ef38c7605c423a4eb78442039475b84cc9de30134017807d1b160ed2777c63b02e21b8410e818b0e421c8c39287b30fa2205423a84cd0cae0f04211853307d93bb60d8867709253bae07680ef004d386670c839e9dd3191418b4e818442109c7404ee782e218ec23941d386e2))) (q (q (ReplayFast.packedGroup 6 0x2e4a0c1c533098505fe28d85190d0a133c26b8705087a1e9c0bf8b990ca20f946f18b8282ff14b428c8705087a146c34283e517063ee428c83dd17261e9c0998a970a2e133c26b84d909b612cc1dc88eb0f0e1e440c1817f0f5a1c7c221844102c211d40cb87bb0e6203a442dc4bf142a116c24e8b948f4f00d41f28b828a5b146c28c86850a26081c36683130e0a10f43d38afb10b600b42968aac90b7146c28c86850e0a10f43d38afb040e1b34189851310b614b6133852c90b71c1421e85190a361a143d38b5f02621c9c3e1c1850a32146c26784d71ee2057c5c1871d08be202c7b28b988f4f146c26784bf1baa0f745798aa107ae04c40c288eb17051c9e25f8aad1baa2a82382c533071705441c54685897e2dac6ea8af484d709ac296468389de139c2d0467f814e0a4a31cc30305a9130e56a838b88ba0e2a251c22909ee3cca1c5c6c70d7e0e2c355838b09462d545a5868d1669128e56a838b00aa2d3c26184a28ac30cb42aec18b1c160e6a261c299097a12fc5608b5516960a8c27b8b35161a130c2adcd7f167d130e2ac8d3f01421fb46958d310e920fe41a4847916523ee45a344a39cc613942738fa7169612f425f83fd097a2cfc2518b46871701541c544a388f229da1c5cf171581015602a8f9b07150f160e680c287172b541e2805508ba0e2a1ddcea114050e2e2308b4f09ee3f241c583bb16422c5c1d08451163e0edc3c687890fd61bd425185fd08fd128e7e48b4f164a128c6fe82591405130658c8dd515d911fe343862487eb3a841dc43bb88c22cec5a7846108a20fd425184f708fe17dc2318bab0c0a0eec5b283471fad128e5a7851b0a32118c5cc447f87421564114843a87eb156411484f707ea0e8423f8b95174e17f421dcd9d076d0fd62ac829f045213dc5c38b8307ea2e221c5c461169e13dc7e4845108c60e2c58b8b8717062e245c68229053e15641fac3a70d0e17f46ab438b9f920fbc5868033053e128c21d8559053e025401984f7096612f425f882707ea0ee4342867f0c721e1c3c8878b1a561c443f88f6d04fa3c4c79d8f750b060e2c24f84a101c617345438e4d1cd910ee21d8bac89470a7c019845108fe2e9c2fe83f488ff0e847b18d51076d10ee2ac84f7104e0fd433c85f71b550fd62ac822909ee0e841dc87870f161cdc3f885350b050f165a78ae9078a13ec2308b8a878b2d3c02a8ae91f962ea47e48b2302e612f425f83fd0aa213942308b8b00663ce411483c50532398a0b9c4bf0a3614640b943c7804205a21e2c3a71a561cdc4f786050bfa0d1c5b18fd9175d07ae0a08168838b10243df405580aa117456a41758a36013412f823e82e72e5c6ea8b06826b15a414a410b84461ba46d2839e80ab02dc5a781fb040612cc25f8fdb02162b9c5708a9103c22bac1d2809709f204d456e803307721e1c3c887891a4a34c438587110dea10f402a83f909be156c2ae817515be37541ee8acf153e01341e3825f0dde280c03e824102e61924328864d0e4e062a0bacaeb15ce2b7427c803307721e1c6988097016e07ec10181e100aa0fe42ae855b09be13741fa843d0de20e94204840d15c607140ba83cd009e0fa454f417589f200cc1dc8787078a05d437741c5887211aa0bac17509f200cc1dc878d0f8e1fac54884b3097a2b941d78d8f15ae04dc0e2863b03d5071623987bb0f6a1cc43ed81c50986128a02ac43d09f200cc1dc878d0fd61e1c37883a5152212cc25e847908fe2b941d78d8f15ae08ac2ff843b0c92193439b855b07e21f743dc84c108e211cc02a83ca898312fc542849d12cd10f625f851b0a322b3c6ea8ade887717fc0f5c6250d162b6a0c6c963093a29ea09ac44d15ca11e41ef8ae3016e082c0fd84bd097e0f5c1f28adf153e048445d410b88c22d2c7ed8b4f0d8e1afc2288b3b074213ec019810b026a2e745d085fd07721e1c0c4873704522c6c7ef86a5173e1a1c42d4189897e146c28c8afd1baa2e3a09acb4f09f611445a380331fba3d82085c10b08a22d1a085c4dd09aa2d2c7ed8b3b00662d3c27d84b3097e0ee43c387910f5a1c443418a9917420624557810b157e10f4221800d001604d409c87c30b5e063457e8dd503d60f1c209810315de02fc13082991a5a2db2209c7a7081d0f1e01981c5020e02f20f5c42307d906363c38d250066097c781823f0e0a3d4c075824c82172a6401984fb07721e2437a87871a4a1bc426a84b3097e198c23e810b1ee62e3c6ea8afd009a097c781823f1de21504577853f0c7a16b40b7864d0206041c6b5410b88fa198c54c803309f60ee43c487a90f0e1e4426f83a1096606340f58a6908760f1c074809502150f1e25f843b121e00445c7804d1baa2bf2085c5af153212cc53d86490c9a1f743ef87a503e21584207810b0baa10ba0f5c7ad09ba04d42208171120506362d7847d0cc600cc27d83b90f1a1fac3c887110f0e1eb437884dd09361894324864d0e721f743e687a503d6104c0c6846f1d5d07ae0f580e7078e13320c6c7a503e2130420741899fb61a0c5d08a9916962cec0198b4f09f60ee43c687eb0f0e1eb437884df09ba13541d084b300da2a34331847d07ba2e3c0c485af1d5e10ec236846f01d2063424d86250c9a1f741f481f109822e6a0c6c4b3120629ec328864d031a1c9e39386b69d5f137426a8f8a921f) (ReplayFast.packedGroup 6 0x109c4cd427d8ab209f248dc2251d39148e29085230da90bfe31e82fe9233141c139491584e2362245dc1a70925216e36586c50c32233a40dc1fd03ea0782031c06304191eee12483148f4f0894077820c8ecb146c11f47279cd20b62383c4bf01e60832382c21b03150eae1d5852f01b91bfe24e8dfe8cfb0d7c1b18938895b15cc05984ad0805190678b85ee8a6f16fc279452d81c610ac3208d9a8a2f1ba440d4513814e0a5226dc6e11db913663ec87831acd13060fd8203095e0782243cba11f922c92241c5ff058d10fe370821d1cfa3b9a205c4bd093a299a1e6c49b12110c0609986fe8377183431a418988be14cc26181bb0312113c02880e7170e04cc04d8aab005a0c045b481851e7e1c1c38d815f05d22dda180c4c304d6099401f8ac902a207ec1018b7703be071c48a82e306860c0c5ae41bb83122cec12c8dac831306ec2058189079a098427d80510a66130c01a813306010f360c4840b037613ec0288533098600d409983cd06030ee43c8871f01362aa454e82e906010f3601780e709f63d5c79f4189965e062412c8344831306ec07384fb00a214cc0c48ac50986026c1328035153a0ee43c387910f121bc438586f5087d062620580e700a2120c0c4809b15490c060e381608313012c27d853300aa00c41dc87890dea150429f86df0f221c2c3c387ad1a621bc4099861b00da013c7b98f5f079a2bbc2d58edd01ca116c40a81890f4a0c04207448381ce012c27d853300aa00c41dc87890dea150429f86df0f221c4438587870f5a34c4378840b026605440dd805103f6080c25f850f013609941198299087e116c55a81e103920c0448c891b018a16ac2128eb6887f012c2a0853f0dbe054430d81fb0406013c7a38f5f079a060476e881508b61f540f084cd123605544c1443d9dba1ecc407440b889e2d1a0ddc1bb01ce13ec0288533098600d41dc87910e1600fc135850f013608dc78b8259156e3cfc5b9426b8a1e09aa0ddc05103760bf6287803f04d7099411b41bb80a206ec597826101362a8a0ddc0e709f614cc261803507721e443c4870b0dea3d745a18b2f1e7e0fa455140518a66130c17e8af90a6606ec27d83b90f1a1fac3c8871f00a22c041358b0308b62c2420582ef15ed102e2fe848684d7039c17e8af90a6606ec27d83b90f221c443c387ad1a620144580826b152612f425f840b15fa3f241ff8f9b1afe2bb40478b07157a0a7c6a6440b896612f425f8479087e29c42218a5d09ba18041fc890114ea027c10e86e108150c0623c8f8d1ec10bf61ef80511602117c58485fd09f2116458180e70746012c25e84bf15fe0bf457e8fc91bb62bb455e822907fa3e6c2a88b07053e356217ec4bd097e102423c8a5c80a301442268af880a3039c1d1853309f606ec1dc878d0fd61e4438f87870eb212f41d78d8f15e608ac21c826b152612cc225844f16062c2417385ff00a109ae25e813302622c047d08af2837700d4261418996e22ad40c1c02d1e7d05ce177826a80a31f046f188eb0c5a0b1c0dd81c100a2128454440e7897e2cf46ea8af0809714cc289851b0a32012c3938fd10986146c28c804b0e4e039c57d809b05fa2e6204dc2671e01012e29984c30a32146c1808b9903062e0c01780e70f4e145c26784d7096612f417383b90f0e1e443c687ad0e3e1c2c3f5843d1f721c1404d81330882056c22181b5032e012c29b86250cf2127c2588b948137146c28c83011732039c173843d1f721c140c18b83005e133c1dc87870f5a135c0a984430302146428d818317060c045cc80e705de054c04d87a702fa12cc28b84d7005e133c1dc87870f5a0b9c21e8fb90e0a110423a87bb0e621ed43c486f50a2a136426d819b0906121437781890fb63e6c039864d02e6174c2a2443d897e14b204dc02f099e0ee43c384d909b601243778099013606247e48b128603146428d8183170600bc3d38517099e135c26c84db096612fc231843d08b6113c1dc8b950e0a1e1c09987ad0882110c23c847d03123f24180818102fa11d43dd873100921bbc04c84c08603146c28c844f0e0a116c5ca84d708c610f40998183170600bc26783b90f0e1eb4221847d08821e44385871f0f4e145c259815b093a012c29b8910809701fc03e8213009601247e984748307060c1eb85190a360c0422f8b988603039c28c82fd85de2de2073c51901ce2e0c1eb8b3c84d7072c345877282ff09946d640e7830600d428c851b02fe0c643d38517099e135c26c84db0a2612cc25f82fd17320ee43c387910f5a1c7c1358dd51b260f74023872706022bcc7dc87050266110c22088eb02c21bbc0cb817108ea060442d80e71fa509ae0c18035099e05fc28c851b05fa2e641dc87870eb20c6428b84d70a262bec33e826b0e4e0c045af860d05ae00741328254860300d41dc87870f5a1d6409888eb058e05f41808765089e1ee43828475088119f617c830316be04c416342fd830600d428c851b02fe145c28a84cf09ae378c326853715e200d41dc878d0fd618b46f183190f4e12cc25f8dd504ca19f43ed87630f862d7c17e830312f91f0e01a83b90f0e1d6409882c71dc223aa33ec4bf1baa19f45bc47a7897e2a5c6ea8a928d0b1e2c3f8857e8a5b2d7c6ea8af282ff146c28c86850a5a3ee40bf8727030600b438281330f851c1625f8b011baa)) (q (ReplayFast.packedGroup 6 0x23124ddca2f06da26ea462c8c51ef926ce37189d3073d251e1b68a2a925326cc4948361128d4026373839ea00f2fd43288bf89c4f1b9c2ee4e1d9c3a359a70fc6e51c4d381e70384c69363088c3748e1e924f26c44a28361124d176e37385da93670de41b189b293630de41b189b088e318ec23848c9918a086c10a88c8a00b050c30c4ed39da629fa77dc50903752e565ca8efa95ff1b8457f84daa007226444e88791bc6224a20bc56b082e0ff214bc6d10d9e15b414b8f8d01560832800c4a90d493ffe1b58a2a93a7274c32a4b9593a62e527fec8ab0706224a0abc3330c7605c40ab4e5780ae090268dcd1b1cad3fee1b4836b12ad21ee1ba835f10f53f863718fe09ff3188c36b821f065e3bec7fbc9d31db93fd62b185989c2308847084ff38d8a1af415486a69fe3165c27946038dc2180a7f7cf691d4122a67f78ff111520ccc4374ff1865a0cbc43a4fef9422224c19c886c9fdb10ac5254feb9fd60ddc1be88789fd722141ba889c9fd308541ba8b6a9fcf0f440354f1f80263c7a757c6c50d7a3aba7f2c1e508ba077a7f0c6d714a93f7e2848598975b06b45d64fdd84da099c18a4f8d815e3e327edc6e307353f4e24e8a469d7b3af45414fcb87da149c1ea4f5d81e6106a518cf5d140228c41b489529f7b1b843718a5096d71b8c5b54f9381de01aa0cfc6e3033d3e3e1998e7c918b088c10b821d11893e362b682969f170894068811e91ef23dc5004b2383ea2c8a7c4c0ef02f601aa124c01b00260924690806a9837338460d82e719953dfe36286bd0c621a9a3aec75d0ef520a63dd882892930d7c1ba837712912c560fa8b149efb23d410889508abb05c42ae4f778552048a7bac2ab06b20a5a7b2ca4b149210945214f6389fe2bba7aecf5d12760d8c4fb4f5d86ea0d7c4a34f338da21b1436786bd1e653d5e2b584009ea718346d54f3f814a028c106496792ce222a358c0a50d613ce6057820c9e6714a412b4f2583aa036a781c4351c753a560f98e949a37346c3494ef98936282a359c6230dc21aca3dcc7b90f013b862be8a129b7312ac6dc4b99865608743708b9906e61df43c240c1865603025ccc16f0c7a2e62301ce110c76180a76cc49908d51cb61108427099917261f5812289db13b427785c883a305541ba821107361df43c087230e5a0742766c32d14213ade36286bd0d51268e6c082350076048a48fc91f123a0d8c4d1491f86ea0d7c48f4ab786ae2adc1ac4e9d8db6055474e4d4d9a9a1ca258ac205024d233619c8ed50c462c52060c21d1c22233437080c09cfb1b5c10b8e7c9d5f18c43524e9d89423a72750c03d02d13a7e2b6867e9cfb0e0c73e4e9d842237fc3e887cf0e46199c0e8c1d1031539f625086230d671acc6ff45218a42153a736c5630b3914de2e185369c530cb42ae4921870624826dcc445117535066a087048abb086c2ae4d4380da350a2aec15506ea15723b3c6c50d7a1a9a060c7671db23a7c06046b183ae036a32cc3d91c51195632c86b10ca91fde31d865681ff03fc10644c58dc2188c26286b38fa21f3c40887f70ca61acc6dc4e4d81560a4a724c171174d1a3e40887f70d1d2c6619c8b188d1f188c34746958dae3b541bb86230d29386e1968b5c9c231b842664df78896125a347c68f0d66194a6f1c4a106fa2c82381c16f05fd1bce38186f296bb0dcc5ae4da58dd238443c24d9d8dc21d9e10e87669b1f1b942664b17809e2c5c7ac4d8b8c7a0cac32b4d858dca176426646958d2a1dea6b0c6c50d7a1aaa6acc51f1f1d07460f681d09a9b1d8c17f4d399baa361415c4d1f94063a841d94bad8352020252bc6e3174d23de47b833314ad2e9e10d8e48974302a406b4b9f84da27aa407c57d149d1cee034825280ff362c03f4725809a2bba37bc51b02ea1cec29f419f84362daa0abc6230dae039425d82190ca6205440787250f4a07c477c87390316063c207812f013e197c0aa815700de067c37b4b9b843a18f40b786e1099a1f445ccc7230ec6204417f818b05ce194a5cbc70100f52e5636b86230ca52e2e25786a4971318f40b78d6a970f1b8410e84cc9707189c5524b779aa236623ccc7410f3235825b8c15505ed2dae1cd8fbd0ef92c6610d8b1896cb37dc2664b5f8a3614fa5aec22316312d0e69c8168964b12bc06c4b23840a047a590cd151ad21e1258cc6e91c3a1e1258bcd3300f52c1e0278aee818b1c3c39f40c18c7a195a001c0c500060302582cd9d1a952c0e0198f7d076d2c066c5880895ff233426649b581e20ae22ecc7d30ff217624d5c9ab06ee0d7c4da49ab93560dac4de4afd814e035a57dc9cb135a0d944db4af983e607fc08f4af5860a2bce0a282d695e30d6c24481ad01b52bb611281de95d317fc09882c895cf3e441dc4ae58aae3c4256bc04304612b3e112811e957b04c42414ab7815e0a4a55ac4fb1ee1091e2e08246849b12e4126434d86ee0d32414c4f110512abe27c8f6488ff13f423f4aad80563dfa554c4271d6d1bfe10b86fe8a5b08842964aa589f637ca550c0311f112a7601983b8952f13dc7ae4a9389fe34fa548c4f71eed2a361c78f24899312d426447bb82f61eea544c3791c352a1e12f8f02950b16ec7c943b787420eda3c2c6e90f09245601d8914942b0a9c766481d886220724f7c4bd1a3d01460288b0492fb13ec4044967932a) (ReplayFast.packedGroup 6 0xce442484d91a2a126c6f18847004620f200cced50f021f5400c88410046218c430849b1a29006601283a900320ebc0da81d102d23b62011c4ab0759007e012801f0046006441a485f82e2217a85fc4db10bd1d263028748a17b03cc2104f6f88ee12c2265c4250b56132a3adc2030da91d2609d834905921d6c3a4479d88122a743ce8f6e9ec306941aa4f158e1a34c47b049499e2a252281ed03d0f0d42ee27f880896032c0403e4e578a3e395a85cc6c30d4d043e110810e824b3e2c1f481249d0708647414e078442381a85bc6cb057542d60da84b0a167087435950b184420444857c5a30fa62a32856c1fd03ea078a855c5bb08310eb60d383ac8e8703f43a150a99f8e20b40a485f49e2b0df449949499266252478a50a786760cdc47d49f793ee280450e83651b494296350869b0da9346e1b88d1a8f571eac21650a386ca1a4a2b1c5630aca1b5276fc16f06563b7a07fcf3f01fd3d262718f48a14316f4845509f8b8213cc2b482bca13b158c2b48e16a1370d7c51d4f579d623d5c84d4f4389ca3d0a84dc5850575426647d836b11d9425e1c18a32a12b0ecc28d8f90a12709b47805029a052134209ac56902690a162778284a12303cc0768400a11f00cc846c4fb0a362b9a845c6eb0be54226151867e837306e40978160954f1aec36585f284ff0d24553827e826b04d414880ab057d421e07882bea10b15a41538512858f17fc17082c69bdf37bc0ae48c991922f8a1ddc3bb12f9420e2199044850b0a142e250818a1e08d283fcf731a6e05d2245c56f0916100a83ecd0d1c060ffa83dc6f11ee541e62038f72a0ef091415f4f4b82de3d2c381474f8e9e367a49fc3230bb1232e436808b119524ce49989491ff624fa1e2c097078941d61628ccaa0e7108c721507189ce1662837c5090b3941b612283449e3317f40998f18835706ac2238490a0d730ec629834918c941a611281e2a0cf0e340b78730a0cb240c7dfcfbf11f9418e3218345062941866d083ec9e7313ec577428f851e02ac79c505f866e359a6bac6c50d9e1af42918d749f5316b43728a8d08563ea282ec6e5151a10ac7324835906a009a82dd05b1d9a241a82dc32f0672238281dc13b207541662b38402a0af415c4e583651359415e1bd83611479341627f84fb0a0234122a7c4eb09ca153a6a0c6e302e235043fb5037919e17b25bfcb7f047d3a9e01881c7018521ce10d821f10e534be3be88110f6a1c8c19c82231fb61b8477981710fee136c81b8edf09f2013c6974a5994b22f740e58be8955f0ecc6ef8aae858f146c17d825d0a821f8469287590482002c163480d84520254377477b9d4e2022347c6dd065e20343be868f0ef5415609990538bfa110a824c50b1e353f6e5468d692011393e11280d103c906be0d790488d231a447278fdaa0a319bc27983fb0929413e304860b117541360d8867706b1412e0fa81dea09306ac013466f8cde19cc27950478b761072822c0f3083d410e0588402a083010405480d48f5313ac2ce479f85da2aba25cc7a90f3d12d625c84b514d140fe05180a9083940f63788f0a833334ac04e827f03321bba81dc605058d1e4e02287929d0f363c74384748b031a2427e85809c6f384c2718e369b4b088c6d24d4d825e04b40988d4ca0733cd420e4e418b1a39027c0c5690b4134360598f8095a7005c56942579a1a095a7fbce6905a9382e309860f0da903d607a82bc9c03149412a442f885e1eae3d5878a8f2f182430386d48e0b087c3718ff7073d18066b986750ae60d6a2e8c0eb1c0111ee3748223073e1df4408863b0cae1e043ea84cd02e2382c19c863b0dd2088c25a8389084a1744085839f0efa1de439187b50e721c147798ee70c0211ec099804f0f2d382e19c8e0a9a5f1df43c087b50faa3bcc3968f591a5e1f5a749ce93031540de19a90369fe3163c7f845dd8b5610a42ee4ea9854a3aa281bc0771c173b7c7058d66951b1b9454648198dc20cbc40c84da951b088421584cc896f0ce46b344858b660e3c25b877d0f021de43da8a8d0e721214239503589a239bc00150338a561b52818cc7118ea1a1c63b439d843e0e7270cce19021d40be10f89b2a05b12bc3564fe18d8a1ae42f64fbd8a8e152c06e4e1d9a2631fa0c4c2231c39058e0c48b4e82bb058c002815c94b307240e68c0a8db71b9436d8a589c2b088c70a4db98dc23f8239dc6df1f791c0e1958702882316cc208452f8cde36e225dc52f0e75120625b8480882712ec209490f8746243a813c335136d4046808902d204e2932816c337067623ca815c57f205335441d95027866a241a80ec03b203940961f585eea04726fc4e28425138d40862b583fc923f247c4db448d816212340d94de18a0200d46f0862ea03f0a9480ec50d0469406e21a8122a0331c443fa84d0a02f14ec4b14e2781e2047a2edc5db2011381e3728e068bb3389c80444cb8dca176426549bb978231cc12f8c24924f266c2128994900b249c4dd45db900a176a713c8051c4d3cbe0508f2e9baf375c7c250158a1639b2809c5011bd94046468899f0672262a807c5d517a53d8e026825f1ec52d1600b8b44925324a4525500d8bfa18b2805c53b13653d762df8d731eb901fe404802f00fd3df601a8d5c9a13013c0268c2a937726ec4a849d3987a0a7c64348c98536342462448c59192)))) (q (q (ReplayFast.packedGroup 6 0x277c4ed89cf11b627741b98b5d1c92108c213806d024e223a274c0550dc2070425e84bf12ea26644ca899711a218ec0b8821d1302262c1b98b5d0f0a259c24284e912f1126e45c849b116127864f4849b13c128de2428d6689d310d410586bf03f613a46fc405584b20152073c04d01cd015624c81fb040616246d481e11582054402a49319dca2a0a36dca470936293a0e0c1c102a212f451b8db3158e24c436d83af16263ec40b884bd097e2de45328a4f084a386a5bcc21d09360e042b08a46958f167c5c74a378382118c26cc4991f650f360b884d8875f0f3448041c189321b1c35f81fb040612f40e081e115c2257456384eb146e1aa4205861b1386258c1d7894a963708741998afe946f070451b8ad4958f126410181fb0382078456a895f146f072c0e48ac692bb12f424fc55b14fa29c424f895e8ab72c6c4b2849b12b907060e084990ab628dc5bc8b8f82522d525bcc4bd093207042ad8a371b6612f4498844f097a2c6c24c84bf16f2126c2be8a5d175e109434589b1148d2de60fd820303c6259258dc49d094229da589c4bd15bf3be45094a378d8e1afc22786a48ab728dc25e84bf0ab528de0e08b47093207ec10184bd097e11e45398a7114ba109451b8a770942078c4ae4a37897a29c453384990d8e1afc352861b141629d41d78a46938712f47e749319386126c4e541c189321b1c35f859f03821aa2275c42512c21274539434b89de139c2ce41c18aee12f425f8d7f09321b3c363820b03f6080c284859d03c613ac2778569168a3b5c1ad84491b26070456a816304760b041a58b7b1636072c498434b86961b1c101835b153211e424e8b1f12632504491827712610d2e363820306b612f44ae89c3146e27840e582771625070624c81fb0406078c25e84bf1afe14cc1a581c115be2de45c981cb1e55070624c81fb0406078c570840903812b8625e84bf14ba297c24e8958838307041f38ae2838312640fd820303c6070454cc4bd14e2257c23c81cb16f9070629981c107ce2e8a0e0c4bd097e11e4539895d14ba16ac0e08d8486971b1c101835b093207ec0f184b3097e2a645708b7b16362e745c781cb12b625044af895912c211b41a586e5084a16ac69a50758a1616727b5c04d1eab013c0734f1580263daa205c40b12b5201e2838f54878b157c78a83c484ff17fc27e86890ab218b44038d2b0eb209fa82ec5111cc53c6617681851e3141460998440a06f140434386f91b313be677c8a0ca06716ec2188e42a0431c34789500b950e3c7617c83409a4f27c46938f1ca00305bc0b8854280c7019c0314e218dca38827fdc0b30ae60a4a790cf21080615bc3554ff188662c127f4c23b0a5214940b14fe781f6009a7edc0cd15d93d561378d9082bf175463f40018002002c0af4f259eaa0f2a3ccc133088515160528f248a871e6472b44cf8a8a133c2a145278a4e40ca6accd371ab12e561978b948033006484f4fc380323fc2759c0191d650a1600c82849f7b0064828466f803219ba7aec019206d06be00c81ae9cf3006473c4e458032391279bc0191f79390600c8e409cf7006473d4bad80322eb20d0c0190341092600c82488a6f006429b485b8032216a48dc01912353bde00c8ef6850700641414eeb80323baa123c019048d170600c85c09d33006474c4e3f803238fa6ecc0191bb1233e00c88ce8b8b00642e246af80321aba06ec01901b9348600c8d208103006404040278032009a279c01909e503d62c2907d204203d276cc68709a13b4e01983b49d3b1b142f9475b84021d6a37fc6dd0dfd0e7636e839c8f3b13fc3ce4d758da235d2749c66b20013a461118fda8abb1b8c2ae452b8a560f52728c5bd20ed38de2808a9c90e7088c4394e2784ce38da36dc6e90db5374e00c8dd297130e345c44dc19eba41122aec3390ab9067e19c819e9a730cbc7f448298c8620a2466c6dd1199074619681d09a1f0e0c74e4a578672295a126c38d04990d3624d834c98270d7c7fd4b9b81f63f9a5b2ce031a712c661998b9a960b03cc20e4b0186be0c6c83a4a59970e1f4440884db02e20b9c26c439d86ca0e72330c6611ca1219e7698a7a90cb3cdc3a0486386b20d542b8867e90c3238c2be88e690bf135434248598bc617a43cb4855806a3f0a429c42b111921360fb81ff03c521261bb8964908f1564422c02f1e21210652c8c12907f14041dc483d809e3ce241dc2251fc90626374818890730df44c3465d805e2c0232dc65d0cb61382310c6210c3a2c1241bc63d064a194a41ac6c30d5120ce19b900a8dff428c6e08d148de71bcc03e44f184364022274c3eb024d006600c885889b308745b24019803221521d7c223065e2bfa00fc6e10dfd00664228019003d0ea611280d11c4d00660b883330c76006442986e3043615741d48e9106661c8c408818b05de194a1d4c21b0dc60ccc1d483af073615843be878102a220443ea86530c3611ac24c84af1a2a20fa1d6c2ef1631009666c831680330064426886710760ccc42f84f109d218d41d483af10a61b8c10d802508d60544749402584360ccc42f849910ca2c8426487d10e4620440c582ef217d008e110905c8033008c00c8d0f10a5006601184f109d218d4012883910a61b7400c402580461b5c311885306ee215431d8edd119a205c3c18785106d008e41988531422) (q (ReplayFast.packedGroup 6 0x1e2437a8121167a13a40298b4f0096280c54b86510f0e34c45aa80e70076014c25e84bf1f322cfc597840904da3cbc80f8b0c82430f74073405389d2039c1f58b4f09f60f741f48b91153601b41cd8055169612cc22e8ae3006a048422d844b07722e945d187870f221e342fe81330de21eb438f87eb0882414c0b0879f201a11bc0cb8211031e1c843de86fd1c56014c20687d68417298c45b842714f5081e28f873683f70fac073419382122082090c39b00aa2d2c6f68ba308a63ee45d284c116c1039e073805508962d2a073c19301ce2dbc02a8b4b097a0e6c26c819301ce2dd42fe845916d2140422e840b107e1e343f5862d0cf21dac56c40e7871601545a584590676150426c8121169e130c13080e711a61c2c328879112fa2e32090c54103261b3c10386bf0d9a141c1f38121131217c41908dd10629048626c805516961164225845d07161b1c19d8541041607ec0908889021221ac43a833710dd22261cd8abb15922b3456188ac8d8f0e6c5718ba51746404c5c2438b80aa2d2c22e833b030a2b5219dc4d915720cec5a7838b0ca2136455c805516961164225840b156617f4363433b89b22ae42a0839b00aa2d2c10581fb097e1164225845d08162aac5598a9f0a0204cc2fe83e711d61b1c0938ab106760ce4444898f084e2632456c5011ee1150602a8b4b0896116426c81930736081c3668a1111ba0c541348b4f0986194455c8b8d175604cc55a4193868a096413784c304ca01442748b4f09f600d41d0822700960c641cd8055169612cc5518a951ed613645ac883f15de1e1c3c8878d0f1234943d6871f0e161fac37a8765150e01f42a0853f0b5a038c31e818102fa19346a686ef02c2112c0c98b471ad6403432f905289d313a459d47c9854619fc2728da68f8b0a8c6d4476b82661e4438f90b502c11ce6099880c8da717f425144c18a021302363c39b1556357455c43f38de2089c3df83f3121d066e0cd824c8ac32e0c72b44e980aa11645a5439b873613645ac439b87360bbc59a439b89d20e6c56a44e989d22cba275c0131d5513a602a8b4b09d2119c2758ad489d30c64366820709d208ec18a8cf489d3158427482ed05d62b6c2408af68ccb004c12944e98ac22c2424084e915d5158626184eb85da1364274c2e91701136602a845b169513061738ddc81cf0984016807d0306039a240c50704d2364223cc0770005102e2058035005e2a7a205cadd005a2aaa1d6c2fb20750e6e403838a863700d46f742c5806a0584101cda307690786084877a838312f45b18fa11751067631684dd1b2906361ec853080ab015425e819d03c2120202ac499033a070436386bf0d52186c02a86ab0b2a12f40fd8203058a118c0f18ae10816270c2758b1b03190b1625e84bf14ce29745058a73084a13a20f0c49903f6080c36386bf075a07060ce8055093207ec10184bd097e156c7d88b131c9e078c0a883af043a05c40e0818b0e461df43e886db1daa394c53284271171070625e84c1033b07044ae8a49141a078451c835f033a12f453884990d8e1afc25f8b7d0d5611e47cc8b7a83c329240ce8a0d097a29c410181c112ba257c6df83751f921b4a0e0c19d097a29c424c81fb040612fc0f28d7f03c22d1a0ceca491f721f1451c8a0d14d20e240e0835f14f618ec371819d0ef20e6c13ac21b1205067625e8a71033a199425f8a5f041612cc3b58739069e16ac2d9827514f238144f141c1840e1b3418c8313144a0c6c506405580aa070450641e188f22cfa0e0c49909b207043c9846b1cc6141c1c541c1858a1afc363849909b21a944ae81c103f6080c2b081e11cc6139c7d345618d9e1afc6d385070bd9136624c84d90ac11b4e5bd847916f9158616286c70d7e1264355895c89b307ec1018fad1f760782162c0550382136428485610f8a0b1427786310b410b1636982c514491f16363820306b11b4e28486d30d8e081c35f86cd062e3fa46ec8634858b271451c8367058a2d6a2b0cf9d097a3e8424c81fb0406078c25e84bf1f3201544e2895f06fe2b6c54c8b7a89b3015448184d914fa29a453d8a490c762332274c61b163629d202ac05515c212f4240840b138613a40b8820b03f61ba41968e2912462d741b98423084e2e9c725887e89d33f4c4a544819f6e231a02ac4bd00aa1204260c3af162612f419686da890b416c52688f3066627ea02ac481097a0154498448189321b1c35f81fb04060eb6354846303c5015627480550dc2070410584bd097e0eb42408fb1075e1b6c589863b02e208741b98b99119a1e145148a7714ca121472889e0875b1b3c35f89c1136e269c46c907304461b841e683ad15fd120633c86e1036a12f425f848114ce297448084a5148e282c31d8171043a1f143e4837317322d7452b85611a4a1c2c5b58427005a2a1c7aa807a89031b3c10586bf097a12fc2408e051ca203d41a08b6d08f22dbc2a68fb908a217b476490850981120624c86c70d7e07ec46d848111e638544778e751b7a285435544818dc212fc10e84811412281c4fd863b02e228da240c21d071e1b8425f8979132a18ec0b888ad1486229407585b309022aa2456c1710c7608743708d671a5e121445649959f562d74522497992f229141b98b3492f3087437084350d9e082c35f81fb0be6049c2998d4291b71b8410581fb097e) (ReplayFast.packedGroup 6 0x2c41ff4b3f80ca094a066c0c7019a009a59ec9890245268e12c8435167a152c4d14b3d886a09644188b3b8a1a268a48ec37d12392cd60b88e4692570ddc1ba892a87331b8c1cc4b2f938a26c44db41b784a206da2f5c6b90d8a17aa2e4c29915821724286843513452ca627c8858963f06bc2484b1383fa02d46904b0f92ae24d41bd893c961b0d841bc894095ef0d6c0d486d506ad19de33b8af696130e4c690802701ce052418b453d835e410a1fac4fb07ea14f2583c5451c592a5e54b8a4e95ef37dc24a4a9d8722039a2afcc3b18da3094635855f18d1172621a85c90bdd10be2178a9c90b3097c42c4665846608c427186648f5700b478c44b98f563662216c409085a12e479747959b9e40ea2e4c5c905322b04559455f8abe1e52575c4ff0d0e40aa3cac0a108121e540e24ae7809e013461c4ae3941a042c4fd4ae191a2266c4cf866913152b766428bc304be309a4e9cbe718ea0a8463248c99192274c5f14adb802638d2560cac11e2e3c0a56cc29920ae28ac1b78a4e95ab01ac73c4acf84962b22566cbf505423312565cf1702451abe1c286ae92af0dcc1bf838112ad2b262c5859101ba29ca563c4fb09ee325a562ceeb159d0a7e61d8c75053e2f9a561c8f3149a3bcc5224ac18116406a55ecb0718d10c8e1918f289577190c1894ab99d8234f255ac643062d28a61d68a288b9310d42e44445888a12c2559c5071b012ac636f86569557141c73142578a4a095a554c4870b39151601e854495471b0c5514449828e1122551c5750c852a7e37585ec953714c4279459b8a123d0c2cd440d881a036a54cc3ad1d892a5e4fd88f32166293253bca770da9047e0fc8209023d2a5635c8e9c95230eb46d548bf917e2842127c065049d06ce53a840d036529de186830704e529d608d811501cd29ce321812094cb234448b8155130124c61188233002624c2531cb451d41297609081b70c86095252bc14f004d19c62b2867109e5291e2778294946f109c5214a29881611aa513cb6507d9285601f8afc86470c8c1958a1e8c8b14347c346438c8a190c2794a0b8a362f824f4c1af092915be2b7812093c304d415d48978ad213ca436c86d112e3bbc44c48bf91c6285c21f8a189107230445f8d0f1105277628685a0938739b415f4999975a0d6a163c65109f20b1a0c6c18d01b9265e74a9068932b191c23d498f87ce048a469c51b11a526360588f8492f30e8c1d28cf092bb1bac79b86a69263138c12a49278176252a487c23b04a20cec186848709e523be258866f1bed23ae11d825101ce348412b486f8a1a21ba46dc4ff0f5620220f1c1f703c5234e01a886a919b41e42c247bd8a1216842c886eb097e1a5c3de48ad8a3221aa444c2d109e521be84e859c90d713ec573485d89f63e4454e4859809a146c7ad47c1881a035a003c4fb0812001c1dc47bd836e13ca3d3c141004d1e7e343868d19111e5e06e86a4851b0b2c14680268ed706bc24947278cde123a002c005088713742a8844308ee1012390c3a3074e3272386cf3b101a1c3236ac33b05ad1b3e33784948d9b20b47128fa08d8f06b40d4802686470c8c19c8a268d7f0e6c76b46af86f22812334cb871ad212da032c06500c2039a2dfc1ff1afa334c2df841e8c4313e41dc45f185463eea2bfc5fd20a1078601781e08ac709840c1454189f2348a294c03b2101149e1738abc8a471f046d1883e807300e425944e981fa2a12031c40107fe15bc249404b8096018a26cc04b1d2d130e0258526897f012c42c44bd80963fda259c04b168503fe02580fe890f012c2b1447b80964292147c04b051d114e0258726881b012c79f440b8096382a1d6c04b0f2d095e02582568737012c3d3438b8096148a19dc04b1cd109760258e84828f012c0a3423580963a62106c04b1cd5016e025805a83f7012c33441b7809614a20b1c04b0d5d05860258d488243012c36a40e78096083205fc04b03aa2d0a002c00d000a02fa02ac12f036e0582029c4d507ed012e02581fb0985012e0fd804a80a31374316404b80a213a401a8b4f1d5a1e2c3f8812107de3f247cd8ddb0096097402a84e909f6014c0738163046a07045d7909316e508d60738ac521262b320b1c0e7090e424c587404b8242376c7cd83ef00a613a401a8b4f1d5a1e2c3f884fb02c6012c5d78acd090e07062ea8d54809701542748035169e3ab43c687eb0ca21e7c2fe804a80ab04846ed8f9b1f9213a401a8b4f1d5a1e2c3f88051046a0154025c1211f36014c2748035169e3ab43c486f509f6012c1cd853d1efa17542ff81c080ab13a427d8055169614ec2258acb163e35545d4423582420fbc2748035169e3ab43c687eb0f221c7c3c387ad09f6039c036839b026617f46a29053201a37b482882111c5605c47114121967e0484073803b0d9e1afc02984230bd613a401a8b4f1d5a1e2c3f887890dea13ec025805104b20e8425f8b550baa2a442ab857f0a7a0a6411a84e30a1e3f445ac8b3d0c42102442e412189d200d45a78ead0f221c44028825901ce2cfc4c4901d15820a6404b8ea716690146274803500a207ec7568b4e80a307ec09087890dea1e1c3ac84e9169e012c27d853f00a62d3c2ea80e7073601545a5833b04da099c5aa8b59165e014435184531ea62d1c1d68b28867712fc4938052832f0ce423d412183f6))) (q (q (ReplayFast.packedGroup 6 0x31b463484ff005e34246cc851f0f0e1e2c37887f1079607142c184071e4e31aa6c9c3e7156604746a289d311192ace2a68ab29b0b00cc7ca4b138ab23e52529c205162523ee52988fb11e9294e199832d14a536065248a7b14fa22cc7fc8a6896f3079c5a1cfad0d592b666df8f97168526fe0fa8fe4884f27144df8427111923ee197891091db2b6457d404b82ca0754025802690d3111c45d485f8772217c435470d8442085c434468589fe1a146cc440b98ce2cb45e08c2518da2f9c61d83a108160cec017804d11ca31bc3868c5286df2de447d836f11d925ee1c08373149d14fe6e1853e8e2b18c431984f2898f131c38a810f1d02038c4bd4d7d81a6032c72240f98b7a03e26bdc28909e535a669080a9051615d26b1c03f1b19353663688e5111905160a282d69a93098456640fb883e03ec71a4d4591ca31b26a1c5d5099d35061c584f29a47190c18a4d0f89fe1c92160c5c7058133be08e80d8858303f41604c139cba13ca5c9c07711652de61bd836111e1191e09084c30c8d2b063218310901f325c63c82a117d518be27d84ff19dd18a64078a4a89a718bc26986289547146c1dd4a558b5a387a502ca050afa280251ec14505b128be29b8418889312c4224846a873f40241cf873b151d27ae7ff8a4e937b0d7c1bb8a3c92b328bc1b58a5490930d7c1bb810b14811e5651d8a4b06ca2a02302cadf15c513662128a5a85930b244fd893706fa284a1c1c0211726039a164c2c9149e0e0c4a542c986ea21220e0c69d0d2e29ca0d7c1fd209504ae6098c72806f0fac01b4119835e125a046c5d51981020e2ea8c1680bf1754647403787ca00da02ec6cb154500e62718de8806f40440e0803702260464041879506862cb46398c6709f627ac0688039181200d46328e3f0256051c0a28c6f18a60ee430282e30f0e1d6416487c520d500de1f490110f2a0d0c6338ac118e613ec0e08037011a0174612805f18d22cb44de80d509b2302401a83b90f0e1bc44ac84070f7d114e16c84ed08a51e564f5839305f207045bc80830232044c0688039068a40446398c67181213ec01a8c651c7e051c0a28c6f18a60ee4171879499e3302c64482e718a9327660882ef196d2de60e08037011a01744de8d2116f20d14831830f1c8a0b643618f1f03821f142444b4b806a37c20a2c145169530e6554859e9827175463a4be387260c8459644d9806e07540ec84d897c3302c63c8c890a4631525c9c317035a3f1a5b9c97f0312260a54ecc15198e0b9c62f48f999d218342b7c149028a2a7416a41c187d240440e0834518d907061f283eb0ade04041a28f9f20220f740e0456f868a0f742b784072022319c5f38c7318d200cc27d83b90f0e1bc43df88f9184915be5b98a608ad715ac2b74a6194c22e4a5d7c2cf062d2eb66078ca505de31ea5c2cb85006a00cc5ee4bab9e863f7a530cd7b116a109c5304a07940e283c2128a0c97530ce47664959a022256214bc41b08323b440fb8205052d2e9e351859a974b21c4482842b12052e8e507889508562832539c39314e52e467ab8b9092eb1614155479d9b9e149a25cc8d9204e25d20e0cc7517ce319c6368c730f3a00cc6cc85d50f1612e43f881c1080e161461d4b9d8d1a073481a495998da25646394b9998ea31b42ea8c72972722cc52f842914f1214e4e3885313892e46686904d1e6919a64e488d9136e19a44e24b8f8d961b1430c8536971b14dc20f45c18b820afa5c2cbeb006230325bac99d111610ac4cd49599d8e259c5ba853b14c2109c53c428392c22564212895e81f303e41414b8392c2292c53c8de315012e0680b89609553142434e8aa896ff323c62d8cb70a4630423d4c4e30f512df63218e4496f713bc8384b79802e37325bac8b50a7622da5b9c3e915812dbe181833b16a921be08e886e838313dc0e0427f85ca09fa1e2c29b078929663708a58927f086c49f49579dc2269a490c9571241188601a86208a4700d429140558062015241bc6e3106d0a16272828496db0ce46a04a1585462852295c4291c1d019e033852a836f08ec0db4b6b844e2dfa557c501155d1dee017877a94b30ccc52c46b58dbe1ad25b4c38d1e9524fe2d6893e833308a40cc4b638dbe382240cc22310311bde12f86f696c3229451b8a4896b329f4524836514712d562c98e41119e14c2560cf9f204926f600a8d62911306a4444479d97ce31b46338c6918ea1e74635460b8c1a182a4b7c96f16aa0ddc1be89389063293c250894a886b3484189411d886a20c408e80cf1582152c11b4831937a20c221ac435137a409409149bd937a2d625adc55b18e12d6608e8593158210d4709812296ab27fc1c1895092df25bc52a837514352d3e6dc81d0952f2c8454b46918c461b5c348435d94f628341978a48850f0a1c1ae488991120d6a5a5c14901cd2d1e5268623149d1c3609d870c928b06a453a467d928a19f44ff8369145d19f633e837513e925164a8867d12892b3e337861891130a244448358937b0aa408e49a99826425a495c21d11e517266fb84b0823b17244954117823a045c07349a58dd608ec1288ace8b9315342e4491d935224744d24973831225ca495c435168d2486495892113792d1e2f78b4715951a3e1bb868e968f022c2e449a385de32622e4c5c9134625d25a2c6eb0d55182e305814e9687) (ReplayFast.packedGroup 6 0x34ec0f981ff035a0c1c0358b08887b18ec0b8843d08e9276628585770b1e0ed4321845907be0f5c2268eb71b9e14c47e182cd059e107c53089d918fd2bb6062850b15d937761eb8530997b2f3c0848bf28bb320d42ec474998c632f462587491959374e23080c49b9f20d429885d89b9b2dec78d8a2f14c1356604b8b6a9a3f13ec68f441f81ee107a6a6c39105a503160628d1d84da00da045c08b006d2db634e8d4c928b0e444a248878f3a12f2441c249161121b645288b716da22ba025c1d900950f164368a10859b0b341e242979e6a0a5a43cc41f0b7e078a062c34504de031210bc8871136123443c8217113121d64418874842f085c2664cd392b6258c4638b1b12bd32765068a0f14aa273a5a9c015046d2bde752897c95db0a946e940c5854a0312562caf9158a2bb2500ca55140118860c486209547283c44a897393f63a4450640c585520312478c1ff03e611223cec03d1d4207ac09f83548f2b41b41a047399d423fbc09e813f14e9188646f83cd13f903163108bab018a188434b869d0b1e1c540db89b502462be46df883b084604042bb83191b9e3772310c621018a2be441d850d06820d1417c859904ca397425e8de88c43031457c883b02462c8c6df87390b1e1434211857706320d041ec86431ba60d141328317105a1c846e786208e73031457c883b0a1a2c8c22e8f2d1f4620d47da472784ca3472310cc7b170a32246058be9190a2f0c61e8c791902188402787388bb33f0c06e861887a72ddc6ee41c19912302c6428c7918aa13e43ce83b8818b07045d580c4878b2d4c6a3420f990a2f0c63c8aa3184d03160e08f490aee0c6428685991e363fd42b280c5041e06d40f38dd9091212641e283410dda0e4c0908307050a2dfc3ca8ba2850b3afc21b420f92661bb41a08121060e0d5c10740c58532117422880431e5a1c9c14283d3036a059466c84891a320c641a082f9078a03145ac8605011e23c4013821d173610dc2ec43d39b6a2224107c4bd078907062cb858f041e1a740e0834107da0e4c6a6420f8b2e083c1da8dd3078a0c642bb89d91b7e06b447488c506820d14116826512e60fb46e682cb1f860f4c01349d990f6373a4b9c319084610dc49788e91b7e0b2c18281ad15ed0f166428bc318f225f41a08787068a0be46928265150e309a1dac4af03cd0aee64e8c7e841f165c0218f2d0576117441a8eb708a2163c14c857706320d0417c8de3036a39d468c8cd913de37a44b980c5011e41642ec820f078a0792062c0c5177a2ec46ac8bc4818b0ed464a8c29187e2fac543802b018a3c4a1dac02f076a1e1c3c88d250e22030c5ef8a8717e9176620e8a610bb10f1673c8cd3173629846588caf191e2fbc6218bcb194e00bc1e2497388460f644ec89729bd332245f48c85178631e46138e370c4f189c5434de39f4636d409e83169bbb0a645f48c85178630f463c809509f61dea6edcefb156924ce4998b32956b3d0c55a83409bb307fc0fb81de9ba70d141a0822d04ca26a685b89a8958b05940b38ac485770aec2e282b90d961b146e9814120092ebe6e982bc815b02b47c249a98b8a0ae41028baf1ba525266d78ec48eb70c1418383530eb6039a499c391097923c684c835f06ee23c225ec4bd126625244d44dd79fda22923cacb590f2a21246eb487390e61a3a39cc7390f0d03de07b8fe692e725cc0b381e6945727ec4a583691455375e21588a490f72e8c33e8a31085621ec45249d9841e17664ec85d913a9373e462892e9b9b0b344744a3f883e03dc82c44d994d6136453441c18c6210dc0e0834093b3292c4ed8a55149117661af81890bb127560c489d48bb327642ec8a3e93ab28642ec89d0925f28c433e81891c3e16b44e689d506d224ba41ac6bb1069370e6eb8f989b7b06dc7e14db38a2e387c5004da3907e14047674d93871635da6bdc61509110d4e07383531479351e690831695ef2e6c0134a41803a3cc23dcc7b91de525666a388ba8d6b25641bb835f148117662d685d8891b14ec35a414b8296123225eca13126e0dc44f94145828a0b5427684bc828b0d6c57b81ff09da05120e0c537038135667698d5380663d0269bcd371cad3536318869709863f0a2b7c56f05ad1f0626184f28cdf07643e041db83b6075c07f44978cde125a586c9b7031227124a3cb0d128e252a493c927136e145c4e249279a7a145c493453f809a146c29f4d3d916602ec4af4c4f8862354a609c5590aae313a5dbc3fb0c8508361068d7b12ed2e7601a802f176d2dde5f48c7f02122f0a56acb7709a125de1068c128f57194427c87aa92e733647f28d1915a9249e49388a48bcf293c0c48a7c8bcb25cc4bb41c59912321c3438c82826b0714139813488172f740848c10826b404409a41c5826a15348084135826a07144dd85cb18ce2f046128c7317ce00ac84641c5826a09cc5ce4135838a179c2f085e50a8e04d469e8d4d0532102c7204d4d838a179c69e8547026a04746a6829b97ce30ec14d8c649a7b15345cec989038904d60e285e50a0617842b484f3054a04d25c8c0b3172104d609a820d03fe06b469e8eca838b07142f78423137609cc57041c587ce07146a28d93053204742e58c65114a22cc63a8be7173a042a0e2c3e7038921f66ac87be8b073fac7fe887c838b364c14c85cb07b6319c5e08c2518ea)) (q (ReplayFast.packedGroup 6 0x2d68088345093211742378ae2804b009413680b5078b12141a6c2c918c9092e2468a10816b009413680b5069a02d407e802507d20f7425582a90b1a376454283fd090a0a94133855e816b03f42a6802507d22a541ee8089010a163422e845102ce1dac0658d19150a0ff415280b4804b03f42a6802507be2a54553844d07ae0efc23084590b9615dc1258319078a0f4c154847b16ee12f44b78eed0ab50f4e4628583200621d41e9868f114e20c435943d390ee22f21e2c02508b211841a6c2a903cd092e12c82a903ce092c6a2858317f633745eb8ce119ae00ac27c8b1684972374454835d0f7611ec3b5855a804b009407e854d0b1a164c11682a505520f14499824b04ca0d04321834d152a0f4c25e8f97059a23c41ad434d8b26163432185e90bc60f642ec853116aa0d34514424b878a0aa4152822d01fa085c63284bd12de3e5c2588b5a842f1534139858d0b2623741258e411052085c1f683d31baa12f44c89032842f17a42f1843114e6243c3e58216878b0aa4152802501fa15342c685930aee06bc0f38499088a0c6413283410c860c5c2ec8a9507da12241e083c507a619844f543c5942236e435f83d316b208846ff87d10f6a14f41e245d9872617a42f183d916dd111601282a9088a11bc46e81e709322b8a222c0fd0a9a09cc15280250552079c2558499045a16342c9857704963904338882910f60ff421884851a8a176435f43c591be3bcc4fe434d89621114567402581fa0d34012854d152a2a9c152826506320aa4228845d02a20d046f1848911760f1434a83d30d6a11ec4de86da8d2b15dc45288b710e622e22ecc8a510e222dc34a88b8878b0f1456f847b997a32c2012c0fd069a099422e854d0bd2178c1ec8341055216342c983930c86378c5b78024869b0aa4152845108ba054407e854d0b1a164c14c82730bb2346423d8a9507da122445d8dd5208e0fbc44884851a8a228445288b911660d344584891890a35141e2447b8a9a17a42f1847a8bb336d47d1813f027a2aec1aa88dd0a1511ee139845d08f62244169447b88f623742ec48918496243a35fc6bf1131212646e8cda8cc321241e9453d8216198220fc3ed097604d2010cdc30a7a14dc20f8b8d040a008243dcdd901691d0e43d8dd31b851bfe31886970d3a36f235fc893113a1bfc4484661943627fc4fa8b590cc119de1c9867684031afc78a40bf840202fa030c74300c121a62c28ad884ff0a7413f436786ce26aa2b6c4ab10d10ade2b682b6925b121454b491f8d7629da0d9c11b036522ae1d18f248cef1bac56440bf83e602fa2d4c0a91e4106c60d886768b4f169c2d48736910b140c2a484f290f7294c69146718ce212221e8c3d1083d17666328be718e207342ec42178c86085a1e3c015078d0d9e1b98367070228ca0b3c16702ca009a386c38119110b5e49c893b05ae24b2285c4bd18c90b4e0a082d288f72aec0fe89be85a7021c6bd82d2861f251c48f421794a60c4a07ec2171f3a03f216bc5ad05ae387a07ec21701fa38c216bc21d0e190b5616b82d5029236fa07ec0fd1156085c28680fd1746142c462859d1f0e39b42bb847b1a760c3c18c826513c22752187cba3118a15dc64e8245061e08144e1447b81fa085c286859f0472005c7c387930a160d2c16c8f971b7e07fc5d188c50b3e15dc7d0846b08f6270c64e40fd842e14342ce85670472005c7c38e6d0a160d2c2bb89cd11ba0d0416b8c1b1a7621ec666843710f6231444280fd125d273628582170a1a167c462859d0472005c7c38793069615dc237831904ca17144e68d3b19e221ec49749cd85b237347cb86a11f5d2216142841d14c20aea2ccc0bb134d11ee24c8393174623142bb830d08f612142d28aec856f0adc726450b9e2e085c7ce8217076a167a10bc50b042e0a94442850d0b32159424482a916f627347eb89f7090a2a8a4fbc485117d27365bd8f490aee079c6ec8499003211bc5d18485139a2d646324163847609440b1425580ca09524e6c51713ee27345b988929aa741ec3c34a01942627ec1b289f293ab27544e68a0113fd2dce2d68e06910b142c44249ed87b609ca442c2170552221423083b4910b085c15282a9053206d424285d998762f9c63b8c671aa638da10bc5770a1617647d2846f1746404410b901116e51766285888513da11bc11682a5045e11740f58db508a23ae409f824b06aa176425e848518c9374e32184f30a6e152412583cf0a61285e338835a93db231428588851d522e8c2bb8c9c927f038c5b448858a1615dc152822d127e22142378577110a23740f588be910b2e8c442493f9c0610dc53088dd18d922ae46e8aa288df22ac2374935886e298463648c185ae222416a48bf98ca31dc1728c52915722ac60c82e9191122ae17582ed1815123649a8339118511be6328c7705de302210bca11141a1b8410b8e110fa212343da88bf142e238c779846f00ee37d2442c8e113da27ec4e7893f141d21de44288ab10ee157446045c38ec61c0a0d1c3cf0b86106205ac1a3016937361c98307090d36ce12f8c02804300840a784470805142e06283e30a152bb66d98a0c80c3106420d80611e65142e285834493b30f7c062450b9ba60314285831915da09941a0804505520a9413689d920921664529845907be0f5c0f38dcf1b9a12f463f4dcf9cba) (ReplayFast.packedGroup 6 0xbb47a244678d761b0c73884670d4d0e5e6a9897c8703140437c42c193463032148ca7b16c6297a10bceed1b760a54339848e841f38fc59141e38d8a2a6a0edcc99187e315c13f8c9683af308c61a8c3704fe30820d8cc831986330462e827f188903e63ae839681af035c0c6845d01f21bac35281579e6e3f8207cc18d068a15342f780f901ae06c41f48423068a1534228845d0632345c0a082591f46256410740f9831a0d142a68fe101ae06c40a082c307b20fa4218842308a211740a883190682345c182822d1f4603e44ac81d7054635fc24486050cc20bc44bc84c50ec20d343ea81db02ae29f20edce530db5075e1558d1900d639ec3028661098a321c3cf85e682af278c42b8a7b14d2240c0ab8a5e8363108c1a280d708a211740d883410a9a05442e5818d0632398c132804309ca3f8477a8de3062e2ae423d8ab7052233646b9860706ce320c6438c8918f2304c57541b187b2153406b845108ba06347f08ef50c3208bc42d8341045a09946f18531062e13cc6b48cd881af035c0c685ef023315341a240d786820f9c08c8431031a3f8477a80d70362036456981db03ae1bac5c541d78846075a0edc5bd0f2a00fc75941d79afe03641a281d708d642b436681e283af3c5406c8393063212640eb81db060a218c10b41b1831a0f9c7f0834504b20f6408c84230b960c640d886eb0d4a12642578b85124e0b020d8c0d7031a0f9c7f083e90232108c1a28259063206c41ce81a506b2345c107c6690c0a179c1c0870d0c46083a1cec49f0cdd06c60d881e70932085e47684c4836312f424f84c481af06341f38fe10232085c0d880d9095638bc054803f01ad085e3758e92836310c40d8818d086204642b682170b0a23241ce42178ce211ac36682168adb12ac0f341b19f2e16140d841af807e08da0d3c25f198d04660c683e71fc228840c683e702320d1477a8fe106820f641f48423063206bc06580d31a421a3c23581a71f42078e1328316834f069c2b6802703c60922347c4ab09320a8c24484c50cc218120d7c18d07ce046477a83d907d2079c24c84ab035d1316302892d098a29c44598a7b149229f410c865f0d2106be1a28341063206bc6ec82ab04ca092411683171cf61814330892d1b0119864de89ea82330f9c0c68fe114421984347818d07ce0d043308f1f1fc2046423586cd05f219bc24f8e2513d212f401481c082333c7c22581190d1f02a401f80d4823312c401f81188cc306341f38fe1144206341f38ef51fc210c43308671893219be164892d141a257c53d8a49169e240a330c46b068a0d0415582650b0a1b34164831703fa12542d9c49f1905055e1c785b302ad13164818909098a241a310c8a5021622ca263c221098d130e5de8bc317aa09fc5df42d599e6340c6808cd104fe3142160cbed17ea22b45f5418d85aa09b4010818d058218842cd86970d3a2e9c28483410726118c31886610986171444b830711d2369c0f38841061e2ddc43f466185820b5413783ec8937091475842d78d5e2c3a160c62109361a8c284861b031a008423183410726369c16084230aee079c4208cd305ad191e6848aee8c43063407e45e997ba2fe41738be48937063424d439d9392272c46c89ad136e22344e089c51a5e0e720d1cd4d0da9063616a81a30dd640cc2c8854d004208e4009818d0bc63f2a0c6c2d503461bac2c8854d04ca06342c58a730681063636186c5031a2a520d1c2d50a9a068c2f483ed0d7600841a086831e9a143413285a1112e08e42b38013002e0f5482381ff040a0c5c72e82d88347008416a854d1f3a068a303ca111b721884506456581b200f433741a386820be43418ec51e9a14346d385a1112e2e142b28dcd06ae068a2ecc0630921171624387c08b27224c08588988b1b2a5435445838a121a0c31a455b978a04245f5453d8aca191a160c509086e3e1c5548309058112fe5ea8ef1186d126e010859e87a70c3c59943d19762097c5ef42d5804238c210bc1e710820c3c5f041a391da070201cc01d07a1009625088b8804300e401080250a121bfc31882a50b8905861ef83d70835008601c821702c20aa415280250b1e1424010888504e209a43068daf158223741f38d45112a227c4528b01114102166298c6505c63022010c161004a00e415282a9045a085c1e98e27010a163c2ca83dd07d21a8c284871508c618c4227874311ba0b546368021034629821e9c6ff04e5085e01280390b2a117c0624161855200e42ca80251bfa0584351884103ce1a7434b8be32022364c6048c73170229920b0cdad018900e60128039175502261f581348073009422f849b0b1a0094227846308b63b14304803902c2022423d8216862339e452b42179d8a181c28481bb054a0aa4133894903ce0c4425e849f109105860128ec5093615dc09a82a5055208b411d81e7042e09441e984bf1a8900e60128ec50c12181c01c849b006e04d411d825102c212fc20f82a5144d126e0128463004a142476283450a9a126c54a845b0a7a09946ed81fd215a35c424f453d8a1206ec1328ddb03fa42b41ac84bd1905126e01285e90bc63c3c54c448d88be0fb2012c0250b2a03f223dc4930ed6123c058881d08010d3624d88b2816b27ec6d28a0c804b02d40129011068a0d3205ac2a9016911160b28162816b009405a8fa503cd))))) (q (q (q (ReplayFast.packedGroup 6 0x1e242816518ce0f8424281a1007218bc0038465095a034430d82990cf2143c50a81af1cea096417b85d518da30ec1f48559108a2f0217bca0f14f2292c51d885f06be00d417b875d0f0912b601c82990cf2172c268850f035e1fbc2f782590dea0f647ac8c6888cb001c242803907c219e42318c1d006a0a64788855905463132003c4850072068431782990cf206d40038c010066119467285a7095a3132003c1a10556121401c81a10c5e0a6433c81b50da2161c3f687f30de21e3c4be869908ca2ecc1f48bff000e0f745fe44ad895a15cc05981e708a227bc20146d18aae1a6634c84af090a079c6718d0d08a227ba34cc3e1093215b623181e68a9313fc2ea902888cb025c5498e6f1cc10f860d0902c86db099c01b431594c21c320d0c021011600840688ac482cb059401080d10342119448d8e4f07c22be20d0c165004203441da416588be40b206ec767153d00e634c902d0d3212bc738836d04de00e466c8269062a08b4138854903ce068415586d10e2a059446e828b004e2e6c49a403986da09bc36880d10d3212bc73887431afa23746b0893501a603741f3803881bb12bc0658167215a037406580d31cf2009c0b3856c8eb7375c52440dd8e861a642578e710a0a0db42a480dd0c1a09bc6be88c08e8709a41b647399a323e2a34cc02101a2022c4c7436d8d320344010836c8dff21e46bc436d8d321bfc1b6470d991e32d46088ca7006a2b9237fc505035d1b4e35d90b886db1a6435681dd0da203446b7854f1ae61d9c1f182990cf20f9c1ed841914c20db234ccd970769031e04580c6875b1a7c34c83ad1a811b4637585951e6e12bc35545139b2e09bc28946b9868209241a246b587ce09ca0d0ce4f01a20682358c6cb0da23adc5548d608cfb025c7a745a79e2639bc4f8440f826600b428c86f10f5a169c39b8f730f320fc4074840e896f34bc25b467384ee27ca322c37506e6248a0d0caf9034200da2b7c75b0add184e27384e314822d9a303c5d51ecd0e9e1d386d28b67047406b457198e230245f38c6718a6200463b4425843618ec19c884a873b1b942128e0d16c509d62b3906e82430e740904223844609d45244223844624aa2a2c08b1c71144e13482710269125e346858688930b9c574436f823a0632100c2a50c8907962ca80c48383070463c80351815031e1128af903c9015e03d8d331a9d007610080c7024600741b78f9d06de031c00e82590682099482e8ac51bc6119c16b8056873b15c4149436f823a2764063801d04ca08bc5628db51f460e74233836e873b0aac5c88143158a2c8c57c83411dd2125c1ce436f9bc60d0202ec05d062d031e0638201900e0072063cf17089200741b78a630a8a031c58a820102cd0dbe224801d01a2099411782a306de00f40f584eb162a0d046f183d508ce1ad444384b10b65112600e803d022a046c39c80bf01ce031c690834086df11841f6401d84de00721b6cc8f194e32dc6088cb50aae179a1b3ca0d06c306244fd43598baa2162160c45907d9097608e89d883670c0c2b740af860a02bc07341a9950615f453f401d85823c5c00e40a78ce6029c4a183611299029e1b683791459015e08083d90c0e2b9c5dd805717b10076160803f04ca0964080801d1d2a2c5405387930472138c272861903660b5c0d48767210e19fa0d9c22507361c1c6c341a985ae36fc18740a7803a3a54160826504b20404068822f0546029c0d481b3097a1bfc63f41b386b61b0c35c86c51bba25da0d4ce95020206a425e861883533e5c30083550962036e366846a814f1ab422c80d10d5a231424c82a31d2a36fc13282590632047408086190cfa28c41f686e5078237fc08587d10f6a2b0a00ec2c1007e099412c81010846045408d801d01b61e4c11c84e509ce06a433f8513014e421c362861905ae069412e83591a422bca0d4c4e7063204044da861905ae06a408e836715f60dbc5ac821d031228144ea41a99ec22bd412e40db87be0b0415180d1003a046c08a826504b2040430c84bd1f2e0344258846b08923e843098356803b0b0401f826504b2040435684af003a1e4c35880db014e36fc1878618803b0b040648265007e06a400e834083530b0415180c90ece046c08a803f04ca36fc47481a9123e0d041ec8882803b1ab425784a90236045469081b3003a19c458446ff9a2632146058c27178632240168b288583048c1ef811d058203142868577158a048c2118af904ca096418c810110de1ea47c388c5142e24bc30c46478d161e7c664460599821a2466142c19bf62b14132825902020b0435682c90c310b0613282590246126418c810115c618641608d0507b218145d6864700ae2ee237cc4fd09ee331a36ac51b04811afe72b8bc68ad715ac84846b5976e0172359c2651b510d2e1a587a913291abe0ff8f8d20710f5677483d48573099415182b88d4f30546d98bb48d2b15642f3440d807e1032348c069004d1a3e7c98b08816302c42004673937224941b189ae815f02bc1a88a47147919c635d86c31f8239c2261c4c317a519be682866f19f213f467b466f89ee13e467d46199786309c02686068c0b0b043028d0505de2bbc5da460798f22f0c79c8c848c0b2f5479c8cc68bcf13f42c38d511a950b5e49082d68b0b00fc06d456d889e053a16bc2d712391316247849e88f7) (q (ReplayFast.packedGroup 6 0x48c57c84851b7e0d7c5eb8cdd17f607141ef8cd4848f40440d08c6506be091c1528dbe848f008404582a915f1090629b8b04847b03c4123422997a2042465941dd825e08f402a41db83b61b9c36e8a8083b7292c36c8a4e83b300c475381c7001a056a0e2c4fb0389075e0048aee83ab35c47de4053812e00ac0848053172d071657780090ef506c67378d548347042439240ff8dd640cc2c5811d0b2203fc0c68f170b2a153411c8e631d12005c09a823b1baa09441f684230bc61ef44d281a311ba15c45f38499095e249a07fc45f08b20f7c06bc6eb0a9a1632032c3e30269014e69886f1009e102402983ca80b72b7c16a4047838a191c302403d942a00f422880471b5209947d68f171fde077435681d903aa398c27a8aab0f26053402d80e704fe23b47b0830507a5016e023814d040a159201ec0471f5a3c5c73184e71fde077402d8da9123200f424280d6807b05340ea81d900ca00f47b083d309121e9c18580a306a5035e81886ad1fae0d2202dc0471b5209b41f4826707ba016c05484850abd016e0a68fef03aa076402d8166808f0b7407f826d04ca201c154804717a6331461a8461192e01764be804b8f0e3494805404783620b7407f826d04ca201c12c82a30552053401e804717a230cc02e82f903b6032c0258ca11cae1d043c784612176325202ec34101fd011e0d882dd01fe035c1a084f704da0994403822f04b20a8c1548299029a00f417c81db03ba07640658e7302ce012c12480f7008e075c28d824100ba1cfc5de8bcf0fe2078e2ac849683af348427b8c21185630c411485590746146434682cd03c6351c0eb846715690b362fb8d5680bb053415482a303b6032c01e804b05f213dc40382270a362a1c3a0873d0f1e25f402e81e30bee185c39082cd09c2156462041db9bc6119c443405d85460aa40a6803d03ba07540658d211a8e017435d86cb08ce018c548845503b50b361e082a3007a26a440382a9029a05041838fa303c61834166902d0dda114a0f1c305060e3f5c6e781e3091106c616e80ff04da2f0c40382650682321461382f9150e0c843a040ff88c60aa407f8c65190e32240d88c5505c23fbc0ee86ad19061e7c50941b185ba08bc151803d0362050416e803d1d6a0b6441480cb078d03fe07f82a905a640b47d142d382820b7401e82d31d6a0b6425e80cb10510b4e16e822f054600f40d8cfa303aa032c16984451cba2df207fc2a301fe3d843ce40ff85520a8c07f833f097a07740d8864714250cfe8168fee86431e3c4be846118f10b766fe82a3055206bc27382dd010e3fbc0ee83d30d5a0cfc1909031069322fc83589f884ff32146438c89187a31e46408c270766146c13f42dd85ba11147f742dda0220d1417c81af09ea36b46cb8037178231cc6128c67150e00bc432427f874e1e1a12acc5f198a311c13f8cc6846b2ef41308c4681ff22fc16e82eb18c5035e06b85070a9a06ba06bcfef019607640ea834901ae0aa40a6803d1dea10d407f80371b5a06bc09a84e304a903fe1a48fef01960aa40ec81d5054611142f7814d105e09cc02c8235027a10c407f43498552201c77a80d7007a3fbc065844502c7351c1a040d78552058c4038fe102820a8c6da84891fb23e0c06b4163828205342308db503aa07640658163046a04d20a6c45d1e1a02dc230814d08c62d2436086c90d520e445ab8b2716162ccc172868b069227e2243cf511659111e50c811d1131103662b8c0d05ce32621e9c1a505a60d521a5c419056e106a058c08b1e2e02c40918f1701162be40538f1710761b341ef8fa308d502c6053856703f210cc0588f991b8621a42238eba85830f6434741fd87ce07e60458aca8383140431640b5823a41947b2833910cd029e05a8503014e04740cfc2691ba102d604581c11eee1a6c35080a7036e07047e185970b1e067c257808b05520a9457c8dbf08ba10cc0fc8423093211bc05a41f9823a23748088a73048a13b205ac35f0169070625786a1014e08ec128869b036e04742868f870b3a39b41a582f9121e34ec0e0419f814e08ec128808b023f00741a240a7823a047c0fc86a1095e12642bb808b118a0b041e9891904e63e1c2ce8e6d0a6635b485e81fd014e2ccc243856f0c6e41947b2819f10cd029e40289290996029a0fec3911b7e07cc0fe840d15f115be045856f061e36fc78b8af88adf0f9c63f43d3811600741c883d2858307e408f83450581070622c845d061e0702160c11d0f52022c08084591aee40444dd8c6918e62f0441e8c66823f07e4350869b011615bc08f82c108461a6c350856f0cb2165c2c7811f011626245918d23064226ec570411f811604746c98989023d196608e8459018915be045856f003a0aa408f456f811609cc1f38aca83f307e42b7808b13d915be04583d9167907e608e81f907b20f5c0628b3a83f3022c00e81f90412196219dc33b0add1a662b39074842b084410a88d68c5f1b1c6df4329904a0ca21b1cc6506bf28ac1b1894106be24da1b1c36306ea27ca275ca3f1f310cde1058b61066e259a1b8c2ed1f990d66084835886df0dbc06240bf84de363202cc4eb00b2004c05f81d900b5030e04a874b0e1e1fc47b680c306e227c22d3c26d003912b60328e0088cb04741f1818c872f09941a242f7998a2f4c1cb8ca2800f0684003848518e9) (ReplayFast.packedGroup 6 0x7ea073c48701cd11e621589b08807121c52e4287850e2ed21e8cbd3030a305a1c8c2e305ca30621c5c8f300ee262a19fc569040200842d040c18182287a16ecb19143d0b5e08e854d00423bd2162c1710dd238a2152c487071606dc13942558cf21a7434f8bd31786118c5da82a504aa0b1414e82a1177a17c45d842c5979e2ed45e181cb12463eec0f3425597a62f3c5e281cb105600d41dc878d0f8e129423b878b0fe20a6412a42a58f261a7c5e78bc308c62ed40e5869d17a61bac0b283e307be2f445e585d512c1095669f89f10b0e2f245de85510166100a121cac715dd050e25e814305ad07662f78a608223096401b8110834f0be40f4419d85de1a2419f411184b204446d68db1054a06745fa8f170f8a00fc6d48cc515ba311c77f82990ab2069c12a868905ba179c353419d854a044412c819d137636b40ec8cc506de38c20eccadd02220a94619804d04b236b46d8802f09fe0a841db87870f221e343c58d250e3e1c443f587f10186076435380431b2237f427381a70d120e446ca84d105ca135426e855318be189404381410dbe0be412182c502121d3a162c711000606d40b441d983b2071c23c42a5822209646d68db104be13ec4be878d0f161fac3f882a50d4e2b5c7d28dfd053230d40d38add0d12365426884dd0a761892152c11104b236b46d8897d0f161fc412f82a5034e0b145ef8f170f8a36a461a8add18420a6434482ef0ab2378429d8580858b0a940d3811104b236b46d88add12fa1e4438884fb005e0bbc0e382c5063600347f142a5822209646d68db112fa1e4438884fb04be143c74681af05320f442278c2f02662b740e3847910a90676130825b186504465e88259033a2f5477f803f07a23a3414c8dfd0d4e36b45e284fb02220a945e9411197a209645dc819d17aa3bfc01f83d11bfa1a9c56e82591b5a2f141db87910e221c7c3c38d250f163a3414c8eff0052005c27d851b038e030c0ec8ea700060864004800d01222d2c1718bbf0c1a33a417c82430aca154c15887550e2e04442a486791b55159627d8d850c0e1c4c741419d833a15ac5e9419d97a2186c2b286a7033a00fc1e882591b5a2f1427d8e3105320a961528add177a071c04a8f4e8ad72f4430d85650d4e067401f83d104b236b45e283b70f1a1e2c3f587f115ba0bbc1c8419d84b236b45e282370462143414c8bd3033a2ec41518bbd15ba1a2434a419d84b208dc2868bd304620a646d68bc5076e1e343c587eb0fe22b74177819c8acb09645e88dad178a069c56b8fa517a615ac1e883b70f1a1e2c3f587f10aca0a645e884f90bfa2b7434486250a7613422b5cfa515ae0a8c16e84c28acb11445e641a797aa069c61b455f84ca184c11b434b9da23fec1a540fb8b763b4407d454f9726266a1bec26f0b110ca6473837d11850c062ca80dc85072a946e5830082870a041aa81ff0651044e02d803f1dd603cc0788115040a07fc3e481131f76182c0688143017e04746d58dbf06be281c8328f650506219c70e855d14d5050e089803f00b63bac10281ff0c1613b4079811501da117c22d844f1b56018c33c870c80b700fc77581ff01e2153c23180f3022a03b408e81410f92050c503845d0d5a176402d4113890e044c08f454f890e044c2a78463023d153e01f8eeb0282118c4fb4515996631b465b847b182113b614c84ed022603cc08a8da90f2609a46ea83ec89db00fc14c8db70226045427685150a0e369a28ac2b720c113b601f82991b6e044c1ed8da9056f121c2d382728243121c15b812089c3194460c44879e1e121a265c4fb1d45125e3d78f0888cf19441308d4e883706141b841e59b5a079471840f781ee106a22acbf7021232d2222c2ef0889114e77f80171f8d0b7616e80d11f451116345893c875b2fdc08483ac886b09bc1a243838a0e09bc1c143ad87ce32d21c1cdeb1aea153c1d6434f8a022ce2157c25f0a81012627e85ff005a0d4c6a58f7d0d0219ec3c380490f1103a601a8352813300fc1518ee28093148c26082110eb211240ca85270bfe04c41158035074203a41a785590e6e01241c185151711012602480990ddd03a631e838d02de04c4115803507421dbc3b8876d0ec620440f887df0f86362c07485150b9a154c15785b483a7065434981d31a36208c406804903e1109e28a85531aad0f4e65b810917f10f1e2ea901915590e7e4be87910e161e1c692851b04be01340ba8a871a3e3bc449f807a8727097c846405180a21a1205cc0b900de00421c8c2a103390e0e83388171b15067634484fd03390cfe19f84dd0bcd0e0628081310bfe2c721b1cadd0c310d4e1c0883e8693309c27d909480af013c02b433f89fa18b46ef83b686430424015870b0e2201e40048d5a840f0e8c103430b98160a7460242f5930a15f44b842b38b5a0aca170ce7f05e90b565e08c6718d231cc81e897c850f096c6014053809e014a0a6d023023a109a053c6a3014d01660a68058841308242b541ad835a0a1a100c11d040106ee0dd8ab485a713dc42f42cd9ace0e7a153c393070509fe365891e84a3198450042499a6e1efa123cfe10dd61a943188f5c834303c42e040c583421654062802101163c5c6fd41a18042091c04581a1054e263a0d0c021090a0684154808b15f236fc1b142478042022c12382590342040414c82a50552))) (q (q (ReplayFast.packedGroup 6 0x123c24981ff1aca2632013c3e5004d01060468cbe804f11641f183df0c820f7c02d802720820f5c2df80a908c21444226806303e621342434027804e14440d7402787be016c01383e300820f5c139851100be29840b08a2f00c2028c414405f804e0f8c22f844d08c20f7c6088c6d19662f2c65b87ab195d016e78b802708be0f8c1eb83df1d2a118422c844d00b637044cb805f00d602d4146406b8d5a127a02fc9971d2a016c356811d093e17045c1402788be009c00e8dac80b7124c24886c50152411403140278082117c1f183d708b20f7c2268f170d5a009c8208f691e3e2c7c07b849f00be32c2013c04108be3c5c22c851107be36b411c844d04ca118418c83e3016e0f5c065805b215a01ac15c80271cf2053c1a082cf171a017c15d80ae851b307c6738cfd17b633fc3d58d0284bb259c8558b74848f2a042158a7c817b042405e421f841e343210ac2271b05083e7768f350d5e12420bcc179041d07d61af8c8283e735cc255852f0a6e1bfa0d9ced1052d06866928759072a3b0a0abc5ff05ce3df20a4c2591b4204d20a2ccc90ca23312093d0a711aa0ce44c9412188b616ca08bce8f048d03e62188465011103c64b1895b01e203e448b8113023a21fc4638077043238cc391877d0e32252a089c96101e2258c4ad863b01f2245c5c08ab1102e1e0c4a580f109e2231a07cc95b12c6252c4af80f912c2065c46340f9929603c44b1895b0c76257c462884b0dc6359c3be88110cae14cc0c484230c36042c24c8937172a259407f821e81e3252c4b1832f126d039e4bf810b130503766598261179502be50889fb0dc60372055c0ff0d0502066dc8656808b00e406c4025869a22ec43f80251165005e28780450c1a19b431c82d9002e00e40808fd50241011605581f3007204040228d17068a09647ea826f024617c41ad80ae808b039c08980f901e2183468b8341068a1af435d80ab03e607d408b854903ee09bc02283d902ad01161a2826f00723e8c12c8d170d3e040400a8045045a0204420861912960dcc49b40f9815607cc0fa811701f1048622980bf04b202be22f80ae822702ac0f981f50a92039c306835b05560b6400b823881e3116c35540e7815607cc08e860d0d2e08041ad82d9002e07e44ec8db68157047430680f101561a7434b8201052a05141838dcd0b02039c1ad82d9002e07e412e823881cf0c0c100811d03fe05242b5811315f23e2471f859c8157183405588f90ad606cc18383050cda039c153835102262be4093803f0581044e4cc80368157044c05580ef055604841a08345045a39ea090cfd501f3117c3068039020218e4229825904de02be1af8618815707fc05580af1b7e00e4491821506320b0c30d80f8815f03b410280ab0c1a03c41478da701030d04165834501020a3409140ab8c1a03c401c83190532068405780ab09da398c72c834102460c1c21181210d3e21044af894b16ba24da057c0af11f1068614c8da7119103c60d080f103650a5629b80f306750a36211866881f30d7c49188d9134e26dc0aa80f905e507260e48c10836f06dc12941578d7214c414684f281bb062444c89d101c603ea063c157168900e601c80dd018e1a8c7d6829487c312d4588439f896a0e7a024c4b50091074e25a81d2876b12d46b54315896a39da17bc4b516d10afe25a8d34857b12d48334255896a1f6a124c4b50e51091e25a873283e312d40f841d9896a1bf20b2c4b50e61058e25a86b681a712d43ee40c7895e00e406e8fbb16f1017e21181d880b7346402d884c8073091c00385c50072059406e80c7057a0ed406980cb054609ac73a84af1ce2017c854816280bf358454f850f035e096484982990cf235cc1ff85a90aa2101c12a834105f2092420a82bf108a31e46478c9500be2e8c84d8a4a857f331460b8c97186a012c55242498492211417b42499852092464542bd81ba091c2e280c7007a115c15589ef1a19091e06e84630b8a00e40b2829901ba031c33c850f095e091c6b0884d062903761f084af01ba1ab414acf1703cd037635680dd018e03f206ec0dd0dd6153475b8f9d0bd903d670180f48467175401782d281bb03742ec8ad681bb176471885d90ece12e42f18dd9057e0af406e8231046600542729011052a274c3098ec881bb1764063858901ba179642986688bc717646d444b98bb236a42ec8e8b119212e42ec80c71d1623242c4866501ba044442985e48bb30d140034315850a107418a45c58042031e0638f17095e1ab406380d11f75031e25780c68b83339c67685d519d5016e02d803c8b6b1b6c52445a7803a38c22cbc501107e35743c484d70fc516560e68f4e8b1f04a44d886288b1b255c507421f8bd6357a07dc21f1c3102261ed83e301f6022229cc533022110fe2768126881f08740b8863b0dbe363c7438df50fa21f3402788110f4205c431d821d1d0e10fc36f8edd0c060f346fa85fd0a7200b42078b96890f13bc5c64383890e0e0a08fc487023d12b624384ac803b121c00e40af890e02ba19dc4870675160624385c48a7b121c29e4571890e2cfa2b7c48716d9051624381448ad7121c51e4569890e30e208bc487022d15962438a9084ff121c13f4257890e095a2a4c48714e9093e243824e8967121c259428f890e0a3a29dc4870e0d0e6e243839a828f121c0a341fb890e) (ReplayFast.packedGroup 6 0x240c374854d11a20474438890720be1e043ea80810e5a23f2040c8f30a9a234408e88711206241c82f877d1022404429985470a9603e40ce902f0216020430d84990f2d067648386eb0103020431d88fe83370f7c0074173974a3b1c19c8dd706b901861ef806082c314dc84140dd87be03720abc8410391053e01c884101e1044e42081e70225016e02d812281bb006c007406587d6019206bc8f71752238c1978912819b31d45e08c6718d6155c422409b96460c4a046c28906ad021e7bd841280f300bc27f886480930b9c024405f8bfe00cc1d082e7100204c40748d4b0a46055c2608787037e1b5c0be875903a6112202cc423003500ee28c85d510d5003e02f844d00b23044007825900762f2c647808d196609a41378c2d18da0614778405988a2017a007c059001e365c608400f80762f2c007818518da016404d8dad06fa141c0d78cb7191e0a645f78123004232d40ce8c7e80b300ec6598dad0119003e02f844f00762f2c0168cb702a236b406687910e161e1c69886f1011a32cc283878f00be0f6c64d8059009e01e40078d630896035a007c05f196e323c2608c5b0c2e00ec5e583db1936013c28083a1010e1c6c3f5802d08722d0463682ed0836096c0ae800f001a04bc0968c2d04261494279855101ba07046ae87350dae192c28e8dd10112053c1e480e5076a104c32f83f8829f10e423983c30f661f34266890a81bb013c26b85f91e120f2c23980e50f6a0922043c78d00762f2c0168087196e36b4066c83f191d021e227805f80762f2c6578087196e118c22f845b1822323c658802d0266143c06e8c6d030a03341018c1102b606bc02f40cd80762f2c0438cb708c6304406e8c6d030a117c0468cb3191e096413480cc81bb00ec0438cb708be0234659826f0135021e30d803b029e023465981b3182200ec0468cb30086141c6478bcb046e120412c8c2d01ba021a0a7c3e300762f2c2308c11005a11646588caf196613e40b98c7e81af32c4608805f03c903367788c2c8137118c608850f035e06dc0ea405983422f2a01dcd1d07ca31b402c8c11191e0fac65980cd18b600ec65b865102ad00ee636805918220334287803b046e026c0b040cd80b230440668cb701ae3c02066c05918220fac1078cb280b3087c1f58cb307ca00dc1b6826d185a31b4163805918b5021e10f804d1966201c636802f107e1e1c3c88d250e1601f406682fb063a0cac62d8d5d0bee021a066c0cd196503766168c8f179600bc17c883f0f0e3494066ce5707b6326a046cc8f179600bc29983a116820fb44be80cd0f0e1e443c6878b0eb21c7c3f587f101ba30440a7861b011a12640cd8c5b16fe04c42ff82e702ae1304224838101d20124326817d0422074a0cdc97d0f221c2c3c387ad1a4a0c64017853307420b0c39381e3185a0444657822703e601340ba813320aa15fc79c86ef00fa038c10c819a811b14cc1f680cd191e2f2c4be87870f5a1e2c3f880dd1822053c3c8870b1a4a0c640178cb1011a0b0c39381e3185a044465781f3009a05d482a857f1e7201f4071847d04320932046ccb11822323c62d85ff05ce023407441e383d21c9c17c8a871859053e64784fb196e116c63f8cb10396075478b8fbb0be232d414c81e31885037610f804308a232bc6478bcb12fa1e343f584fb0bfa1174658808d0c5a03740f58c5b05ca31fa06ecc8f179600bc06685330086114465785fd09f625f43c387ad0f1a1fac3e3845d196202346d1862d036a129c252847701ba316c2af8c2d022207cc58c8ef081bb00e47828a59075d03366478bcb005e31b429980dd12fa1e4438f870b019a30440c2807d029e0002066c53318da2f2c64780dd005e033410fc463196d0336328859705d631fa02ccc8f041e30440a08c6d1b6a114422e8caf196217f40468ccf10161e3c71b8bef007a0164066420f88f631b20b0c161185907ce313897c83cb075465b8bef0062054465882bb18fe079c34584450d5a14340f28fd504de09945e58cb3185a13e43b98caf089a323c0258e3683ab116c0a881c983ce03c20dbcbef038e31fa0d9ccaf07d632dc0d98c8f0a0e09bc0d78bef1a961e4438f8aa118fd06ce6478caf02662f2c20d8c6c83433d1c64d416198b60b7c098825905f605845e5802d030a01340d0870100f905861388cb318b605841638cb682c314cc18c823b04e6316c17d825908be323c2b083dd193503de3a982b081af09b463680f704e209b40a880d681ef09c413680f71961053e1748c7e81ef054428a8f53007231fc17481cb0495035e22d8514811b1a2c63f406b805613dc1ac405f83922fba00dc06b08b211341eb83e3077e0ef400d8a85215616ec0ff805f09d617ba02fc81d023a1dac2fa81d50bd600847a6401b87ae113422c806b07c6017c03583e30bde0f5c013845f089a118422c806b07ca0f8c00d811d0042023406b8da0811b3e642e5808d03ce127a046ccbd193e31142168ca880370ef408e808d0bde0cfc01080d70dd6259c8508ecb1caa006c33680b5836e0442057c4b714b5023685584e9043d01ae22c844d08be0f5c0308a61077e0ef4768806b0366083c686841901ee28bc1688b8e80d701ac1eb8061004e298403182aa80d70f5c0308a6100c6009c1a588c910a5018e0108699202a1062030c02707ca048a02fc5ef152a)) (q (ReplayFast.packedGroup 6 0x1002053c08b01e62be40588e9b0162004c07982ab09de1394058817b047a022c0798af902f20a2c2b98e5f092a029a0bdc4e51b2203cc089c11d022503ce0e880b1022a034408d80f30116108c605801f178606140bd4275803e2f0c0c28c6483a302c406882c902f3004c33881d1068a099405881d1068209d400b808b02f20c5a0bdc01f01e205ec0aa836083a302c404582750cf20a6400983df023a118c22d848502260a8c0e84275890a10cc13a8013051a1ab425483fd07fe13945a9428d8116047c05886790532004c1ef808b019909d6045801d04b2004c1ef810107ce0f64337828883a3319c5e08c75108e30ea0bdc01f052a28320bcc17b02f102c6160827501620a3c009842303a20a3428b41d1851e09d400981d1051b126435641d1851e00e4058801f023a29e450686e703a203c213ac61b01620a3c0458423023a0b042198669003e088c166877d0f021de43bf875f0f4a1cac3fc82a7031200845068a7b14be0a441b9842504ea266c51282c7051a278a153c2c10846047415342c1a0b602c6524801f13f60474525821d0846363c3e987f90f9a1e8439587d10ebe0b0417c89b7051e022c080848508662934428884f148602c41ce853315c20b1c4ed85d10822103c2a142c7848a00e415b80f10c360dfc5b842c188460b74526428f890a0b04211828f12f62c32147c013051e321a160c42306cd0afe171834e8577008400e42b984b238c2153ca790312292a14dcaf700050a3e211811d051d0a5e00f829582aa03c2147cb2f0532163a146c4110a861742144cbc1157a319a13ac3990efa204441b42718c96193c32882be82e7010c3d341618a561e8c6cd4125874a3562079c043096502c62d58270804312140b980b10042153413a83db0a0a186c299822301e629345248f650caa420c0b088150faa132424c8eaf09322924418904f0b6903ce0b98223016200842a6827507b6141430d8533059a26cc3c08a7f10ce29ec3ea908302c203cc68a85a50932176c7578ebd024a062a0b9c0b10a9a09d430d853302e63b1c32a88170f061d6c8178d67116505ce058854d02e609d2058d01104ea0f6c282861b0a6602c408e852121060a2443340b181620fac5e0861b0a66007c111828d00ee0e2c4d9899e851b22dc4d988a48513088c4d98f648163118c1f18d6301620e0c089427587ce003a138c6df0bbd07060e08e33009e1b741c487f71de6109431d84f91eb2146430e87e10dea1bc439b865b0fae16bc0b1426f8a36132a12fc63f0a3e11d2126c71f02b9092e28781ae8403097c03e40218402153400980210b3600e422d80d90225080600980211f5907f6009802083f329ac457842b14d107d65da8bbf05ce3a345ea41c184361ee438c418da01e2f42062c4e509de159c51740b18a26026e22d815680cf03740c680138026026c0fc8fbb090a019a04dc013023a03145d5401380261434100811d01363d2404582a915f2285c78d8ac511de1b3c0fa40a79c9e07d204dc0c50027022c08e859f1e2e004c05381f900ce2374058809a80cf108c009820100b70a6c334401380b6022c00985a680b7022c1b783df00b5004e0fe808b0496004c1b783df0ade1232009c24b0d2e0474009856907be080400b8357007207f4045810106820c3c184836280271e4c125811d04ea1a8c3588ff10ad214242ce80170d3a07f404583ed0382375403383d50026342a125c11d175507d624f81f4814f20d405386d2836706cc07842499b4204d420f8adb1b11087e409874d0561083e01383ec840f10dc530800e8407112462b41f385de301a0f6c39119e107ae1c882e71815079e25f8c9883ab158c6998f588353047406c803f023a0754559803d007208e47dd8f1709ce3f845698afd175e2bc447682d9187a33c40d441d5956604742db81eb0a223e0c0f381d483d73eec36285bd1d3e33bc2448039156600fc08e803d0b9608c44768259181632146448c7908f63194359834883cf00e42d04045823a01120f2c02f0725078e27c846683bb089c103408d8cea02320eac02101b103e62a680f8833f141c0cf41d38912069430a8354839f024c0ee41c989f6181a061c29d01850706277853c837f00bc7ca41b7a00e2f9a0d9c599112906a64e78673134d062e0d489c882171f443e787230cce062c0f681ce803f007c484890311e6042c0788edb107106763e28f968217042c04081b7044a06cc4798903033a26c2085c01f1212042c47941b790e224144798479120506ce4818081084615147df41a1887e048a0cec01f1212042e1bb88e0803f042c46c8081120a23cc481801f10e200e4078837908f1007e483803901e2240c08588d911e602044828a890f021f541bc801f130e26c4480849911c223fc3358423021623644798081120a00e40788a890efa1ed40458907033a18ec69c853300360fb41e084710872124c583846a833b238448188f30c36241c40c88fe8217042c30d8081120a0674468890711e6088c419410b818a067480888f30d5a12640858902833b12140ce800701e223cc470837518c9067618c88f30102240c6b3877d102206745d2808b120e007430d84db11fd067648188f306320622040c48511e6240c3748081023a21c46b387810faa0624396842311fa16ec84588f3023a21c4484890711fe3fe4470408191e6) (ReplayFast.packedGroup 6 0x1c440408d800e22d2045c007086d018600388a0803b001c4524017800e22e2009c207000f02340458123000e08940688012800f0184003808b05760074033808d1d2a02ac05380171b920d7c70e40a780c202ac00380a701160aec033808d12de3872055c0ab014e04740808a8b151e25ac528855d088d02ae0538911014e022c0038061121a18ec47a88c5003a186c18c884a814f007c0538a6d014e03c452682c51421029e078821d000e02c405b8319014e13240858155000e0c6457140a7814e022c0038061003a186c15d8319011a128424e848d079e0f040558a6f14ce18cc31884f307f60902055c6e10879029e003808b00c20aec05880ad078204740539065003a186c18c88670dc210f409e4061868a001a009c0a70116023458a8e95034214ec0a64007890a0184009811f000e09a4633811f04b2022c6128c7501562f02003c13f000e04744e3811f014e0964045808d015e0684632838506f608944a9413f8256029a09ec0a7023a136209ccc8504c22f0a08fc007011602346d48122800f001c05880d10789001e242811f000e007c07881551812004c22e84630d59047e08e8a0f13f6283400f8a11032e282208ac03502b61c6c3c68aa51b32331205ac3a10875011605a8021008902d6022801912b9011608a8045016a006454f85b905ae046e0fd8714822b0c0402240b580321bac6f38039023a3c7c08a80191fc202d208ac019023a02dc06384990dd6379c62780590846266c263888a818f006406340ff9d1a332207cc38f0e561ecc2e885431cae4004773874103b204e437d40f3866a3792077c0191de903b610d87190efa20443da87230f0638cc03b81c081b7305c2248c60818b33146638687197d02be6338c7318ea08cc5e040ad8116023410740ab8202343a031c0190026018a040c1410d21019600c8a9e80b70fac1f48059803217ba029c0191c75006e2cf80198a1a016c0fe80c500ce006424280db18d204741058b610072172c2d08f810ace30ec6358409003e10b40578a5e803300640fe85e100b6108c06d805901de02ac07c401983fa047406c805b01b6172c033801904b2153402c80cf023a031402d8b6104160ce4040401980b6108c06d8019003603ba00cc1fd00ca3d343418f9f00b6108c02980670a060064124406580b607f421186eb01da17ca029c1fd023a036402d842300ce07fc0fb80530dd602b42f98e430a8e019433b84ac815b019c06280ad03fa016c06d85b901fe03ca07cc50d119d014e0fe8f4d018a02b408e80d900b6036c033805301e73e7c0fb81ff084604742e5825d029215c415a833718d230ec63588e50859014e02d81fd018a108c056820503fe047406c80db00ce09642a68a95154e082c5b085c9092a127c6388bf3193e32a419280530812288c7ee8bce818b07f402d842301b616ec06280f90be61bac4ee40cf97ce319c01980ce80b707f407980670352143407f833f090a016a089ccbf19262f3c0178c9f115a324a079c1fd1c61036e03380db07ba0f5c6ea813481b70f7408d811502261aec03383d7026a0f3c1ec81fd01e60474286833f0b4206a45b285671e46411c102831301b612642428d450c41046e0fe80f30b0504560fe8f9c82270f6c1ec8d0681e7019c2c886eb0b160f5c07985bb07ba04d403483ab2066100a079c3d700ce37541ee813481df3e7c1f640ed8a9a1622067cc6918e622b46334063884629841eb8062819305ac0b686fa8163022c0468122814f003c046c3e7014e1b2c36180b10026023407680ef03a2044c0648e3d035a010c0b48d91027e04f44a280ce81df029c36586bb02f215940768fa3019303b404680c902f20f7c1a29011181231dc6338c6f08d6352c3c387ad1ede4152076c0b1011608940688f8b15f203b40778173011a02c404583a9014e1b0c0688af91f1603b400980f300863f6a079c237019f13947ba408d819202c4045822d019e02340688f8b164603b4077816706210236067808b03a200741ef8485011a319a067c08b014e1b0c35d81d1003a0a9415b80b1045e1844186827f047a3cf2046c08b014e1b0c35d81d1003a0a94058822f0d9605e406784bd02860834046835721122be2067c1d10116007424280cf1812004c6708cdf17ae012466540cf814e02c4116822f03a2022c36186bb003a0a94242817902d2222428540c9816203cc06880a70c1e1b0c0bc82a31b560324089819d1f420d5a064c0a70d9602c407982a31c2e183c1f3828b022a046c0a380c901a2033c36186bb0026022c152827f04e608bc1ab88eb09e6052c2ba411382f212f4045811f20223192079c44b08a2044a053c0a708b603cc0bc811d0dd903ce145808b016205ec7c581b501e60a6400983df0412077c127901118ee31ac6338c7517ce13f433e424f8516022c35a41df811603cc591828b03be0c4c058817b0752089457c801307be04041278f2304ae096433788dd0511077e04580b102f63e2c07680f315f22c8c1cd822502e705cc0ef428b8116047c0e8c45b014d06ae25e8c0a82f703cc0bc80b10532004c1ef810102f610cc00980b101e625d20bdc2c918f2321c5f48b0318f9029e079817901620a6400983df0202029c0bd8113008605a40d5849f1952324c6608b0317e505ee058808b0e71029e07980b100260aac05380b30866)))) (q (q (q (ReplayFast.packedGroup 6 0x113465d401180ee2f4c0328435198a0f5c65183a302fe30d428d804d044e117c66484f91b5a096460b802d16a204cc2fe849708da024c10a86ef00222dac2d887010fc21e6c3d885411eb23d7c82a864d0cc60c52049c06508be33242fe807717a6305c04a818102fa10d466283d7194605fc61a804d09f236b412c8793005a2d4404780970e021f8403d85411eb219340528093013a2fdc1518c48814b038428d804d044e07640f887fb0eaa177483f88ab04f6367a04bc5fd09f21bc43d681dd0fae41542a883f1080e11dc2028caa812b01dc5e98065086a33141eb8ca3074605fc61a804d044e117c66484f91b5a096460b802d1e8e1c043788d250f5a1f5c7858a87080e0be404486f3011e025465d85fd20aa07741f984431955025603b8bd307ae328c1d18065086a33146d6825902fe30d4113804d182e00b47a387011a4a2a1c17c80890de61bc4785817702ea1f5c075845f199213e429f85ab0eb23714324843903d211cc06d87b704f203da044c133026232ec0f48c6080cb006403b8bd318ea0194130825b198a067c61a4065982e01dc5e98c75030a00b40448c9700ca1e44385807d0016106c6648021198a2b1c64382e91bda113c65d408981120f8c6624089982e01dc5e98185005a0f5c6518f470e161fa40f1845f199101de01b83e504b2325c60b83eb198a2b1c136826718ea30d41f483dd001e328c03b87410f1e019203bc51b006a395c1dc87870f121bc437a87bf16be280c214831f0656232a032cc97182e00d46a58cc90042331456383b880b733140278c9700da008466485010cba2bbc21a8c7507a200f41d64059812e32ac4668ca280a7146c0818107021200ac026822716a22b1c64b83a109962024846865d0dbe1e1c6928a87047e05bc77e87fd10061d8c0f88703026e3de2022cec30d7d0066022801906890116029804508460064570801d003e404407981890201014e1f4804580b20fac02280590a662f0400f801d0112003c00c815b0382059c03b8d670dd21df440887f70159011600c9010804b239c09180771309006602d8065004e0064090801900ca0c6402980450a9a086c21182590b960f642d9844f0e42007c089801d004a062453d818910ae29f40768a688033006403281a9054601142a6821b090a12241288c64803301940d48299007e0a8c022854d043600642e580d5014a0d6c25e8c3d18f22f0c04a8c8680cb014c1ef8089019e034403280150472143c2d94065818e019406784011e8616ca068c125018d0196063854d00ca03bc02985b901a2105a063c05307b2033c08d8121018d046e2e5854d00b6033c10d8259023616cc090844f098a044a08dc0cf0b6604842b640d18dd6006408d8e92819f014c06883d9090a033a092c01912e9033e2a682590b96033a087c1b10ffd03e605480d481a30f7c02940c1959a321204ac02f162501d6119897d198900760648259003a008c0448a4301ca29240b9800f0442213c42880750f9a1f4c2d18d291d0200ac036801f00de0f7c526809513b6034411280c081a3008c428884f1492007411081730112290c072825900ea1f343e887d30b463a04694802b00da007c037800f07be293404a89db0b7a15340328a4f01de02dc3af831913f60d047c78b471ca2091455c80f103fe07dc16182e0812b1e843958e670ba2104404a823b01f23c7409a4075803a29240b98e111499008e526801f148a05c4524801d02e6292c3728221099a1f4c2d187cd0f421f443b187b50e46032412c80231de6034450f83231b3a3b7c17f83cd009a097c43e807502623a04092852a81a3032401189db003a29240b9849b029d0326104801f003a292411081730192290c69485a30fa62e1c52640c99492007400f8089149605cc10482211b1e03443e881ef0e4640440c7402383a2292c00e8a49109e214400f85ad01c60e3c1108d8f01a2008c52a8fa9021e1f343ec806f00ea1cac6cf88130ab20254064819903224082064c2bd03b22a1c06487408323038c0c8415582fa05540e781d8832306540c8821e82e728dc0448172848314d405a423d97aa0bbc5da4049846e0122090c459024108de01a82be83d7186c0f5423380ce325a112c72f0032396a10dc0191fc101462808050841f0ec4121420d89ee109a05cc0750171082e017839e839f00c40e740bd805602f200bc247002d009624c802484130e2c00e414f8116003a087c42b215e043a07ecd1f0a32282a068c42b216102ee07889c90176034200dc1fd003603f47d686a31e2e053a07ec01901f9006e0fe801a840f40fc2c242058b8e3cca041c08318290226218808883f713846044119871e038c0b2408980b2153408c80888107020c00741f980720362003c0071649077e00381f883a3001c3ad41b3800e06ca012c00700490706003854e8343001c2f2419d800e188201ec0070079065e003828482f7001c2c94179800e214a0b9c0071bad03f600380fc82db001c436416b800e2e8a0b4c0071a79059e003820a82b7001c4b3414d800e29820a5c007142905260038ba0828f001c57e4143800e22a20a0c0071e3d04fe0038f68827b001c76340d5800e035206cc00701b1048e003889c823f001c445411d800e228a085c007111d040600388b281a3001c45b40b1800e226a056c007115d02ae0038894814f) (ReplayFast.packedGroup 6 0x18c18c88c50046007416687810faa0194590816880cb006449189c702f238844e2402380321914011406397f22fa417782e517ba3e8c5f2406180361ab422e846e80bb146c69283a7150e069c6484017802e326402e8cc709f6306401a83a100c211bc02f8c8900ce345c1618011186e089c0318013007e2e7c0a48bd5195a013485d820f0cba1e1c10c81530dde027c10540638022331c60c8c99006a146c27d8bf9076e0a840e3885d04de1e1c3c58f4f0b9a34940618009001a02443b286d505621d442e1811480c3017c02e81111a2e11ba02ec43508dd005e1f18cc718320f946d6879317aa0964009802d07be003c1e9806300221be42ea8b1707ae3292009c013007e017477f82a300720504317813f002e050409f803d035e358c27184e704a60b64088805f1301017600c82a9007e004c117803901f203540518061001e053402e841c80c3006401f803901f20354051808b032e01767bf8536802f004c151803f175e3bdc7f9401380ba0b2400c803d0026017400b808b084608bc15180b7003a076c1288f9703a6069472e86010a6e13cc1e7842101be213424c905b01f6067202ec017055200440138013054600f46058c3d18f200d46cc87870de234c400c8c0b0116101c7978c7d082a31ec3df8c2704ca099c13a4017807e003c1548011004e0a8c01e829900b2005c6058c3d18f2156401a81c9190a02fc02dc02108dd005e007801900b200741bb801680b300640b540578032022a009c24b05460aa401e82990022016c009846f1b5a06bc6b18d1709ea044468e805700b21a244d04059802230f463c8c85184e2e742ac83b900c2146c3c383a70896320202bc03d08de347401e8dad193211bc68b8c371ac6331c644805d0479004e013824b00ca0aa400882a3007a0a640098c190d12015a009c24b00b60194154801105460a640378071189632642ac803516263c4400c80351b321e1c6988c4b0ab2016465680a107ee101c0094059893200fc05b83ef0152122c07c848900b20d940644071807e016c154801104960194344808900e20a641518077019602a40378075096101de06a81b500ed022605f8d170222261203bcc67024e134c405871d02ba061401b8bc480eb30fc64680110d1213f423b8d2680e30aa4008824b00ca1a2414c85e709ba03a2037c01100de13742ac8c3f1896311401a903680df00f42358047002201bc64c84ff006a209a037c01109fa179c64981cb0b0e1fd43ba8387068e20b2032c2a900220a8c01e82991816322461e855900ca32141f18c7900de011c2f3406f807e02fc6328c3d007a302c1f5849918f22cc405b8bc3030a13f4404841b06361e1c006800b025a04bc695827d1042038c109811680cb0aa400882a3187a1564644803d18160a6401b8bc3005a009c63c8d4b03921e1c0078061089632041ec83a70a3231ea030c011008e3c4202fccf103da07cc631405b868a092c15182a9007a00dc261846f035e13946d68011004a011c3cf844b00b60aa40238011054600f414c81b509562f846b986890e91016e4fd901102f6039c079832918c9016651c806102c214b451a8e0313ad015e6068c0509fe0ecc6a889f080a700f402180bf0a66054400e801f20b635140b6401180a62f4c1b6805317a60f94008803d17ee325c0198d1d18ea30d41f58cc50222017c13740538022015c234801100ae143c0298f2d00ca31d202bc06f18c2015c00880591992051463a8451197604ec230807500a61e1c132875906860be402d848280df00440328c751a2e1184029c059022230d4008803d17ee331464b8ac700a61c92032c05700b2004402fc4630289015e0328cc9002200f45fb802b00ae325c02c8cc500be31d413084cb09ae321c1758aae80cb01646628057192e017c63a897d0f121bd41308f071946004401e8bf71f5a0a640e283d908a9017e02b8c97002200f45fb802b00860164662805f199237f4135825904de30d202fc05700b2331464b897d0f121bd43c687eb158e0abc61a8d1718c217fc315805b85ca321a02bc059198a36b422f8259199213e4008803d17ee00ac02c8cc507be11541eb8057194501661f1853300220f6c651805b04b2365a008c065002210d4662401180be004456380770a66325c1d08065182e2f4c0168df30f0e349402c8c611a2e30d40888227009a09bc543817500a63bc417c82ad01c62fdc0c080890f920bdc377809d189101660088c97182e02540088ac700ee325c60b8df30f0e1bc402f83a100ca2f4c016806f04b214e4038824b1a2e2fdc22a8c61045604c402c406f8c3600445638077192e305c6f987910e161e1c692805f0742019418c8bd3005a2d440378c35044e013413781e5150e05d402982010dbe0be431e82ad01c62fdc0be81810112194c3e486ef102a312404e81f080df019430d8011158e01dc64b8c171be61e44388870b00be2f4c0168d1704ca0bf463080ff17ee11541158131053201bc03e80091d4e321a037c7870de2017c0088c970742305c03b8bd3005a01bc02cc80d0dde31241ec805880bf004464b8065182e024c68b826518c2017c5fb824b012b332411b8c8680bf019403b8bd30022024c68b8c6104ca325c60b8b5100be03fc14c829b038e321a02fc23700bd024e0088ac700ee14cc64b8bd3186a044439240118022)) (q (ReplayFast.packedGroup 6 0x1841508c8509ee004402883d907ae2ddc03f880e806300440348059053201ac01882a1159a2ec428c83e507d22e14407800f0baa22b41fa82590a52401a018c06b05322fa46428bc3006214641f283e9101e387442e83f500e709643288529191101ae008804f00c206140398c8509ee07540af865d00d501ce0c28061009e004456684f703aa175432e800f00d70f7c407406998160a845ee406180da352409c405980220a6448a83db07c62e1440784ff00a201741dc87910e16025c1ed8d0907ce003c02c81850306064c12d8bde80bb2fb41508c7a80b301b404b83e707b60a1c2058d0900f5014e1f583e700a500be2bb8299101e010c7d683a109fe011c02c8bf904622aac228825917ea2fc42fe805d00a200bc4be82d31b461e3c2bc8535036e1cd4132822717bd01765fa836d1a3a0f740db80fc80b315dc14c8fad008e203c1508033191220fc3c6878f0fd60a642bb8fad1912203c27f83a1008608c4555845104b2321464085fd199e274c1328c2705a6089c28d85790e6901465d882a11785001e003801b05322d0c003805d02ad001e22d80390532014406c80070cf211741ef8b8500b22fe45f5844b06a617f45f84059800e0a6401c81b280a3003c02c8007800e00e414b40078532001c14c80611f762f740288c090072007c19980ba80c311bc028c0390532019c003801100a2018404c830a80c3019c0018c0a80a3019c14c800700a2302a02ec29903f1014600882a1061617c45ee400788c6001a020c0131b51002e088804080033c5c06e8011007a004c0208029001e0fb4034805d0002319c5e28c0d005a06140308c990ca20bb46a187e70fd2375438e87090ed201f419e800b05f2056410281b5040d000601480110026014402e803f001e0004057806b1b6e31da035c68918c9000627b803d00c201ac4be87910f121c7c37a84cf0ca207ec00b818500021972035cbb517aa00d432882ed0b2d01860098fba80bb00f40098bd1192a31cc60a84ff030a197400583711f76331a028c011007e00f40098029001e04ac0c680830baa061464a84ff0cba002c1b88db7198d0106014800f04e602a40208da100a2262401e80110256063404185d5030a32547788c3280a300a413980411b4202a4007801b0022175464a84ff00e5010601482730152003c00980dd008217540fe801080830a640548c9503fa0102014c02900a203745e2405180ce004400780510baa13dc014805d04b204446d68d1707da12ec0308beb0ab6043c03b8c3f00d60a641408c7901120da41b583c680d736b456b8e8d0819018600986b280bb019c00884f7001e1754054826500c2009c009803d1852028c7dd8da7181a2d7c37b8c9909ca1f8415687590cfe30fc13b805d040501860338011001e1754054826501ba30a40358bea80a300a406e8c948053019c008800f09fe00a4048809b17a220243c3875900a201cc13280b7015101460078067002213fc404878d0fd61e4438f802f169a3eec01e86b3198e305461987251de20434082817d00a2173c2eb8c8505de06e4344835302ca17ec2fc816280a300f460a8cc700ce0044642806105de014204dc00f00ce004418c85d50152099404d8fbb007a02f45dc88d3176902f601781e505a630dc3448c268137003c2ea84ff013625f401781e50f221e241698bdf0e221bd408484cf15de10bc03b80091cfa02f2048c067002213fc007829900260104054826500e6024404dcbb9211e2ec2048c02f037e1354435407397a22fd40d18c328083004427f800f0baa06345fa822903ae0782014c067002213fc1d08319001e0964088823b1a2e00a46cc87870f221d64388809b0baa06346888b4d04c608ac3a280b70532004c5fa8321155a078403982110122055470e8083039a117402040b79a2e019c0078d110022175469689311d1a020c17c8527198d026e12c8029022202dc04d8d2d1d1a36a400b8bd507a601da04dc259005202dc0338011001e36643c587f10f221c4427f829900263e5426884d5017e026c6638bd507ea0f4c1908aad085e3e3c03b409b8026026a05fc01317f2026e231809a805300a4019802f0462004c5d840b78c36044468b823b04b2003c0338011063236643c387910f161eb438887f100ca02dc5e88263153a317c3a38451007a2b5c3bb8cb917ea0a6455f82db155a38ac26840b780ce00440078d990f161fc430d83b107da044468b8259016e0a646968da903ea17a408488db080e375205bcf9509a2135431183f48163343407a40198032077a054c0191339029600c818a814700644e340a18032035a04fc0190b19027600c81a0812f00640cf409580322182049c0190e75023600c81288117006409e40898032047203bc019016101d600c808c80e3006450e406f80322792032c019141d018e00c8a6a80c3331c3448c848047175400840038022005c237805f05de345c5ee84351806305400183e5047a01ac0cd4003802e0bbc2378435182a017c68b8c030a36089c0088bdd05420444568868909fa2e14606806107420ee4788908d0c3e1934324820d1b8e1e1c3c8855502c6347469287110eae08f401181751b3e000a011c011002e017c0f5823d05de345c5ee8c03038606f421a802280c3132c6064023982a082c035819b1819001e030801b0d5a001c24c80390032) (ReplayFast.packedGroup 5 0x660038272802b2f04003c3e9001e022c036801f003a088c0498339166a0062000c0010036004406e803d08ba00ba000c0dd004e006c407802700360a64000802106fa0302000c01b0002005406e8027170a13ec29983b90f121bd414c80110afa00845cf802907b2001c68b8111005a3d6461540078afa15ec27d83b90f0e1bc43c883a1000e00d4012822b00622f5460c80170262025403b80b9169500c611584fb0bfe02d428c8c0f00922f1a012cbbf18b23dcc2038056800303740138b8509f6000429983b90f0e1d6414c803104b20ae408889d3053224c417c8037002a345c0128bb517aa149c5df4025800e017c012403597ba2fe45d8804917c900c6018801b01ba009c5c2800100220b4c4e9857909f6009c00a80070532099468b82f51086267c00b85e90c3e0902018c027000200b46128bdf00ce00441508c26805b14cc06e8027170a000414c908d005a2e7c74483e9173100b600a80dd004e2e14846826f0dbe146c11384fb07721e4438f87871a4a14cc1d080070002002c00d83d9002201142bc85cd0c7a1cdc016803117aa005c0f38bf90ca605d40c0817d00aa205c08c8f62806318f41c685fb0bfe187c12a85c3012900b60088069004f0a6478b8011002a03740038027181a326463c82ef013d009e020802704ca0a645cf8da70a0e139412c8f1700220054018802d176a3054601830b009a01e43b282ad0f9100c614c8bd5198e30dc644804d00f21d9414e82ad0cfe312a016cd4b0f121bd43c383a10082009c13282991b4e141c12c8f170022001c0a5809f05de32146138c3d0a36150430f84a2804f3c5c010c011002a001c0008c7718ca11bc34480710246286c74889fa802b006c14c8fbb0042143c11c80150f26001c0008635089e116c7a185f7004e3024633829f18e631bc6388283042e0a4c0588c6a804f0a640108e8d1f8a186c0148265084600440038299013e007c0528057011a2c6c6dc8eb1170e087405680631cca277a000c01b005a00fc14c80010a0e08e2000c02d00a200d40088031053a0004016802702960c2c61f8bbd188213fc02781850cb900d60088031053a0004016803f05320f941f4800f00a2051c1858c3f188e310401a803a80a309640204031800200b40088299181631ec642851900620f941f48c791c3a00d41fa8073115900c664284f7178604e40278185004e197463c4001805a0f7401883d907b604e40004031805a004414e83dd007e0a641ec83db0002051c11a402d80220164034803100ba0f740288061030a00b40358bf517d213dc17483d907ae003c40785d510120b4c3c88385049901ae00883dd00a2))) (q (q (ReplayFast.packedGroup 4 0x174c2118053000200ac5958be718ce31bc06682d512fa21141f7846d0f0e1e442aa85590de21eb438880d318763dcc3d280b3080e14ac002402b809e002428c801b158e098401583bb0cba0ccc010402b80120984027851900362b1c01e801100022cdc5f58c91005600b43f087e70fca1bc438487f11ee63c2403e807b0b0e34fc0728171030e137c043402d8012078c2318c98801b000426887f30fde1e3c37a802718ce2f1464582611eb1002e22e800b08c6019c023400b88ba001c029802907be0c640a8801f001629f45418eef14dd002e23180670d59002600380090846014c5e8845d197e2d340008151007a0f7c5fa8c950056002c18c806708c61144008866f018a331c0108cb91b323c4456a85fd0f0e1e342aa85530f5a1fac23f86df07c2177c31d87fd1e0a11043af800d0b2a0bc2005c01b00a631cc00483df192a00f4211801109fe009c3c6878b0fd61fc422e8053197e2d34000845108c632e4663881f0bfa11fc76c85550aa609c2004c053003600a4639800b01ba00f45fa8229008600440078bd10002325427f81e100120fb4047808118bd002601e8bf5000e2f4400084ff03c2009c004800d0f0e064c57787590662096419384831bfa331a013c3b710122ec2012c8c512a2255457f894e804302ac242897300c9) (ReplayFast.packedGroup 3 0xa41ef8b8518f2309c007883e802b03c41ba801c80230054008802480170914005401583120092008c0a712da1c144b4400f990a012c5e1400d8222008400f801d065a0074054811f1d22266a005c01d13ce0084037832f13c63a4408540098c86351a002c45d000a006c2318046800b118401e800700120004002801b001e0044563802300ea13442ad87f30f1e009a002c451001600f400380090002006c0088005002a2f145d88033076e3c443c684dd0fd6333c2318bd4800b006c00883d900160024000800518d2322c4be88450f1a13743f58ccf08c63292002c01b00220024003803d00160f64563800d0b9a)) (q (ReplayFast.packedGroup 2 0x2c67a400780320032001c0090072000c010801518c9000e00480390006186c2318007002600a422d842310820042001c005000500260108009000a11bc7a98084801300140108345045a08bc1cb80130682000c7a18f531b5606ec0048609035a116c40d82970355000e01083970026001c0fe80170006) (ReplayFast.packedGroup 1 0xc000809c8007000c0038021000a016a003c435000700240018319000e08ec01081430142038c15987550faa2a3447d400980060c6400380212022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25244 : (runProg 6 (evenMask 217) (s25244,get4 s25244 0) p25244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h82 h88 h90 h94 h96 h100 h102 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s25244 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),(R (R Z5539 u90 90) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1920 u102 102),Z6979,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u49 Z2929 49)⟩,⟨⟨Z173,(R Z4764 u112 112),Z173,Z173⟩,⟨Z1051,(R (R Z5815 u38 38) u102 102),Z1051,Z1051⟩,⟨Z2304,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2304,Z2304⟩,Z3188⟩,⟨⟨Z353,(R (R (R Z5024 u38 38) u76 76) u102 102),Z353,Z353⟩,⟨Z1366,Z6272,Z1366,Z1366⟩,⟨(R u49 Z2549 49),Z7828,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3351⟩,⟨⟨Z576,(R (R (R Z5226 u38 38) u90 90) u102 102),Z576,Z576⟩,⟨Z1518,(R Z6532 u94 94),Z1518,Z1518⟩,Z2775,Z3618⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R (R Z5606 u96 96) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,(R (R Z7293 u24 24) u88 88),Z2029,Z2029⟩,Z2976⟩,⟨⟨(R u1 Z213 1),(R (R Z4840 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1096,Z5968,Z1096,Z1096⟩,⟨Z2364,(R (R Z7536 u24 24) u88 88),Z2364,Z2364⟩,Z3217⟩,⟨⟨Z401,(R Z5077 u96 96),Z401,Z401⟩,⟨Z1399,Z6336,Z1399,Z1399⟩,(R u113 Z2621 113),Z3432⟩,⟨⟨(R u79 Z645 79),(R (R Z5284 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6628,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2804 u102 102),Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4184 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,(R Z5704 u112 112),Z941,Z941⟩,⟨(R Z2107 u42 42),(R (R Z7402 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z271 u38 38),(R Z4903 u124 124),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1181,(R (R Z6048 u24 24) u88 88),Z1181,Z1181⟩,⟨Z2469,(R (R Z7562 u24 24) u88 88),Z2469,Z2469⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5129 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R Z6373 u24 24) u88 88),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,(R Z2671 u36 36),Z3505⟩,⟨⟨Z684,(R (R (R Z5384 u38 38) u102 102) u107 107),Z684,Z684⟩,⟨Z1765,(R (R Z6794 u24 24) u88 88),Z1765,Z1765⟩,(R u127 Z2847 127),Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4704 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,(R (R Z5793 u38 38) u102 102),Z990,Z990⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z7499 u24 24) u88 88),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u15 Z302 15),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1292,Z6140,Z1292,Z1292⟩,⟨(R u49 Z2524 49),(R Z7642 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z484 u42 42),(R (R Z5162 u38 38) u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1502,Z6424,Z1502,Z1502⟩,Z2724,Z3569⟩,⟨⟨Z719,(R (R Z5476 u38 38) u102 102),Z719,Z719⟩,⟨(R u100 Z1857 100),Z6923,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2886,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R (R (R (R Z5553 u38 38) u90 90) u102 102) u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1978,(R (R Z7083 u24 24) u88 88),Z1978,Z1978⟩,(R u113 Z2943 113)⟩,⟨⟨(R u100 Z183 100),(R Z4773 u96 96),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1058,(R (R Z5853 u107 107) u112 112),Z1058,Z1058⟩,⟨Z2319,(R (R (R Z7521 u24 24) u88 88) u94 94),Z2319,Z2319⟩,Z3195⟩,⟨⟨Z366,(R (R (R Z5028 u38 38) u76 76) u102 102),Z366,Z366⟩,⟨Z1376,Z6292,Z1376,Z1376⟩,(R u113 Z2572 113),Z3357⟩,⟨⟨(R Z587 u44 44),(R Z5245 u124 124),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6556,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2779 u38 38),Z3633⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5624 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,(R (R Z7310 u24 24) u88 88),Z2040,Z2040⟩,(R Z2988 u42 42)⟩,⟨⟨(R u65 Z227 65),(R (R Z4857 u96 96) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1121 82),(R Z5988 u94 94),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u106 Z2380 106),(R (R Z7542 u24 24) u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R Z3226 u94 94)⟩,⟨⟨(R Z405 u88 88),Z5085,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1403,(R (R Z6352 u24 24) u88 88),Z1403,Z1403⟩,(R u113 Z2633 113),Z3445⟩,⟨⟨(R u79 Z656 79),(R Z5339 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6668,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z2811 63),Z3690⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4408 u90 90) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z951,(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),Z951,Z951⟩,⟨(R Z2135 u107 107),(R (R Z7409 u24 24) u88 88),(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3073⟩,⟨⟨Z276,(R (R Z4917 u76 76) u112 112),Z276,Z276⟩,⟨Z1260,Z6064,Z1260,Z1260⟩,⟨(R Z2477 u44 44),(R (R Z7566 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z449 65),Z5137,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R (R Z6386 u24 24) u88 88),Z1452,Z1452⟩,(R u100 Z2683 100),Z3517⟩,⟨⟨Z689,(R (R (R Z5388 u38 38) u102 102) u124 124),Z689,Z689⟩,⟨(R Z1787 u36 36),(R (R Z6798 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2855,Z3749⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4733 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1000 82),(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u106 Z2182 106),(R (R Z7503 u24 24) u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z318 15),(R (R Z4980 u76 76) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1300,Z6164,Z1300,Z1300⟩,⟨(R u113 Z2528 113),Z7672,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5179 u107 107) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1506,Z6456,Z1506,Z1506⟩,(R u113 Z2733 113),Z3587⟩,⟨⟨(R Z723 u94 94),(R (R Z5480 u38 38) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z2899,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R (R (R (R Z5557 u38 38) u90 90) u102 102) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2002,(R (R Z7088 u24 24) u88 88),Z2002,Z2002⟩,(R u113 Z2953 113)⟩,⟨⟨(R u1 Z195 1),(R Z4814 u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1071 u81 81),Z5882,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2343,(R (R Z7525 u24 24) u88 88),Z2343,Z2343⟩,Z3200⟩,⟨⟨(R Z378 u24 24),(R (R (R Z5052 u76 76) u112 112) u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1389,(R Z6306 u94 94),Z1389,Z1389⟩,(R u113 (R u82 Z2577 82) 113),Z3380⟩,⟨⟨(R u15 Z619 15),(R (R Z5266 u96 96) u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6576,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2790,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z5660 u96 96),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u100 Z2062 100),(R (R Z7316 u24 24) u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u106 Z2997 106)⟩,⟨⟨(R u65 Z238 65),(R (R Z4871 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),Z6004,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7548 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z5093 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,(R (R (R Z6357 u24 24) u88 88) u94 94),Z1408,Z1408⟩,Z2645,Z3460⟩,⟨⟨(R u79 Z660 79),(R Z5359 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R (R Z6717 u24 24) u88 88),Z1712,Z1712⟩,(R u63 Z2821 63),Z3706⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z965 u81 81),(R (R Z5747 u96 96) u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7470,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3086⟩,⟨⟨Z287,(R (R (R Z4928 u38 38) u76 76) u102 102),Z287,Z287⟩,⟨Z1280,(R (R Z6113 u24 24) u88 88),Z1280,Z1280⟩,⟨(R u49 Z2510 49),Z7614,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3261 127)⟩,⟨⟨Z459,(R (R Z5144 u96 96) u112 112),Z459,Z459⟩,⟨Z1490,(R (R Z6393 u24 24) u88 88),Z1490,Z1490⟩,Z2700,Z3539⟩,⟨⟨Z694,(R (R Z5427 u90 90) u112 112),Z694,Z694⟩,⟨(R u100 Z1798 100),(R (R Z6803 u24 24) u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2865,Z3760⟩⟩,⟨⟨⟨Z147,(R (R (R Z4742 u38 38) u76 76) u102 102),Z147,Z147⟩,⟨(R u82 Z1012 82),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2210 u44 44),(R (R Z7508 u24 24) u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z334 79),(R Z5001 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1309 u18 18),(R (R Z6240 u24 24) u88 88),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u113 Z2537 113),(R Z7697 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3318⟩,⟨⟨(R u15 Z519 15),(R Z5194 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,Z6480,Z1510,Z1510⟩,(R u113 Z2744 113),Z3595⟩,⟨⟨(R u15 Z741 15),(R Z5520 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1885,(R (R Z6953 u24 24) u88 88),Z1885,Z1885⟩,(R Z2909 u88 88),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R (R Z5581 u90 90) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2024,(R (R Z7094 u24 24) u88 88),Z2024,Z2024⟩,Z2961⟩,⟨⟨(R u1 Z206 1),(R (R Z4822 u90 90) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1076,Z5922,Z1076,Z1076⟩,⟨Z2348,(R (R Z7530 u24 24) u88 88),Z2348,Z2348⟩,Z3209⟩,⟨⟨Z390,Z5065,Z390,Z390⟩,⟨Z1394,Z6316,Z1394,Z1394⟩,(R u49 Z2597 49),Z3412⟩,⟨⟨(R u15 Z630 15),(R (R Z5280 u38 38) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1628 u24 24),Z6600,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2800 u102 102),Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4116 u76 76) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R (R Z5676 u38 38) u102 102) u112 112),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z2083,(R Z7344 u94 94),Z2083,Z2083⟩,(R u63 Z3019 63)⟩,⟨⟨Z249,(R (R Z4875 u38 38) u102 102),Z249,Z249⟩,⟨(R Z1176 u88 88),Z6028,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7554 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z5111 u90 90) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1413,(R (R Z6362 u24 24) u88 88),Z1413,Z1413⟩,Z2658,Z3467⟩,⟨⟨Z677,(R Z5365 u96 96),Z677,Z677⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6765 u24 24) u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u127 Z2837 127),Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,(R Z5751 u96 96),Z970,Z970⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z7492 u24 24) u88 88),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R Z3097 u44 44)⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4943 u38 38) u76 76) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6124,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u49 Z2516 49),(R Z7636 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,(R u63 Z3266 63)⟩,⟨⟨Z480,(R (R Z5157 u38 38) u102 102),Z480,Z480⟩,⟨(R Z1496 u94 94),(R (R Z6400 u24 24) u88 88),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u49 Z2707 49),Z3553⟩,⟨⟨Z708,(R Z5450 u112 112),Z708,Z708⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6830 u94 94),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z2880,Z3764⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4754 u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1037,(R (R (R Z5811 u38 38) u102 102) u112 112),Z1037,Z1037⟩,⟨Z2300,(R (R (R Z7512 u24 24) u88 88) u94 94),Z2300,Z2300⟩,Z3177⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,Z6256,Z1341,Z1341⟩,⟨(R u49 Z2543 49),Z7767,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3324⟩,⟨⟨(R u79 Z550 79),(R (R Z5213 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1514,(R Z6500 u94 94),Z1514,Z1514⟩,Z2757,Z3614⟩,⟨⟨(R u79 Z745 79),(R Z5531 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1896 u38 38),(R (R Z6958 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u49 Z2914 49),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R (R (R Z5540 u90 90) u96 96) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1922 u102 102),(R (R Z7054 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u49 Z2930 49)⟩,⟨⟨(R u100 Z174 100),(R Z4766 u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1052,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1052,Z1052⟩,⟨Z2313,(R (R (R Z7518 u24 24) u88 88) u94 94),Z2313,Z2313⟩,Z3189⟩,⟨⟨Z354,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z354,Z354⟩,⟨Z1369,Z6280,Z1369,Z1369⟩,⟨(R u113 Z2568 113),Z7829,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3352⟩,⟨⟨Z577,(R (R Z5231 u90 90) u112 112),Z577,Z577⟩,⟨Z1519,Z6536,Z1519,Z1519⟩,(R Z2776 u38 38),Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z768 15),(R (R Z5617 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2030,(R (R Z7307 u24 24) u88 88),Z2030,Z2030⟩,Z2978⟩,⟨⟨(R u65 Z221 65),Z4846,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1108 82),(R (R Z5976 u24 24) u88 88),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z7537 u24 24) u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3220⟩,⟨⟨(R Z402 u88 88),(R (R Z5079 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1400,Z6344,Z1400,Z1400⟩,(R u113 Z2622 113),Z3434⟩,⟨⟨(R u79 Z646 79),(R Z5328 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6632,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2805 u102 102),Z3684⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4249,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z943,(R (R (R Z5717 u38 38) u96 96) u102 102),Z943,Z943⟩,⟨(R Z2108 u42 42),(R (R Z7404 u24 24) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z272 u38 38),(R (R Z4907 u76 76) u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1235,Z6052,Z1235,Z1235⟩,⟨Z2470,(R (R Z7563 u24 24) u88 88),Z2470,Z2470⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z441 65),Z5130,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z6376 u24 24) u88 88),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,(R Z2672 u36 36),Z3506⟩,⟨⟨Z685,(R (R Z5385 u38 38) u102 102),Z685,Z685⟩,⟨Z1782,(R (R (R Z6795 u24 24) u88 88) u94 94),Z1782,Z1782⟩,(R u127 Z2849 127),Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4716 u112 112) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R (R Z5794 u38 38) u102 102) u124 124),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z7500 u24 24) u88 88),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u63 Z3138 63)⟩,⟨⟨(R u15 Z308 15),(R (R Z4976 u76 76) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1294,Z6144,Z1294,Z1294⟩,⟨(R u113 Z2525 113),Z7663,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z485 u42 42),(R (R (R Z5163 u38 38) u102 102) u124 124),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1503,Z6444,Z1503,Z1503⟩,(R u113 Z2727 113),Z3575⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5477 u38 38) u102 102) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z6932 u24 24) u88 88),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,Z2888,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3848,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z755 79),(R (R (R Z5554 u38 38) u90 90) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1989,(R (R (R Z7084 u24 24) u88 88) u94 94),Z1989,Z1989⟩,(R u113 Z2946 113)⟩,⟨⟨(R u100 Z186 100),(R (R Z4775 u38 38) u102 102),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1059,(R (R Z5857 u107 107) u112 112),Z1059,Z1059⟩,⟨Z2329,(R (R Z7522 u24 24) u88 88),Z2329,Z2329⟩,Z3196⟩,⟨⟨Z368,(R (R Z5032 u76 76) u112 112),Z368,Z368⟩,⟨Z1381,(R (R Z6294 u24 24) u88 88),Z1381,Z1381⟩,(R u113 Z2573 113),Z3359⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5259 u38 38) u96 96) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6564,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2781,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,(R (R Z7311 u24 24) u88 88),Z2050,Z2050⟩,(R Z2989 u42 42)⟩,⟨⟨(R u65 Z232 65),(R Z4858 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5992,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u106 Z2381 106),(R (R Z7544 u24 24) u88 88),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R Z3227 u94 94)⟩,⟨⟨Z406,Z5087,Z406,Z406⟩,⟨Z1404,(R (R Z6353 u24 24) u88 88),Z1404,Z1404⟩,(R u113 Z2634 113),Z3452⟩,⟨⟨(R u79 Z657 79),(R Z5352 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6672,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z2814 63),Z3691⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4419 u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z952,(R (R (R Z5722 u38 38) u96 96) u102 102),Z952,Z952⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z7410 u24 24) u88 88),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,Z3075⟩,⟨⟨Z281,(R (R Z4923 u76 76) u90 90),Z281,Z281⟩,⟨Z1273,Z6080,Z1273,Z1273⟩,⟨Z2478,(R Z7567 u94 94),Z2478,Z2478⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1456,(R (R Z6388 u24 24) u88 88),Z1456,Z1456⟩,(R u100 Z2685 100),Z3521⟩,⟨⟨Z690,(R (R Z5389 u38 38) u102 102),Z690,Z690⟩,⟨(R Z1788 u36 36),(R (R Z6799 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2859,Z3756⟩⟩,⟨⟨⟨Z139,(R Z4734 u76 76),Z139,Z139⟩,⟨Z1004,(R (R (R Z5804 u38 38) u102 102) u107 107),Z1004,Z1004⟩,⟨(R u106 Z2187 106),(R (R Z7504 u24 24) u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z4989 u76 76) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1301,Z6168,Z1301,Z1301⟩,⟨(R u113 Z2530 113),Z7682,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z513 15),(R Z5187 u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1507,Z6460,Z1507,Z1507⟩,(R u113 Z2738 113),Z3589⟩,⟨⟨(R u15 Z728 15),(R (R Z5510 u90 90) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z6949 u24 24) u88 88),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z2906,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2003,(R (R Z7091 u24 24) u88 88),Z2003,Z2003⟩,(R u113 Z2955 113)⟩,⟨⟨(R u1 Z199 1),(R (R Z4815 u90 90) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1072 u81 81),Z5890,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2344,(R (R Z7527 u24 24) u88 88),Z2344,Z2344⟩,Z3201⟩,⟨⟨Z380,(R (R Z5054 u76 76) u124 124),Z380,Z380⟩,⟨Z1390,(R Z6308 u94 94),Z1390,Z1390⟩,Z2594,Z3392⟩,⟨⟨(R u15 Z620 15),(R Z5267 u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6580,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2792,Z3642⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4068 u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z5662 u96 96),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u100 Z2063 100),(R (R Z7317 u24 24) u88 88),(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R u106 Z3008 106)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),Z6008,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2401,(R (R Z7549 u24 24) u88 88),Z2401,Z2401⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z415 1),(R Z5103 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1410,Z1410⟩,Z2647,Z3462⟩,⟨⟨Z669,Z5360,Z669,Z669⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6719,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u63 Z2826 63),Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z966 u81 81),(R (R (R Z5748 u96 96) u112 112) u124 124),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u106 Z2168 106),(R (R Z7489 u24 24) u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R Z3094 u44 44)⟩,⟨⟨Z290,(R (R Z4935 u76 76) u124 124),Z290,Z290⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z6114 u24 24) u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u49 Z2511 49),Z7617,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3262 127)⟩,⟨⟨Z462,(R Z5145 u96 96),Z462,Z462⟩,⟨Z1492,(R (R Z6394 u24 24) u88 88),Z1492,Z1492⟩,(R u49 Z2701 49),Z3540⟩,⟨⟨Z695,(R Z5430 u90 90),Z695,Z695⟩,⟨(R u100 Z1801 100),(R (R Z6804 u24 24) u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,Z2870,Z3761⟩⟩,⟨⟨⟨Z149,(R (R Z4747 u76 76) u112 112),Z149,Z149⟩,⟨(R Z1021 u88 88),(R (R Z5808 u38 38) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z7509 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z335 79),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1311,Z6244,Z1311,Z1311⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7714 u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3319⟩,⟨⟨(R u15 Z524 15),(R Z5197 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1511,Z6488,Z1511,Z1511⟩,(R u113 Z2745 113),Z3596⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,(R (R Z6955 u24 24) u88 88),Z1886,Z1886⟩,(R Z2910 u88 88),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),(R (R Z5583 u90 90) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2025,(R Z7107 u94 94),Z2025,Z2025⟩,Z2965⟩,⟨⟨(R u1 Z207 1),(R Z4823 u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1084,Z5926,Z1084,Z1084⟩,⟨Z2351,(R (R Z7532 u24 24) u88 88),Z2351,Z2351⟩,Z3211⟩,⟨⟨Z394,(R Z5069 u112 112),Z394,Z394⟩,⟨Z1395,Z6320,Z1395,Z1395⟩,(R u49 Z2598 49),Z3417⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5281 u38 38) u102 102) u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1629,Z6604,Z1629,Z1629⟩,Z2801,Z3651⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4120 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z917,(R (R Z5677 u38 38) u102 102),Z917,Z917⟩,⟨Z2096,(R (R Z7399 u24 24) u88 88),Z2096,Z2096⟩,(R u63 Z3024 63)⟩,⟨⟨Z261,Z4878,Z261,Z261⟩,⟨(R Z1177 u88 88),Z6032,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7555 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z426 1),(R Z5112 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1414,(R (R Z6364 u24 24) u88 88),Z1414,Z1414⟩,Z2665,Z3498⟩,⟨⟨Z678,(R (R Z5369 u96 96) u112 112),Z678,Z678⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6768 u94 94),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u127 Z2840 127),Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4617 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z978,(R (R (R Z5790 u38 38) u102 102) u107 107),Z978,Z978⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z7494 u24 24) u88 88),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u63 Z3125 63)⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4957 u38 38) u76 76) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1287 u81 81),(R Z6128 u94 94),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2517 49),(R Z7639 u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z481 u42 42),(R (R (R Z5159 u38 38) u102 102) u107 107),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1497 u94 94),(R Z6408 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u49 Z2712 49),Z3557⟩,⟨⟨Z712,(R (R (R Z5455 u38 38) u96 96) u102 102),Z712,Z712⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6865,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R Z2881 u24 24),Z3765⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4756,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1039,(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),Z1039,Z1039⟩,⟨Z2301,(R (R (R Z7513 u24 24) u88 88) u94 94),Z2301,Z2301⟩,Z3182⟩,⟨⟨(R u79 Z344 79),(R (R Z5011 u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,Z6260,Z1343,Z1343⟩,⟨(R u49 Z2544 49),Z7768,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3325⟩,⟨⟨(R u79 Z555 79),Z5214,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1515,(R Z6504 u94 94),Z1515,Z1515⟩,Z2762,Z3615⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,(R Z6971 u94 94),Z1911,Z1911⟩,(R u49 Z2917 49),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R (R Z5541 u90 90) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R (R Z7068 u24 24) u88 88),Z1923,Z1923⟩,(R u49 Z2932 49)⟩,⟨⟨(R u100 Z177 100),Z4767,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1053,(R (R Z5824 u107 107) u112 112),Z1053,Z1053⟩,⟨Z2314,(R (R (R Z7519 u24 24) u88 88) u94 94),Z2314,Z2314⟩,Z3191⟩,⟨⟨Z360,(R (R (R Z5026 u38 38) u76 76) u102 102),Z360,Z360⟩,⟨Z1370,Z6284,Z1370,Z1370⟩,⟨(R u113 Z2569 113),Z7852,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3353⟩,⟨⟨Z579,(R Z5234 u90 90),Z579,Z579⟩,⟨Z1520,Z6544,Z1520,Z1520⟩,(R Z2777 u38 38),Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2038,(R (R Z7308 u24 24) u88 88),Z2038,Z2038⟩,(R Z2986 u42 42)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u82 Z1109 82),Z5984,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z7538 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3224⟩,⟨⟨(R Z403 u88 88),Z5080,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1401,Z6348,Z1401,Z1401⟩,(R u113 Z2624 113),Z3437⟩,⟨⟨(R u79 Z647 79),(R (R Z5329 u90 90) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6652,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2806,Z3686⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z948,(R (R (R (R Z5719 u38 38) u96 96) u102 102) u107 107),Z948,Z948⟩,⟨(R u106 Z2115 106),(R (R Z7407 u24 24) u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z273 u38 38),(R (R Z4910 u76 76) u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1236,Z6056,Z1236,Z1236⟩,⟨(R Z2475 u44 44),(R (R Z7564 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z446 65),(R Z5134 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R Z6378 u24 24) u88 88),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,(R Z2673 u36 36),Z3508⟩,⟨⟨Z686,(R (R (R Z5386 u38 38) u102 102) u112 112),Z686,Z686⟩,⟨Z1783,(R (R Z6796 u24 24) u88 88),Z1783,Z1783⟩,(R u127 Z2850 127),Z3742⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4720 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z998 82),(R (R Z5795 u38 38) u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u106 Z2180 106),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4977 u76 76) u90 90) u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1295,Z6148,Z1295,Z1295⟩,⟨(R u113 Z2526 113),Z7664,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u106 Z492 106),(R (R Z5164 u38 38) u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1504,Z6448,Z1504,Z1504⟩,(R u113 Z2731 113),Z3578⟩,⟨⟨(R Z721 u94 94),(R (R Z5478 u38 38) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z6946 u24 24) u88 88),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z2896,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1990,(R (R Z7085 u24 24) u88 88),Z1990,Z1990⟩,(R u113 Z2947 113)⟩,⟨⟨(R Z188 u76 76),(R (R Z4790 u38 38) u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1069,(R (R Z5864 u112 112) u124 124),Z1069,Z1069⟩,⟨Z2339,(R (R Z7523 u24 24) u88 88),Z2339,Z2339⟩,Z3197⟩,⟨⟨Z371,(R (R (R Z5043 u76 76) u107 107) u112 112),Z371,Z371⟩,⟨Z1382,(R (R Z6296 u24 24) u88 88),Z1382,Z1382⟩,(R u113 (R u82 Z2574 82) 113),Z3372⟩,⟨⟨(R Z589 u44 44),(R Z5260 u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6568,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2783,Z3637⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z902 82),(R Z5655 u96 96),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7313 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R Z2990 u42 42)⟩,⟨⟨(R u65 Z233 65),(R (R Z4868 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,Z5996,Z1129,Z1129⟩,⟨Z2384,(R (R Z7545 u24 24) u88 88),Z2384,Z2384⟩,(R Z3228 u94 94)⟩,⟨⟨(R u1 Z408 1),(R Z5088 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,(R (R Z6354 u24 24) u88 88),Z1406,Z1406⟩,(R u113 Z2635 113),Z3456⟩,⟨⟨(R u79 Z658 79),(R (R Z5354 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6700,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z2815 63),Z3697⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4420 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),Z960,Z960⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7431,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3082⟩,⟨⟨Z284,(R Z4924 u76 76),Z284,Z284⟩,⟨Z1274,Z6100,Z1274,Z1274⟩,⟨(R Z2479 u44 44),Z7571,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z452 65),(R Z5140 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,(R (R Z6389 u24 24) u88 88),Z1470,Z1470⟩,(R u100 Z2692 100),Z3524⟩,⟨⟨Z691,(R (R Z5420 u90 90) u96 96),Z691,Z691⟩,⟨(R Z1789 u36 36),(R (R Z6800 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2860,Z3758⟩⟩,⟨⟨⟨Z141,(R (R Z4737 u76 76) u90 90),Z141,Z141⟩,⟨(R u82 Z1010 82),(R (R (R (R Z5805 u38 38) u102 102) u107 107) u124 124),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2203,(R (R Z7505 u24 24) u88 88),Z2203,Z2203⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z4991 u76 76) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1304,Z6236,Z1304,Z1304⟩,⟨(R u113 Z2531 113),Z7683,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u15 Z517 15),(R (R Z5188 u112 112) u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1508,Z6464,Z1508,Z1508⟩,(R u113 Z2739 113),Z3591⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1867 100),(R (R Z6950 u24 24) u88 88),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R Z2907 u88 88),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R (R Z5562 u90 90) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2004,(R (R Z7092 u24 24) u88 88),Z2004,Z2004⟩,(R u113 Z2956 113)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1074 u81 81),(R (R Z5898 u24 24) u88 88),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2345,(R (R Z7528 u24 24) u88 88),Z2345,Z2345⟩,Z3203⟩,⟨⟨Z383,(R Z5059 u90 90),Z383,Z383⟩,⟨Z1392,Z6310,Z1392,Z1392⟩,(R u49 Z2595 49),Z3395⟩,⟨⟨(R u15 Z621 15),(R (R Z5277 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6588,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2794,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R Z5672 u38 38) u102 102),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u100 Z2075 100),(R (R Z7318 u24 24) u88 88),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R Z3013 u90 90) u124 124)⟩,⟨⟨Z244,(R (R Z4873 u38 38) u102 102),Z244,Z244⟩,⟨Z1167,Z6016,Z1167,Z1167⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7550 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u1 Z421 1),(R (R Z5104 u90 90) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1411,(R (R (R Z6360 u24 24) u88 88) u94 94),Z1411,Z1411⟩,Z2652,Z3463⟩,⟨⟨Z671,Z5362,Z671,Z671⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z6734 u24 24) u88 88),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,Z2829,Z3719⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4600 u38 38) u102 102) u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z967 u81 81),(R (R Z5749 u96 96) u112 112),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u106 Z2171 106),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3095 u44 44)⟩,⟨⟨(R Z295 u102 102),(R Z4936 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z6116 u24 24) u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u49 Z2514 49),(R Z7633 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3263 127)⟩,⟨⟨Z471,(R (R Z5146 u96 96) u124 124),Z471,Z471⟩,⟨(R Z1494 u94 94),(R (R Z6396 u24 24) u88 88),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u49 Z2705 49),Z3542⟩,⟨⟨Z702,(R Z5443 u96 96),Z702,Z702⟩,⟨(R Z1817 u107 107),(R (R Z6805 u24 24) u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2871,Z3762⟩⟩,⟨⟨⟨Z152,(R (R Z4749 u76 76) u124 124),Z152,Z152⟩,⟨Z1023,(R (R (R Z5809 u38 38) u102 102) u124 124),Z1023,Z1023⟩,⟨(R Z2214 u44 44),(R (R Z7510 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5008 u76 76) u96 96) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1312 u18 18),Z6248,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2541,(R Z7717 u94 94),Z2541,Z2541⟩,Z3320⟩,⟨⟨(R u15 Z525 15),(R (R Z5199 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1512,Z6492,Z1512,Z1512⟩,Z2750,Z3604⟩,⟨⟨(R u79 Z743 79),(R (R Z5528 u90 90) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),(R (R Z6956 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2911 u88 88),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),(R Z5585 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2027,Z7115,Z2027,Z2027⟩,Z2966⟩,⟨⟨(R u1 Z211 1),(R Z4825 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1085,Z5956,Z1085,Z1085⟩,⟨Z2352,(R (R Z7533 u24 24) u88 88),Z2352,Z2352⟩,Z3214⟩,⟨⟨Z397,(R Z5074 u90 90),Z397,Z397⟩,⟨Z1397,Z6326,Z1397,Z1397⟩,(R u49 Z2606 49),Z3418⟩,⟨⟨(R u15 Z634 15),(R (R Z5282 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1630 u24 24),Z6608,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R Z2802 u102 102),Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4136 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,(R (R Z5679 u38 38) u102 102),Z935,Z935⟩,⟨(R Z2104 u42 42),(R (R (R Z7400 u24 24) u88 88) u94 94),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3025 63)⟩,⟨⟨(R Z269 u38 38),(R Z4893 u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1179 u88 88),Z6040,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7556 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z434 65),(R Z5114 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1418,(R (R Z6368 u24 24) u88 88),Z1418,Z1418⟩,(R Z2668 u36 36),Z3500⟩,⟨⟨Z679,(R Z5372 u96 96),Z679,Z679⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R Z6779 u24 24) u88 88),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,(R u127 Z2841 127),Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4637,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z979,(R (R Z5791 u38 38) u102 102),Z979,Z979⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z7497 u24 24) u88 88),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u63 Z3126 63)⟩,⟨⟨(R Z299 u102 102),(R (R Z4966 u76 76) u90 90),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1289,Z6132,Z1289,Z1289⟩,⟨(R u49 Z2518 49),(R Z7640 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z482 u42 42),(R (R Z5160 u38 38) u102 102),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1499,Z6412,Z1499,Z1499⟩,(R u49 Z2717 49),Z3564⟩,⟨⟨Z715,(R (R Z5473 u38 38) u102 102),Z715,Z715⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z6887 u24 24) u88 88),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R Z2883 u24 24),Z3767⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4757 u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1046,(R (R (R Z5813 u38 38) u102 102) u112 112),Z1046,Z1046⟩,⟨Z2302,(R (R (R Z7514 u24 24) u88 88) u94 94),Z2302,Z2302⟩,Z3184⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1363,Z6264,Z1363,Z1363⟩,⟨(R u49 Z2546 49),Z7819,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3327⟩,⟨⟨Z567,(R Z5222 u90 90),Z567,Z567⟩,⟨Z1516,(R Z6512 u94 94),Z1516,Z1516⟩,Z2768,Z3616⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5536 u90 90) u96 96) u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),Z6973,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u49 Z2920 49),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3842,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z753 79),(R (R (R Z5551 u38 38) u90 90) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,(R (R Z7082 u24 24) u88 88),Z1977,Z1977⟩,(R u113 Z2940 113)⟩,⟨⟨Z179,(R Z4770 u90 90),Z179,Z179⟩,⟨Z1057,(R Z5828 u112 112),Z1057,Z1057⟩,⟨Z2318,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2318,Z2318⟩,Z3194⟩,⟨⟨Z364,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z364,Z364⟩,⟨Z1371,Z6288,Z1371,Z1371⟩,(R u113 (R u82 Z2571 82) 113),Z3355⟩,⟨⟨Z582,(R Z5236 u96 96),Z582,Z582⟩,⟨Z1525,Z6548,Z1525,Z1525⟩,(R Z2778 u38 38),Z3632⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3880,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,(R (R (R Z7309 u24 24) u88 88) u94 94),Z2039,Z2039⟩,Z2987⟩,⟨⟨(R u65 Z226 65),(R (R Z4855 u96 96) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1112,(R Z5986 u94 94),Z1112,Z1112⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z7539 u24 24) u88 88),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R Z3225 u94 94)⟩,⟨⟨(R Z404 u88 88),(R Z5084 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1402,(R (R Z6350 u24 24) u88 88),Z1402,Z1402⟩,(R u113 Z2632 113),Z3439⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5331 u38 38) u90 90) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6660,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z2808 63),Z3688⟩⟩,⟨⟨⟨Z88,(R Z4404 u90 90),Z88,Z88⟩,⟨Z950,(R (R (R Z5720 u38 38) u96 96) u102 102),Z950,Z950⟩,⟨(R u106 Z2116 106),(R (R Z7408 u24 24) u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R (R Z3068 u107 107) u124 124)⟩,⟨⟨Z275,(R (R (R Z4912 u38 38) u76 76) u102 102),Z275,Z275⟩,⟨Z1259,(R Z6060 u94 94),Z1259,Z1259⟩,⟨(R Z2476 u44 44),(R (R Z7565 u24 24) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z447 65),Z5135,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R (R Z6380 u24 24) u88 88),Z1447,Z1447⟩,(R u100 Z2679 100),Z3514⟩,⟨⟨Z688,(R (R Z5387 u38 38) u102 102),Z688,Z688⟩,⟨(R Z1786 u36 36),(R (R Z6797 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z2852 127),Z3746⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4732 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z999 82),(R (R (R Z5802 u38 38) u102 102) u107 107),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u106 Z2181 106),(R (R Z7502 u24 24) u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z315 15),(R (R Z4978 u76 76) u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1298,Z6156,Z1298,Z1298⟩,⟨(R u113 Z2527 113),Z7669,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u106 Z503 106),(R Z5166 u107 107),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1505,(R Z6450 u94 94),Z1505,Z1505⟩,(R u113 Z2732 113),Z3579⟩,⟨⟨(R Z722 u94 94),(R (R (R Z5479 u38 38) u102 102) u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z6947 u24 24) u88 88),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,Z2897,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z758,(R (R (R Z5556 u38 38) u90 90) u102 102),Z758,Z758⟩,⟨Z2001,(R (R Z7086 u24 24) u88 88),Z2001,Z2001⟩,(R u113 Z2952 113)⟩,⟨⟨Z194,(R (R Z4804 u38 38) u102 102),Z194,Z194⟩,⟨(R Z1070 u81 81),(R (R Z5869 u112 112) u124 124),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2342,(R (R Z7524 u24 24) u88 88),Z2342,Z2342⟩,Z3199⟩,⟨⟨(R Z377 u24 24),(R (R Z5049 u76 76) u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1388,Z6304,Z1388,Z1388⟩,(R u113 (R u82 Z2576 82) 113),Z3375⟩,⟨⟨(R Z590 u44 44),(R (R Z5264 u96 96) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6572,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2788,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z903 82),(R (R Z5659 u96 96) u112 112),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z7314 u24 24) u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R Z2991 u42 42)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4870 u38 38) u102 102) u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1148,Z6000,Z1148,Z1148⟩,⟨(R u106 Z2393 106),(R (R Z7546 u24 24) u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u1 Z411 1),(R Z5091 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1407,(R (R Z6356 u24 24) u88 88),Z1407,Z1407⟩,(R u113 Z2636 113),Z3458⟩,⟨⟨(R u79 Z659 79),Z5355,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6712,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z2820 63),Z3703⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z964 u81 81),(R (R (R Z5724 u38 38) u96 96) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z7436 u94 94),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3084⟩,⟨⟨Z285,(R (R Z4926 u76 76) u96 96),Z285,Z285⟩,⟨Z1277,Z6108,Z1277,Z1277⟩,⟨(R u49 Z2509 49),(R Z7581 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3260 127)⟩,⟨⟨Z455,(R (R Z5142 u96 96) u107 107),Z455,Z455⟩,⟨Z1471,(R (R Z6392 u24 24) u88 88),Z1471,Z1471⟩,(R Z2695 u124 124),Z3536⟩,⟨⟨Z693,(R (R (R Z5422 u38 38) u90 90) u102 102),Z693,Z693⟩,⟨(R u100 Z1797 100),(R (R Z6802 u24 24) u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2862,Z3759⟩⟩,⟨⟨⟨Z146,(R (R Z4740 u76 76) u96 96),Z146,Z146⟩,⟨(R u82 Z1011 82),(R (R (R Z5806 u38 38) u102 102) u107 107),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2204,(R (R Z7506 u24 24) u88 88),Z2204,Z2204⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1307,(R (R Z6238 u24 24) u88 88),Z1307,Z1307⟩,⟨(R u113 Z2534 113),Z7685,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3317⟩,⟨⟨(R u15 Z518 15),(R Z5189 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1509,Z6472,Z1509,Z1509⟩,(R u113 Z2743 113),Z3593⟩,⟨⟨(R u15 Z735 15),(R (R Z5519 u90 90) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,(R (R Z6952 u24 24) u88 88),Z1871,Z1871⟩,(R Z2908 u88 88),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R (R Z5574 u90 90) u107 107),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2006,(R (R Z7093 u24 24) u88 88),Z2006,Z2006⟩,(R u113 Z2958 113)⟩,⟨⟨(R u1 Z201 1),(R (R Z4820 u90 90) u107 107),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1075 u81 81),Z5918,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2347,(R (R Z7529 u24 24) u88 88),Z2347,Z2347⟩,Z3208⟩,⟨⟨Z386,(R (R Z5064 u38 38) u102 102),Z386,Z386⟩,⟨Z1393,Z6312,Z1393,Z1393⟩,(R u49 Z2596 49),Z3397⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5279 u38 38) u102 102) u107 107),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),Z6596,(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2797,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4108 u76 76) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5675 u38 38) u102 102),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z7319 u24 24) u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3018⟩,⟨⟨Z247,(R (R (R Z4874 u38 38) u102 102) u124 124),Z247,Z247⟩,⟨Z1171,Z6024,Z1171,Z1171⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7551 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1412,(R (R Z6361 u24 24) u88 88),Z1412,Z1412⟩,Z2656,Z3465⟩,⟨⟨Z676,(R (R (R Z5364 u38 38) u96 96) u102 102),Z676,Z676⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6737 u94 94),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u127 Z2834 127),Z3721⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4605 u38 38) u102 102) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z969 u81 81),(R (R Z5750 u96 96) u124 124),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u106 Z2172 106),(R (R Z7491 u24 24) u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R Z3096 u44 44)⟩,⟨⟨(R Z296 u102 102),(R (R Z4941 u76 76) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6120,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u49 Z2515 49),(R Z7634 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3265 63)⟩,⟨⟨Z473,(R Z5147 u96 96),Z473,Z473⟩,⟨(R Z1495 u94 94),(R (R Z6398 u24 24) u88 88),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u49 Z2706 49),Z3543⟩,⟨⟨Z706,(R (R Z5445 u38 38) u102 102),Z706,Z706⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6818 u94 94),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z2873,Z3763⟩⟩,⟨⟨⟨Z158,(R Z4750 u76 76),Z158,Z158⟩,⟨Z1025,(R (R Z5810 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2295,(R (R Z7511 u24 24) u88 88),Z2295,Z2295⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5009 u76 76) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1314 u18 18),(R Z6252 u94 94),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u49 Z2542 49),Z7766,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3321⟩,⟨⟨(R u15 Z531 15),(R Z5204 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1513,(R Z6496 u94 94),Z1513,Z1513⟩,Z2753,Z3613⟩,⟨⟨(R u79 Z744 79),(R Z5529 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),(R (R Z6957 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2912,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2028,Z7154,Z2028,Z2028⟩,Z2969⟩,⟨⟨(R u1 Z212 1),(R (R Z4829 u38 38) u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1086,Z5960,Z1086,Z1086⟩,⟨Z2358,(R (R Z7535 u24 24) u88 88),Z2358,Z2358⟩,Z3215⟩,⟨⟨(R Z400 u88 88),Z5076,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1398,Z6328,Z1398,Z1398⟩,(R u49 Z2610 49),Z3420⟩,⟨⟨Z643,(R (R (R Z5283 u38 38) u102 102) u124 124),Z643,Z643⟩,⟨(R Z1631 u24 24),Z6624,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z2803 u102 102),Z3663⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4176 u112 112),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z940,(R Z5702 u112 112),Z940,Z940⟩,⟨(R Z2105 u42 42),(R (R Z7401 u24 24) u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3035 63)⟩,⟨⟨(R Z270 u38 38),(R (R Z4899 u112 112) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z6046 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7561 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z437 65),(R Z5127 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z6372 u24 24) u88 88),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R Z2670 u36 36),Z3501⟩,⟨⟨Z682,(R (R Z5382 u38 38) u102 102),Z682,Z682⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R Z6793 u24 24) u88 88),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,(R u127 Z2846 127),Z3737⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4692 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z980,(R (R (R Z5792 u38 38) u102 102) u112 112),Z980,Z980⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z7498 u24 24) u88 88),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u63 Z3127 63)⟩,⟨⟨Z300,(R (R (R Z4968 u76 76) u90 90) u96 96),Z300,Z300⟩,⟨Z1291,Z6136,Z1291,Z1291⟩,⟨(R u49 Z2520 49),(R Z7641 u94 94),(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z483 u42 42),(R (R (R Z5161 u38 38) u102 102) u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1501,Z6416,Z1501,Z1501⟩,(R u49 Z2719 49),Z3566⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5475 u38 38) u102 102) u107 107),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z6918 u24 24) u88 88),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R Z2884 u24 24),Z3773⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4759 u38 38) u102 102),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1048,(R (R (R Z5814 u38 38) u102 102) u124 124),Z1048,Z1048⟩,⟨Z2303,(R (R (R Z7515 u24 24) u88 88) u94 94),Z2303,Z2303⟩,Z3185⟩,⟨⟨Z349,(R (R (R (R Z5023 u38 38) u76 76) u102 102) u107 107),Z349,Z349⟩,⟨Z1364,Z6268,Z1364,Z1364⟩,⟨(R u49 Z2547 49),Z7827,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3328⟩,⟨⟨Z568,(R (R Z5224 u90 90) u96 96),Z568,Z568⟩,⟨Z1517,(R Z6522 u94 94),Z1517,Z1517⟩,(R Z2774 u38 38),Z3617⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5538 u90 90) u96 96) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),Z6975,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u49 Z2921 49),Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25244 ok25244)
