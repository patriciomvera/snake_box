import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s30479 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 9003001997752602951730) (lf 90117)) (node (lf 11142112669538808283150) (lf 783705507516235792) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998018190) (lf 9297996782744185028662) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028021) (lf 108856349065224) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 81000833945388945089052676) (lf 963877533110681628) (lf 8707773038774536716358) (lf 81000833945388945089052676)) (node (lf 1531963) (lf 1116971880479064080) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 981894677446475848) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245805) (lf 972854491231846412) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1499287) (lf 1135014320561684532) (lf 1499287) (lf 1499287)) (node (lf 1564855) (lf 963856089681149980) (lf 1564855) (lf 1564855)) (node (lf 1585337443753328672) (lf 122604942196748) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3293443) (lf 129749620146212) (lf 3293443) (lf 3293443))) (node (node (lf 1564815) (lf 981897981551394894) (lf 1564815) (lf 1564815)) (node (lf 14564270277) (lf 1117010363385823276) (lf 14564270277) (lf 14564270277)) (node (lf 16846250155) (lf 122608700391480) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 107756703383590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 10939293740) (lf 990900775847247928) (lf 1335435)) (node (lf 92487031319406406334308386) (lf 7379517363785671557136) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 598033) (lf 864793388674187322) (lf 598033) (lf 598033)) (node (lf 16712130743) (lf 882803388063301640) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171471) (lf 109962102112300) (lf 8117540285406610391122) (lf 1171471)) (node (lf 7010609527555859234970) (lf 6715425576528734748700) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12765561280206010400794) (lf 1135019264605814860) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 9445872513900345131228) (lf 8117333081340843999244) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537361555) (lf 900822190994817082) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 98961684070444) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 14965735460) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 891810587452260388) (lf 3391773) (lf 3391773))) (node (node (lf 303139) (lf 1117010366271782998) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 7084369478396991160372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307833233612) (lf 1099000917242314812) (lf 130307833233612) (lf 130307833233612)) (node (lf 3342663) (lf 801734195918815274) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 900809545336029200) (lf 7969876248729490063420) (lf 2617319431)) (node (lf 31339638579237) (lf 7527136352371890192400) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995625029) (lf 900825486107148352) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710125068344) (lf 972880879511109640) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1187857) (lf 819750800632234030) (lf 1187857) (lf 1187857)) (node (lf 35738221977645) (lf 7379535384781250838556) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241869909) (lf 138546787516500) (lf 6241869909) (lf 6241869909)) (node (lf 2105535) (lf 7453331359479384997900) (lf 2105535) (lf 2105535))) (node (node (lf 10478164998020239958028) (lf 1135014320964337722) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1026932878649893058) (lf 963872580610506796) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443613413) (lf 134153237332004) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 972880879511109668) (lf 3211559) (lf 3211559))) (node (node (lf 10847144912192639614982) (lf 6862891436130552741904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241755149) (lf 900818887158333492) (lf 6241755149) (lf 6241755149)) (node (lf 7852679251) (lf 1004421477447696454) (lf 7852679251) (lf 7852679251)) (node (lf 3490139) (lf 8707709972986590625834) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10403029131) (lf 107212853051420) (lf 8707755023276515573828) (lf 10403029131)) (node (lf 31339772796951) (lf 918813496337596432) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713788950) (lf 7600977402648716738632) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980598971) (lf 1098989367538040840) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 1135002774548742190) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472885) (lf 8043681221830785957916) (lf 139101174472885) (lf 139101174472885)) (node (lf 68725718556701) (lf 122608700391432) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 7969939272735994298380) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 981894683016511560) (lf 221199) (lf 221199)) (node (lf 8486466154191170060422) (lf 927853678659469356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2040037) (lf 134153237332006) (lf 2040037) (lf 2040037)) (node (lf 3227955) (lf 1062964968028782628) (lf 3227955) (lf 3227955))) (node (node (lf 24741897609229) (lf 927820693310373904) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464516) (lf 98963563380788) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727597867093) (lf 1062972122370768988) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375473) (lf 972875381952938034) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155655) (lf 3375485) (lf 972880879511109688) (lf 155655)) (node (lf 11745452175) (lf 6862999522521609830416) (lf 11745452175) (lf 11745452175)) (node (lf 5302231057) (lf 9150449851752004452406) (lf 5302231057) (lf 5302231057)) (node (lf 9298276040563618513076) (lf 134148203511816) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112709673787531) (lf 107212853608476) (lf 9002956972751445442630) (lf 112709673787531)) (node (lf 67623924949035) (lf 819740897712635932) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973385289) (lf 927853679062138956) (lf 5973385289) (lf 5973385289)) (node (lf 139105067180221) (lf 765688905285812236) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282159239) (lf 918841538581725238) (lf 12282159239) (lf 12282159239)) (node (lf 11806208975238779568160) (lf 1116978477548830748) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876647) (lf 1004418175020449804) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 846770192460890148) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 1135020368882270286) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233316286277107722) (lf 1135043453861691436) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722662957) (lf 122609640030264) (lf 62129722662957) (lf 62129722662957)) (node (lf 3473729) (lf 882808885621522470) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 734172510832263184) (lf 1062960569982206008) (lf 7158066364012550996100)) (node (lf 133602945179827) (lf 819734304535265296) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728595) (lf 9150449853951027707962) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 107756703383560) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154239495) (lf 10939433004) (lf 9003074072938827055186) (lf 3154239495)) (node (lf 9224227823600260169882) (lf 810733700471226396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139091) (lf 1117005965339295822) (lf 138003542139091) (lf 138003542139091)) (node (lf 9335178535360133824700) (lf 7231925394598193938444) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698111123) (lf 927843788759089210) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 837769590141796396) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 122608700391460) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 1062947375842476068) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 119859854573658) (lf 1400995) (lf 1400995)) (node (lf 7315497035) (lf 7084387492795500675124) (lf 7315497035) (lf 7315497035)) (node (lf 1957999) (lf 1004413780731969604) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 9002812842170206535722) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355901063) (lf 927831143100301328) (lf 8117477222917199183932) (lf 13355901063)) (node (lf 64324987412517) (lf 864770300809052176) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672078421) (lf 918839884616663104) (lf 64327672078421) (lf 64327672078421)) (node (lf 17249018101) (lf 891820483057057800) (lf 17249018101) (lf 17249018101))) (node (node (lf 10805715085) (lf 918829992434565166) (lf 10805715085) (lf 10805715085)) (node (lf 68723839311917) (lf 9150422815860589019164) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718605909) (lf 1117012562409291866) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 9002857861673805905932) (lf 2056383) (lf 2056383))) (node (node (lf 103914386186381) (lf 927848738507571264) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 900825483422728236) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 12818251814) (lf 7449927719) (lf 7449927719)) (node (lf 3195179) (lf 891820483057057828) (lf 3195179) (lf 3195179))) (node (node (lf 90068884478223274941366282) (lf 7600761199080276983824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 7600977391653600460852) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 1004418179181199434) (lf 16577896691) (lf 16577896691)) (node (lf 3440993) (lf 9002893906963499352106) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13624270987) (lf 878300893853155356) (lf 8707773037675025088580) (lf 13624270987)) (node (lf 65424633258023) (lf 9150512881256066826256) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 9150503904843137646664) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 1062968266563715080) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147990675) (lf 878304193998700596) (lf 12147990675) (lf 12147990675)) (node (lf 1135012671898730676) (lf 8043699236229295472668) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 139103053766813) (lf 122609103093768) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969217) (lf 8707836057283482812428) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319067) (lf 1135017070347386952) (lf 1319067) (lf 1319067)) (node (lf 48933166964805) (lf 112157702848556) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 1004410480452206634) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 1098997064119549988) (lf 3424567) (lf 3424567))) (node (node (lf 59926403964941) (lf 79172353753104) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 963869283820683316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329300533) (lf 765688905285599240) (lf 68727329300533) (lf 68727329300533)) (node (lf 3506545) (lf 7969840214434912895026) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 891820483057057848) (lf 1138821)) (node (lf 1071961176664260750) (lf 7600869285471334072336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 647185) (lf 918834387058524214) (lf 647185) (lf 647185)) (node (lf 1135043461982748852) (lf 93462246801416) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 112710479126669) (lf 98966985670700) (lf 9003002008747719229510) (lf 112710479126669)) (node (lf 103916399648939) (lf 918820090991181852) (lf 103916399648939) (lf 103916399648939)) (node (lf 136903762043081) (lf 963882476215369804) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224719037) (lf 1062926485121449996) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1777825) (lf 963877534855512118) (lf 1777825) (lf 1777825)) (node (lf 11806492703664705568800) (lf 837765192095219756) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925349) (lf 1099000914021089292) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 945849385739436068) (lf 3326217) (lf 3326217))) (node (node (lf 532513) (lf 119859854393428) (lf 532513) (lf 532513)) (node (lf 129207314784459) (lf 8043600166933097791534) (lf 129207314784459) (lf 129207314784459)) (node (lf 68726792233005) (lf 129757338239032) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178821) (lf 1098981670956531750) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 783715955024183312) (lf 1098993765584617528) (lf 4630585349)) (node (lf 133603213631667) (lf 7379535378184181071888) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970954113218) (lf 927843785336537146) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528440393785) (lf 118753161838600) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11745239183) (lf 119857706909740) (lf 9003074078436385194076) (lf 11745239183)) (node (lf 35738222026781) (lf 6863008536317934354460) (lf 35738222026781) (lf 35738222026781)) (node (lf 120410684874907) (lf 9298140911126400680014) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056879) (lf 846753699786588172) (lf 1056879) (lf 1056879))) (node (node (lf 8043618171440365453450) (lf 963872585778118714) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734412128261) (lf 100061195714604) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 115461539381284) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 111055640920100) (lf 3522847) (lf 3522847))) (node (node (lf 10773348923200854310916) (lf 136350381572208) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 9150422829054728552500) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 990899682979577924) (lf 16040943823) (lf 16040943823)) (node (lf 3424597) (lf 990885382684344362) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205138888510980100) (lf 981874338628845584) (lf 8117540273311982485564) (lf 9740205138888510980100)) (node (lf 64325524299813) (lf 7600959357463881646096) (lf 64325524299813) (lf 64325524299813)) (node (lf 12544200349672429731908) (lf 105560633147456) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1153058410315284696) (lf 1062957271447273480) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5570453523) (lf 95668451049518) (lf 5570453523) (lf 5570453523)) (node (lf 68723570810909) (lf 7600923335263932383260) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241820749) (lf 12818087944) (lf 6241820749) (lf 6241820749)) (node (lf 1958111) (lf 7969876222341210996748) (lf 1958111) (lf 1958111))) (node (node (lf 14832345229) (lf 105564055928896) (lf 14832345229) (lf 14832345229)) (node (lf 113812943986823) (lf 105560632983596) (lf 113812943986823) (lf 113812943986823)) (node (lf 2023655) (lf 111063492804646) (lf 2023655) (lf 2023655)) (node (lf 3391789) (lf 990899676335603748) (lf 3391789) (lf 3391789))) (node (node (lf 129205167055019) (lf 9150287701274697891856) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713566560397) (lf 9298077846437966217268) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 1099000918181838922) (lf 16577880275) (lf 16577880275)) (node (lf 3162467) (lf 8117540263416377835562) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7453250302387237781643) (lf 864780749122306076) (lf 8707809066472044118084) (lf 7453250302387237781643)) (node (lf 1107989974220161174) (lf 79172354080784) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804116164759) (lf 9150512912042392404040) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366077) (lf 76968364376076) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12147990661) (lf 107214463991860) (lf 12147990661) (lf 12147990661)) (node (lf 1135012671898681500) (lf 927827290783072284) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 138553297944732) (lf 122610311200776) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249018049) (lf 9003074034455920082956) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826977) (lf 963882483530252364) (lf 1826977) (lf 1826977)) (node (lf 48933166964745) (lf 981897974504865836) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181262891) (lf 122607492333618) (lf 7181262891) (lf 7181262891)) (node (lf 3277113) (lf 801734195516096550) (lf 3277113) (lf 3277113))) (node (node (lf 59927477723149) (lf 6862972500923845558288) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731147) (lf 1116991671688364084) (lf 7449731147) (lf 7449731147)) (node (lf 112434676557187077582258228) (lf 972854491231649800) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3277173) (lf 8707746006181656166450) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 990899676335603768) (lf 1138823)) (node (lf 12886327440) (lf 810727105280507920) (lf 12886327440) (lf 12886327440)) (node (lf 925773) (lf 9150548930943806783542) (lf 925773) (lf 925773)) (node (lf 7986667575) (lf 1062942977795899400) (lf 7986667575) (lf 7986667575))) (node (node (lf 918813498284261508) (lf 102265520603180) (lf 8117540281008563880010) (lf 918813498284261508)) (node (lf 138001394393259) (lf 1134992876326191132) (lf 138001394393259) (lf 138001394393259)) (node (lf 136354006221000) (lf 9150548943038434689100) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664527069) (lf 7231889365801174908940) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107144219) (lf 1116992774085738550) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 837768490630152236) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 122606955348004) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 1098971775351734308) (lf 3326221) (lf 3326221))) (node (node (lf 1319057) (lf 136352529055828) (lf 1319057) (lf 1319057)) (node (lf 8634058124478226456770) (lf 963865985285799982) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104127639757) (lf 1004410481660166204) (lf 139104127639757) (lf 139104127639757)) (node (lf 3293509) (lf 990910671452045350) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155205) (lf 837759150552727568) (lf 1099008059235991608) (lf 1155205)) (node (lf 8929061900174174208146) (lf 837748703044780048) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929206034056095482002) (lf 1135009369001164858) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 882808885621522440) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11745222791) (lf 136350381572140) (lf 11745222791) (lf 11745222791)) (node (lf 68723570860085) (lf 8043600157037493141532) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675162) (lf 1117010363385823316) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 990868890009927692) (lf 2105595) (lf 2105595))) (node (node (lf 10478164982626875817996) (lf 102265521045562) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 97926681115941660810297348) (lf 864793387331960876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 120959097602084) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 134148203675684) (lf 3260709) (lf 3260709))) (node (node (lf 56628540203047) (lf 1135043458626453624) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241755205) (lf 864790092018352180) (lf 6241755205) (lf 6241755205)) (node (lf 16040714415) (lf 1098986074036666436) (lf 16040714415) (lf 16040714415)) (node (lf 3490135) (lf 7305757423382114566186) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2885787659) (lf 1116982327450206224) (lf 9003002003250161090620) (lf 2885787659)) (node (lf 16443220149) (lf 9150485859658302554128) (lf 16443220149) (lf 16443220149)) (node (lf 1761367) (lf 9150548936441364922432) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 1062958370958917640) (lf 8255135803) (lf 8255135803))) (node (node (lf 1728659) (lf 981891932828155950) (lf 1728659) (lf 1728659)) (node (lf 139101174472891) (lf 9150449837458353291292) (lf 139101174472891) (lf 139101174472891)) (node (lf 6241755165) (lf 14965735432) (lf 6241755165) (lf 6241755165)) (node (lf 8658067577) (lf 8707754992490189996044) (lf 8658067577) (lf 8658067577))) (node (node (lf 270363) (lf 927851485340483656) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 109956800512044) (lf 118211393151111) (lf 118211393151111)) (node (lf 16711999689) (lf 120959097602086) (lf 16711999689) (lf 16711999689)) (node (lf 3457327) (lf 1098987168514752548) (lf 3457327) (lf 3457327))) (node (node (lf 1053937981793255562) (lf 819734300642869264) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130306960629957) (lf 927840486801653812) (lf 130306960629957) (lf 130306960629957)) (node (lf 16309182643) (lf 1099000918718709842) (lf 16309182643) (lf 16309182643)) (node (lf 3178861) (lf 9003074050948594499626) (lf 3178861) (lf 3178861)))) (node (node (node (lf 24740957921293) (lf 927848736091652124) (lf 9002983993249698086980) (lf 24740957921293)) (node (lf 66524816023607) (lf 9150548910053085855760) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061571222) (lf 1117002666804412488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419772) (lf 846753699786424332) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838659591) (lf 98966986162228) (lf 5838659591) (lf 5838659591)) (node (lf 516151) (lf 981870486714220572) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 105012755988492) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 103358119854116) (lf 3195139) (lf 3195139))) (node (node (lf 1826971) (lf 1135019267223158860) (lf 1826971) (lf 1826971)) (node (lf 5973286921) (lf 7516880940) (lf 5973286921) (lf 5973286921)) (node (lf 15906726059) (lf 1004423675128807474) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 1062942977795899430) (lf 3391803) (lf 3391803))) (node (node (lf 11068532865973856010252) (lf 7600842263873569800208) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 131405532684431) (lf 7527109351664846848054) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028083) (lf 97859890610184) (lf 139104933028083) (lf 139104933028083)) (node (lf 3375481) (lf 9002920932959310135346) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 9003074055346641010738) (lf 155653)) (node (lf 11142328850567594852390) (lf 9150368766067990708240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8781650092016033906830) (lf 7527136373262611120182) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641205941) (lf 115454224138248) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 81000834017446539126980612) (lf 981874339434151964) (lf 9002920943954426413126) (lf 81000834017446539126980612)) (node (lf 33539064487979) (lf 1134986279256981520) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426882133) (lf 1117002666804641864) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105067245789) (lf 990868890009763852) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1761431) (lf 837769597188259894) (lf 1761431) (lf 1761431)) (node (lf 1564847) (lf 9150548916650155622428) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 882810539720867852) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 134148203528228) (lf 3318163) (lf 3318163))) (node (node (lf 1826959) (lf 113260637323342) (lf 1826959) (lf 1826959)) (node (lf 118760746303684) (lf 119854284357676) (lf 118760746303684) (lf 118760746303684)) (node (lf 15772246187) (lf 122608834625592) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 118753161838630) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 102265520676922) (lf 1098987168514752568) (lf 1597579)) (node (lf 92487031301390908245950482) (lf 7527091316375616405520) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7583899665) (lf 7896071256936496496698) (lf 7583899665) (lf 7583899665)) (node (lf 16577880279) (lf 1062947375842476040) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 109964249595948) (lf 8707836095766389784658) (lf 3154255887)) (node (lf 9224227824150620029098) (lf 6862999529118679597084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696388745191374874) (lf 963883575726997582) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445872513900345131196) (lf 8707628891700623392780) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537361547) (lf 900827140340645946) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 98963563118636) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 105015977410596) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 909824986230177828) (lf 3440925) (lf 3440925))) (node (node (lf 319523) (lf 1117010368419266646) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 819754093865517108) (lf 1679437) (lf 1679437)) (node (lf 138554371817676) (lf 891820491177246788) (lf 138554371817676) (lf 138554371817676)) (node (lf 3162443) (lf 6936777505910978658346) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 900827137522073616) (lf 8117450201319434911804) (lf 4764803079)) (node (lf 64325255864371) (lf 7600923328666862616592) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045651) (lf 9298059838636526469184) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130805) (lf 990895278289027080) (lf 16712130805) (lf 16712130805))) (node (node (lf 1140957193) (lf 878301994572759086) (lf 1140957193) (lf 1140957193)) (node (lf 35738221977629) (lf 7527109337371195686940) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241869901) (lf 9150566962934502342742) (lf 6241869901) (lf 6241869901)) (node (lf 2056439) (lf 7969840193544191967244) (lf 2056439) (lf 2056439))) (node (node (lf 10537361549) (lf 900825489529700416) (lf 10537361549) (lf 10537361549)) (node (lf 8412634141899923931268) (lf 102262098051116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 134155384815652) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 990895278289027108) (lf 3309863) (lf 3309863))) (node (node (lf 1400875) (lf 7084252365015470014480) (lf 1400875) (lf 1400875)) (node (lf 7315496973) (lf 900818889037381684) (lf 7315496973) (lf 7315496973)) (node (lf 7852679219) (lf 1004423676470984774) (lf 7852679219) (lf 7852679219)) (node (lf 3318163) (lf 9002857878166480322602) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476770955) (lf 783715955829489692) (lf 9002902928456405270596) (lf 11476770955)) (node (lf 31339772698647) (lf 9150503874056812068880) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713690646) (lf 918844280784126024) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16846315739) (lf 990907372917112840) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 1135014320159031342) (lf 14161436819) (lf 14161436819)) (node (lf 139101174472861) (lf 900805694897848348) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718491165) (lf 108864469516296) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056889) (lf 8117513225325939146764) (lf 1056889) (lf 1056889))) (node (node (lf 188431) (lf 109962102440008) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 112155823800364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876169) (lf 134155384815654) (lf 1876169) (lf 1876169)) (node (lf 3277107) (lf 1098993765584617508) (lf 3277107) (lf 3277107))) (node (node (lf 59926403964965) (lf 79170474704912) (lf 59926403964965) (lf 59926403964965)) (node (lf 990904631520952460) (lf 1116991671688134708) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867061) (lf 1099000919389798492) (lf 68727597867061) (lf 68727597867061)) (node (lf 3408241) (lf 990889780730855474) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 990895278289027128) (lf 155659)) (node (lf 16040452267) (lf 7084360451406527102992) (lf 16040452267) (lf 16040452267)) (node (lf 647241) (lf 7527172402059630149686) (lf 647241) (lf 647241)) (node (lf 1135043461982863540) (lf 3758407688) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 112710479093899) (lf 1134996726765027356) (lf 8117540278809540624454) (lf 112710479093899)) (node (lf 94902964506261946789871642) (lf 837755296490553372) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901717) (lf 8043708269816829296716) (lf 8120901717) (lf 8120901717)) (node (lf 139105067049149) (lf 846753699786440716) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642887) (lf 927848737836482614) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601592) (lf 1134992876326748188) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942183) (lf 1004421473555382284) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 882798990016725028) (lf 3227913) (lf 3227913))) (node (node (lf 270365) (lf 117658683621460) (lf 270365) (lf 270365)) (node (lf 120410416455883) (lf 810743596075876398) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 118760074313784) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506497) (lf 945859281344233510) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 878287698908119056) (lf 1098989367538040888) (lf 1089541)) (node (lf 102816485367955) (lf 9150404794865009737744) (lf 102816485367955) (lf 102816485367955)) (node (lf 50033618231379) (lf 9298023806540972556346) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 108856349229064) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 13086916652) (lf 8707854113463434182744) (lf 5301985295)) (node (lf 1548349) (lf 810733702350274588) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 1135020364117213262) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872510601273245884) (lf 7969795157547918180364) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12550627467) (lf 927848738104918074) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 864791188308672556) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 122608834625572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 1098976173398310948) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 1117012565295038554) (lf 1466531) (lf 1466531)) (node (lf 5167996941) (lf 7379535397975390371892) (lf 5167996941) (lf 5167996941)) (node (lf 7584211023) (lf 945863686705791044) (lf 7584211023) (lf 7584211023)) (node (lf 3244369) (lf 846770192461004842) (lf 3244369) (lf 3244369)))) (node (node (node (lf 108861718642823) (lf 927848735286345744) (lf 8707773033276978577468) (lf 108861718642823)) (node (lf 33538930286629) (lf 9150449830861283524624) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327403610181) (lf 9150503900445091135552) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303956283609) (lf 945863679390810120) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 87970662170764) (lf 918841538044854318) (lf 87970662170764) (lf 87970662170764)) (node (lf 68723839311901) (lf 9297996768450533867548) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398294557) (lf 1135026961187209306) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 7305793435686459179020) (lf 2023663) (lf 2023663))) (node (node (lf 10805813389) (lf 105564055699520) (lf 10805813389) (lf 10805813389)) (node (lf 98531217785703672605851654) (lf 918839882200645676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 105015977410598) (lf 7986798631) (lf 7986798631)) (node (lf 3244331) (lf 909834881834975268) (lf 3244331) (lf 3244331))) (node (node (lf 90068884532266470469812234) (lf 702640712344371216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59929625468941) (lf 918833285667848244) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846332147) (lf 1004421477716131914) (lf 16846332147) (lf 16846332147)) (node (lf 3490145) (lf 8707755008982864412714) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11476885643) (lf 819744752848519196) (lf 9002920942854914785348) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 9298086833846011674640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 927851480038883400) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 1062970465587003400) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286277) (lf 864790095440904244) (lf 1286277) (lf 1286277)) (node (lf 9298023808194401697948) (lf 918820093407363100) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139103053652125) (lf 115461539381256) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056833) (lf 9002983962463372509196) (lf 1056833) (lf 1056833))) (node (node (lf 1319063) (lf 927853684363739212) (lf 1319063) (lf 1319063)) (node (lf 40136939708425) (lf 1117004865827602476) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255283307) (lf 1004423674591936554) (lf 8255283307) (lf 8255283307)) (node (lf 3506487) (lf 1062970465587003428) (lf 3506487) (lf 3506487))) (node (node (lf 33538124849165) (lf 1116971880478507024) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472097415308) (lf 9150548929844295155764) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727329169461) (lf 76969572139016) (lf 68727329169461) (lf 68727329169461)) (node (lf 3539313) (lf 8117414167024857743410) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 909834881834975288) (lf 1204357)) (node (lf 1581231) (lf 810727103401459728) (lf 1581231) (lf 1581231)) (node (lf 7583948817) (lf 981884780365381686) (lf 7583948817) (lf 7583948817)) (node (lf 2023543) (lf 846770192460890120) (lf 2023543) (lf 2023543))) (node (node (lf 112710479093893) (lf 98960543219756) (lf 9003074066341757288518) (lf 112710479093893)) (node (lf 103916399648923) (lf 85767544471580) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 981896874993287244) (lf 14564384969) (lf 14564384969)) (node (lf 141304224653533) (lf 6567806579146423091212) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14496825494) (lf 981891933365026870) (lf 14496825494) (lf 14496825494)) (node (lf 12953559201) (lf 864786790262095916) (lf 12953559201) (lf 12953559201)) (node (lf 1990885) (lf 12818104356) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 972870983906312228) (lf 3195149) (lf 3195149))) (node (node (lf 1319069) (lf 10939662420) (lf 1319069) (lf 1319069)) (node (lf 120410282221707) (lf 837765195719196718) (lf 120410282221707) (lf 120410282221707)) (node (lf 110016824881924623630630988) (lf 134153237332024) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195205) (lf 891820483057057830) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 810737552788455440) (lf 1062968266563715128) (lf 2483134469)) (node (lf 6863008549520194945170) (lf 7527109330774125920272) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 981902380672499858) (lf 102262098264122) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926621122617) (lf 120952453529608) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13892722831) (lf 119859854393388) (lf 13892722831) (lf 13892722831)) (node (lf 68723839311931) (lf 7084369465202851627036) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003407790235) (lf 1117005965339525198) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007735) (lf 882782497342423052) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 963877535123947578) (lf 1286173) (lf 1286173)) (node (lf 97926681115943860034904130) (lf 963870381587218476) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 122609640030244) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 118753161838628) (lf 3178789) (lf 3178789))) (node (node (lf 10773348927598900822020) (lf 136352529055856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625469003) (lf 864790090139303988) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943791) (lf 1004423676336767044) (lf 16040943791) (lf 16040943791)) (node (lf 3359063) (lf 1062942977796014122) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188989884648439812) (lf 981891930814890000) (lf 8707836083671761879100) (lf 1188989884648439812)) (node (lf 12685058227) (lf 900799095949033488) (lf 12685058227) (lf 12685058227)) (node (lf 12544308438262711230546) (lf 1116998268757901376) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2056315) (lf 1098986069003108360) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 107214061338670) (lf 1237139) (lf 1237139)) (node (lf 68723570745373) (lf 864776895999770652) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389369941) (lf 14965571592) (lf 8389369941) (lf 8389369941)) (node (lf 1958079) (lf 8117450174931155845132) (lf 1958079) (lf 1958079))) (node (node (lf 14832607389) (lf 107215269527616) (lf 14832607389) (lf 14832607389)) (node (lf 127008023060679) (lf 1116998268757737516) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892551) (lf 115461539381286) (lf 1892551) (lf 1892551)) (node (lf 3457325) (lf 1062957271447273508) (lf 3457325) (lf 3457325))) (node (node (lf 129204361715851) (lf 9297861653864642740240) (lf 129204361715851) (lf 129204361715851)) (node (lf 130306960629963) (lf 927840484922605620) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577880243) (lf 1004421478253002834) (lf 16577880243) (lf 16577880243)) (node (lf 3260771) (lf 8707836073776157229098) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1155085) (lf 900809546141335580) (lf 9002956971651933814852) (lf 1155085)) (node (lf 135252682399894) (lf 1116971880478834704) (lf 135252682399894) (lf 135252682399894)) (node (lf 135804116066455) (lf 963880277192114248) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329235005) (lf 765688905285795852) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 98966516678788) (lf 963877534721294388) (lf 98966516678788) (lf 98966516678788)) (node (lf 1564735) (lf 8043708243428550230044) (lf 1564735) (lf 1564735)) (node (lf 1135028616763637916) (lf 129757338238984) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 141304157634752) (lf 93461307244580) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1269911) (lf 981896882039767116) (lf 1269911) (lf 1269911)) (node (lf 5973286981) (lf 113257214492716) (lf 5973286981) (lf 5973286981)) (node (lf 16040960235) (lf 1004406082942500914) (lf 16040960235) (lf 16040960235)) (node (lf 3309881) (lf 93462246801446) (lf 3309881) (lf 3309881))) (node (node (lf 11068316684945203691532) (lf 7084333429808762830864) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 131405532717255) (lf 1135006070466281524) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434528969722038816768052) (lf 1062926485121237000) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3309941) (lf 9002893911361545863218) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1062957271447273528) (lf 1204359)) (node (lf 1466419) (lf 9150395787665754980368) (lf 1466419) (lf 1466419)) (node (lf 630801) (lf 1116992771199991862) (lf 630801) (lf 630801)) (node (lf 16712130803) (lf 1098971775351734280) (lf 16712130803) (lf 16712130803))) (node (node (lf 918820095555379338) (lf 102259078152236) (lf 8707854105766852788298) (lf 918820095555379338)) (node (lf 138001394393243) (lf 6715398554930970476572) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 981896876469731404) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 7305676342096147333132) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3959644179) (lf 1135007172595253302) (lf 3959644179) (lf 3959644179)) (node (lf 565315) (lf 864790088797028396) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 105015306240036) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 97860293378084) (lf 3375377) (lf 3375377))) (node (node (lf 1581217) (lf 138551552344148) (lf 1581217) (lf 1581217)) (node (lf 8043708269824413548682) (lf 1116988373153480750) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104127590605) (lf 1004413780195098684) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342661) (lf 1062968266563715110) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 878304191582781456) (lf 7305793462074738245692) (lf 13221601413)) (node (lf 8929061901273685835922) (lf 9150422809263519252496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076883) (lf 7527172407557188288576) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950812216) (lf 891816085010481160) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706439) (lf 136352529055788) (lf 13892706439) (lf 13892706439)) (node (lf 33539064438813) (lf 819740901605031964) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029609626) (lf 119854284357716) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 1062926485121597452) (lf 2105591) (lf 2105591))) (node (node (lf 10478164998020239958042) (lf 107214866874426) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 97926681115943859833552900) (lf 900822184887795756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1941733) (lf 122610311200804) (lf 1941733) (lf 1941733)) (node (lf 3309861) (lf 882808885621522468) (lf 3309861) (lf 3309861))) (node (node (lf 56628003266567) (lf 702640709660016656) (lf 56628003266567) (lf 56628003266567)) (node (lf 7315497029) (lf 9150449850652492824628) (lf 7315497029) (lf 7315497029)) (node (lf 1076488969238724782) (lf 1099000917779185732) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3539287) (lf 7748479281151949111338) (lf 3539287) (lf 3539287)))) (node (node (node (lf 5033271307) (lf 1116999919636250640) (lf 9003074060844199149628) (lf 5033271307)) (node (lf 134153036538034) (lf 9298059812248247402512) (lf 134153036538034) (lf 134153036538034)) (node (lf 48934106587159) (lf 981890279399964736) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599027) (lf 1098987168514752520) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 95668451278894) (lf 12013723795) (lf 12013723795)) (node (lf 139100906021045) (lf 9298023790048298139676) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389369885) (lf 105015977410568) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 8117477196528920117260) (lf 8658067569) (lf 8658067569))) (node (node (lf 270359) (lf 927851487487967304) (lf 270359) (lf 270359)) (node (lf 8486466157489772093634) (lf 109958679560236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2040039) (lf 122610311200806) (lf 2040039) (lf 2040039)) (node (lf 3506479) (lf 1098989367538040868) (lf 3506479) (lf 3506479))) (node (node (lf 1053944578863022218) (lf 864770297587662864) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793800333) (lf 9150512901047276126260) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 1004423677678944344) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3244397) (lf 846774590507515954) (lf 3244397) (lf 3244397)))) (node (node (node (lf 42333143965709) (lf 89620667334684) (lf 8707854102468317904964) (lf 42333143965709)) (node (lf 66524816023605) (lf 9298122862643030704144) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061472918) (lf 1135017065582329928) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 882782497342259212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 1116991674574110772) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 85769423847452) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 122604942032908) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 107756703236132) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 1135019269370642508) (lf 1237135) (lf 1237135)) (node (lf 119310502125765) (lf 136347495596076) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 1099000916571226162) (lf 16040943819) (lf 16040943819)) (node (lf 3473723) (lf 97860293378086) (lf 3473723) (lf 3473723))) (node (node (lf 1433647) (lf 783705505637187600) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 837769591886659638) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905641320629) (lf 3758391304) (lf 136905641320629) (lf 136905641320629)) (node (lf 3408249) (lf 8117540267814424346674) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 882808885621522488) (lf 286725)) (node (lf 11142328850567594852366) (lf 9297942718657935556624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 647245) (lf 864791189650931766) (lf 647245) (lf 647245)) (node (lf 139104664461493) (lf 118753161674760) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 81000834017453136196747268) (lf 981891931620196380) (lf 8117513257211776352326) (lf 81000834017453136196747268)) (node (lf 67624059232299) (lf 9298275985030361579536) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973401673) (lf 1135017065582559304) (lf 5973401673) (lf 5973401673)) (node (lf 139105067245757) (lf 1062926485121433612) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 981870488190664732) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 1004410478438940684) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 801734195516096548) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627507527822) (lf 113262784806990) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 136347495825452) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 122609103093816) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408193) (lf 120952453529638) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 112163272884259) (lf 972888576092618808) (lf 1335443)) (node (lf 92487031319405306755432466) (lf 819734302656217104) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 925713) (lf 8043645209526441345082) (lf 925713) (lf 925713)) (node (lf 16577880247) (lf 1098976173398310920) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 112161125400620) (lf 9002984000946279481426) (lf 5301739535)) (node (lf 9224227824150620029082) (lf 7084360458003596869660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388745191309338) (lf 981897974504915022) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445872513900345000124) (lf 9002776796880513089548) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550643867) (lf 918836589504331834) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 1116991671687872556) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 122608163455012) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 972875381952888868) (lf 3473693) (lf 3473693))) (node (node (lf 352291) (lf 1135024766928781398) (lf 352291) (lf 352291)) (node (lf 5167996997) (lf 7896026217641687826484) (lf 5167996997) (lf 5167996997)) (node (lf 1135037413930598604) (lf 1004411581708681284) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3195211) (lf 7231925411090868355114) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 918823943845543952) (lf 8707746011679214305340) (lf 4765048839)) (node (lf 33538661834789) (lf 864770298930003984) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158341) (lf 7600977398250670227520) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554777) (lf 1062952873400696840) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10035172900632860393480) (lf 837765199141748782) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723839311925) (lf 837755298235498524) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369947) (lf 1117010363386036310) (lf 8389369947) (lf 8389369947)) (node (lf 2056431) (lf 8117414146134136815628) (lf 2056431) (lf 2056431))) (node (node (lf 12684861595) (lf 918839888039215168) (lf 12684861595) (lf 12684861595)) (node (lf 1026930679425286276) (lf 1116994970222805036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 105014769303590) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 1062952873400696868) (lf 3326247) (lf 3326247))) (node (node (lf 32438747504683) (lf 7379400270195359711248) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625468997) (lf 9150485879449511854132) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986896947) (lf 1098987168514752575) (lf 7986896947) (lf 7986896947)) (node (lf 3375457) (lf 7969876238833885413418) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13624254603) (lf 878297595318222876) (lf 7748542345840383574084) (lf 13624254603)) (node (lf 65424767508519) (lf 927820693713305616) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 7896125307828606435400) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 1062964968028782600) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286291) (lf 819754099167117364) (lf 1286291) (lf 1286291)) (node (lf 139100905971869) (lf 9298059818845317169180) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103053766861) (lf 122608834625544) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658034753) (lf 9002956940865608237068) (lf 8658034753) (lf 8658034753))) (node (node (lf 516111) (lf 109964249923656) (lf 516111) (lf 516111)) (node (lf 1646665) (lf 963882476215304236) (lf 1646665) (lf 1646665)) (node (lf 2040009) (lf 122606955462698) (lf 2040009) (lf 2040009)) (node (lf 3309875) (lf 990910671452045348) (lf 3309875) (lf 3309875))) (node (node (lf 33538124898317) (lf 963849490866208784) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062962225558880396) (lf 1135006070466052148) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528306044981) (lf 1099008066416705644) (lf 66528306044981) (lf 66528306044981)) (node (lf 3441009) (lf 1062947375842525234) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 1062952873400696888) (lf 77978150488493595035746308)) (node (lf 16040452239) (lf 7379508356586416799760) (lf 16040452239) (lf 16040452239)) (node (lf 7583948873) (lf 900819986669961270) (lf 7583948873) (lf 7583948873)) (node (lf 1117027414004498612) (lf 103358119854088) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 86321394720901) (lf 1135014318951071772) (lf 8707836089169320017990) (lf 86321394720901)) (node (lf 94905178124558541550665754) (lf 864776894657429532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865737) (lf 927853680941187148) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304224719085) (lf 882782497342275596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 100066497560630) (lf 14429905047) (lf 14429905047)) (node (lf 96718788228421268288241696) (lf 810743593928343596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 1004423672578670604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260681) (lf 891806189405683748) (lf 3260681) (lf 3260681))) (node (node (lf 4362346513) (lf 117660831105108) (lf 4362346513) (lf 4362346513)) (node (lf 129206509478091) (lf 810743597954924590) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930605) (lf 122610042732600) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522881) (lf 990895278289027110) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 89619861700624) (lf 972892974139195448) (lf 872488965)) (node (lf 133603213615283) (lf 9297978747454954586128) (lf 133603213615283) (lf 133603213615283)) (node (lf 47834460741651) (lf 900822187572265018) (lf 47834460741651) (lf 47834460741651)) (node (lf 9150697582724241866934) (lf 111055640920072) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956875) (lf 117658683621420) (lf 9003002018643323879512) (lf 9731956875)) (node (lf 35738222026805) (lf 9150395794262824747036) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003542139083) (lf 9150548944137946316878) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 8707664920497642422284) (lf 1056891) (lf 1056891))) (node (node (lf 14698111115) (lf 102265520816186) (lf 14698111115) (lf 14698111115)) (node (lf 46734412161093) (lf 900819985864507436) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 111063492804644) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 103358120001572) (lf 3408159) (lf 3408159))) (node (node (lf 10773132750418740527108) (lf 1135026963804553306) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 51132458688581) (lf 837768492375031860) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 1004418178778546244) (lf 7584210991) (lf 7584210991)) (node (lf 3227987) (lf 882798990016839722) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1188959098322862084) (lf 107212048072720) (lf 8707809062073997606972) (lf 1188959098322862084)) (node (lf 64325524332597) (lf 9298023783451228373008) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045637) (lf 927847083871420480) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114393) (lf 972885277557686280) (lf 16712114393) (lf 16712114393))) (node (node (lf 1204243) (lf 927837191689322542) (lf 1204243) (lf 1204243)) (node (lf 33538661785629) (lf 7379562406379015110684) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718605901) (lf 1135043453861691504) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023647) (lf 7453367388276404027404) (lf 2023647) (lf 2023647))) (node (node (lf 14832378013) (lf 963875884313002048) (lf 14832378013) (lf 14832378013)) (node (lf 118211393167559) (lf 105558753935404) (lf 118211393167559) (lf 118211393167559)) (node (lf 6912794663) (lf 107764957872166) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 945863679390810148) (lf 3309867) (lf 3309867))) (node (node (lf 90068884532267569981440010) (lf 7895909104260166680592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849541) (lf 918833287546896436) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443662547) (lf 1004423676739420234) (lf 16443662547) (lf 16443662547)) (node (lf 3514795) (lf 8117513241818613563434) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624369291) (lf 837759151358033948) (lf 7969939303522319876164) (lf 13624369291)) (node (lf 104465887019158) (lf 963849490866536464) (lf 104465887019158) (lf 104465887019158)) (node (lf 119311441649815) (lf 8043708267617806041160) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 1098999263142838280) (lf 2072701) (lf 2072701))) (node (node (lf 1482909) (lf 918833290969448500) (lf 1482909) (lf 1482909)) (node (lf 1135012671898730652) (lf 9150503880653881835548) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138553297944780) (lf 122609640030216) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249050873) (lf 8707854071681992327180) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319055) (lf 927853686511222860) (lf 1319055) (lf 1319055)) (node (lf 5973286983) (lf 113255335444524) (lf 5973286983) (lf 5973286983)) (node (lf 7315742795) (lf 1099000916034355242) (lf 7315742795) (lf 7315742795)) (node (lf 3522871) (lf 1098999263142838308) (lf 3522871) (lf 3522871))) (node (node (lf 59927477723173) (lf 1134986279256424464) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 981883682330198068) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389332) (lf 846753699786227720) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3178869) (lf 8707709977384637136946) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 945863679390810168) (lf 1335429)) (node (lf 1433745) (lf 7896017190651223769104) (lf 1433745) (lf 1433745)) (node (lf 630857) (lf 100063075008566) (lf 630857) (lf 630857)) (node (lf 8121147479) (lf 882798990016725000) (lf 8121147479) (lf 8121147479))) (node (node (lf 702640716170477700) (lf 100066497314860) (lf 8117513259410799607882) (lf 702640716170477700)) (node (lf 138001394393267) (lf 85769423519772) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885015) (lf 112157702914124) (lf 16711885015) (lf 16711885015)) (node (lf 141304224653501) (lf 765688906225369100) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269787) (lf 100066497790006) (lf 1269787) (lf 1269787)) (node (lf 17248559293) (lf 95665028186156) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 14965588004) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 990885382684229668) (lf 3244301) (lf 3244301))) (node (node (lf 10805813393) (lf 13087146068) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 900815590502498350) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016382146554406048989228) (lf 134155384815672) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3227973) (lf 1062957271447273510) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 819744752043212816) (lf 1098997064119550008) (lf 4630618117)) (node (lf 8929061901273753084066) (lf 7600896307069098344464) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089988771729391762) (lf 1135009369000935482) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 129749620293640) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11745222795) (lf 10939662380) (lf 11745222795) (lf 11745222795)) (node (lf 33539064504365) (lf 7527091322972686172188) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675210) (lf 1135020364117442638) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 909804095509299212) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569869) (lf 981886984287633466) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926090784102505085681668) (lf 100063074762796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 118760074313764) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 120952453529636) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414894044026257412) (lf 138549404860528) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 51132458688525) (lf 7896071253637961613364) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 1062957277017636932) (lf 16040911055) (lf 16040911055)) (node (lf 3408215) (lf 1098971775351849002) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188989885118226436) (lf 89619862257680) (lf 9002983988851651575868) (lf 1188989885118226436)) (node (lf 134702859460787) (lf 8043681215233716191248) (lf 134702859460787) (lf 134702859460787)) (node (lf 12544308438262509879364) (lf 1135012667535818816) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389615707) (lf 945864778902454280) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269907) (lf 963877534318641198) (lf 1269907) (lf 1269907)) (node (lf 106115557187765) (lf 7896071240443822080028) (lf 106115557187765) (lf 106115557187765)) (node (lf 6241820701) (lf 12818104328) (lf 6241820701) (lf 6241820701)) (node (lf 9445859000902036996286) (lf 8707745985290935238668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730829) (lf 1116998271643877440) (lf 121508719730829) (lf 121508719730829)) (node (lf 118210990497927) (lf 1135012667535654956) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 122609640030246) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 1098986069003108388) (lf 3359023) (lf 3359023))) (node (node (lf 837765199679471754) (lf 783705503087034384) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793849485) (lf 7896134304032744914996) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315731) (lf 1004423677276291154) (lf 16846315731) (lf 16846315731)) (node (lf 3309923) (lf 8707854088174666743850) (lf 3309923) (lf 3309923)))) (node (node (node (lf 15944059559947) (lf 918823944650850332) (lf 8117540277710028996676) (lf 15944059559947)) (node (lf 35737953558581) (lf 1134986279256752144) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571270) (lf 981894675970031688) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68726792364093) (lf 801717702841630732) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237015) (lf 981883685752750132) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 927827292662120476) (lf 532543) (lf 532543)) (node (lf 138553297830044) (lf 134153237331976) (lf 138553297830044) (lf 138553297830044)) (node (lf 3162371) (lf 97859890626596) (lf 3162371) (lf 3162371))) (node (node (lf 1269903) (lf 112161125695564) (lf 1269903) (lf 1269903)) (node (lf 4899512329) (lf 117653516222508) (lf 4899512329) (lf 4899512329)) (node (lf 16846266603) (lf 882810542271004722) (lf 16846266603) (lf 16846266603)) (node (lf 3326265) (lf 846770192460890150) (lf 3326265) (lf 3326265))) (node (node (lf 11068532865973856059428) (lf 7379481334988652527632) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 113813078204559) (lf 9298276004821570879540) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676543674628493180980) (lf 1098955282677071880) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3342709) (lf 8707755013380910923826) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1098986069003108408) (lf 1335431)) (node (lf 32439284441139) (lf 9297969740255699828752) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583932433) (lf 1135007169977909302) (lf 7583932433) (lf 7583932433)) (node (lf 16712130791) (lf 97860293378056) (lf 16712130791) (lf 16712130791))) (node (node (lf 918820095354028164) (lf 107214866432044) (lf 9003002010946742485066) (lf 918820095354028164)) (node (lf 102816351084699) (lf 7084333436405832597532) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398278219) (lf 9298140910026889052236) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664395965) (lf 7748398199865981878284) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3959644171) (lf 1135014320695902262) (lf 3959644171) (lf 3959644171)) (node (lf 581699) (lf 900818886352863276) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 122607492284452) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 846774590507466788) (lf 3457297) (lf 3457297))) (node (node (lf 12953329809) (lf 981902379597906006) (lf 12953329809) (lf 12953329809)) (node (lf 8634004080183119200394) (lf 1135002771931398190) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135037413930598604) (lf 990896933999181884) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3162439) (lf 1062970465587003430) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1613957) (lf 864780748316999696) (lf 7453367414664683094076) (lf 1613957)) (node (lf 1482805) (lf 9297996761853464100880) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 7600959383852160712768) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543863466033208) (lf 909830483788398600) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 13892968591) (lf 138549404860460) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860077) (lf 9150404801462079504412) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956382669815962) (lf 1135026961187029076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 1098955282677432332) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 1116994973108994106) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907840344261) (lf 918836583665713196) (lf 125907840344261) (lf 125907840344261)) (node (lf 2007269) (lf 129755190755364) (lf 2007269) (lf 2007269)) (node (lf 3326245) (lf 891816085010481188) (lf 3326245) (lf 3326245))) (node (node (lf 10846928735012479320070) (lf 6420169578360718196752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167947789) (lf 7527172400960118521908) (lf 5167947789) (lf 5167947789)) (node (lf 1657395039200723052) (lf 1004413780866187334) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3359067) (lf 7969840210036866383914) (lf 3359067) (lf 3359067)))) (node (node (node (lf 5033517067) (lf 1134996725959720976) (lf 7969885260326791331908) (lf 5033517067)) (node (lf 1499191) (lf 7600977371862391160848) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788998) (lf 1116998268758130752) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980599019) (lf 972888576092618760) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 107214061568046) (lf 14161207443) (lf 14161207443)) (node (lf 139100906021021) (lf 7600959364060951412764) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718556749) (lf 122608163454984) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056893) (lf 8707773006888699510796) (lf 1056893) (lf 1056893))) (node (node (lf 270351) (lf 109964249694280) (lf 270351) (lf 270351)) (node (lf 7896134315035445444742) (lf 1117002666804314156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892553) (lf 129755190755366) (lf 1892553) (lf 1892553)) (node (lf 3522863) (lf 972892974139195428) (lf 3522863) (lf 3522863))) (node (node (lf 8633913991695749628042) (lf 900799095143497744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886822541) (lf 963869282075836468) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 1062972122102333528) (lf 2007157) (lf 2007157)) (node (lf 3309933) (lf 882803388063350834) (lf 3309933) (lf 3309933)))) (node (node (node (lf 42334217707533) (lf 107212853379100) (lf 9003002007648207601732) (lf 42334217707533)) (node (lf 1405158271937331252) (lf 981863891120898064) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9076798001593970114710) (lf 963880278936961096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 891789696731217932) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237139) (lf 1116999922052169780) (lf 1237139) (lf 1237139)) (node (lf 1581247) (lf 1116978477548601372) (lf 1581247) (lf 1581247)) (node (lf 761945) (lf 105012756004876) (lf 761945) (lf 761945)) (node (lf 3227907) (lf 108856349081636) (lf 3227907) (lf 3227907))) (node (node (lf 1564823) (lf 113262784577614) (lf 1564823) (lf 1564823)) (node (lf 13490512069) (lf 138546787287084) (lf 13490512069) (lf 13490512069)) (node (lf 16040943787) (lf 122608163455032) (lf 16040943787) (lf 16040943787)) (node (lf 3506491) (lf 1098976173398310950) (lf 3506491) (lf 3506491))) (node (node (lf 25841409253391) (lf 7895990169053459496976) (lf 25841409253391) (lf 25841409253391)) (node (lf 999912930287337614) (lf 8043618185729653817398) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104664576181) (lf 103358119837704) (lf 139104664576181) (lf 139104664576181)) (node (lf 3424633) (lf 8707836078174203740210) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 945859281344233528) (lf 90119)) (node (lf 11142328850567594819598) (lf 6715425569931664982032) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583948877) (lf 864791191529979958) (lf 7583948877) (lf 7583948877)) (node (lf 1135043461982863588) (lf 129749620129800) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321394720907) (lf 89620667564060) (lf 8707809067571555745862) (lf 86321394720907)) (node (lf 32439015923739) (lf 810733698323677212) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901719) (lf 9298276015816687157320) (lf 8120901719) (lf 8120901719)) (node (lf 139105067180253) (lf 1098955282677268492) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642899) (lf 918834390481076278) (lf 14429642899) (lf 14429642899)) (node (lf 70922862534689) (lf 9298140883638609985564) (lf 70922862534689) (lf 70922862534689)) (node (lf 942181) (lf 1004413776973873164) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 93462246801444) (lf 3178761) (lf 3178761))) (node (node (lf 2214830097) (lf 1117005970372755534) (lf 2214830097) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 138546787516460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 115461539381304) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 134148203675686) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 138549404860483) (lf 990902974870536248) (lf 1597587)) (node (lf 102816619602099) (lf 7896026197850478526480) (lf 102816619602099) (lf 102816619602099)) (node (lf 12396716463577138528272) (lf 864793390553235514) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16577781975) (lf 103358120001544) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239499) (lf 112163272884268) (lf 9003002015344788996178) (lf 3154239499)) (node (lf 9224227824150619963546) (lf 7379508363183486566428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439179) (lf 113257214541902) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513899808129212) (lf 801717703244398604) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698127515) (lf 918841538850160698) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 1135006070465789996) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 107764957872164) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 990889780730806308) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 119857707090010) (lf 417827) (lf 417827)) (node (lf 6241755211) (lf 819754095744565300) (lf 6241755211) (lf 6241755211)) (node (lf 138554371768524) (lf 909834889686761540) (lf 138554371768524) (lf 138554371768524)) (node (lf 3244363) (lf 8707664936990316838954) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355835527) (lf 918841536031588368) (lf 9002893916859104002108) (lf 13355835527)) (node (lf 64325524299827) (lf 8043645186436697161744) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133264076869) (lf 7896125303430559924288) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130777) (lf 1098981670956531720) (lf 16712130777) (lf 16712130777))) (node (node (lf 9731956877) (lf 864786796906020910) (lf 9731956877) (lf 9731956877)) (node (lf 35738221912093) (lf 837755300114546716) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241869853) (lf 1135024762163953750) (lf 6241869853) (lf 6241869853)) (node (lf 2056415) (lf 8707709956493916209164) (lf 2056415) (lf 2056415))) (node (node (lf 14832345243) (lf 927847087293972544) (lf 14832345243) (lf 14832345243)) (node (lf 1026932878448541828) (lf 1135009369000722476) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 105015306240038) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 1098981670956531748) (lf 3162411) (lf 3162411))) (node (node (lf 58827831894059) (lf 7526974222785304559632) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132458639373) (lf 9298059832039456702516) (lf 51132458639373) (lf 51132458639373)) (node (lf 7718199347) (lf 1099000917913403462) (lf 7718199347) (lf 7718199347)) (node (lf 3408225) (lf 8707746001783609655338) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11476787339) (lf 810737553593761820) (lf 8117477227315245695044) (lf 11476787339)) (node (lf 30239992635415) (lf 927820695592353808) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415315) (lf 918844282663174216) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 1098993765584617480) (lf 16846250203) (lf 16846250203))) (node (node (lf 1482899) (lf 837768497676632116) (lf 1482899) (lf 1482899)) (node (lf 864795044787683484) (lf 918820091528314908) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 121510733389981) (lf 111063492804616) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056881) (lf 8117540246923703418892) (lf 1056881) (lf 1056881))) (node (node (lf 10551816850932691550222) (lf 1135017068199903304) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 4899528773) (lf 981896874993221676) (lf 4899528773) (lf 4899528773)) (node (lf 136354878750920) (lf 882810541734133802) (lf 136354878750920) (lf 136354878750920)) (node (lf 3359031) (lf 1062968266563715108) (lf 3359031) (lf 3359031))) (node (node (lf 59927477723179) (lf 981863889644126224) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970472097464460) (lf 8043744285419708792884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 66528305913909) (lf 76968229961736) (lf 66528305913909) (lf 66528305913909)) (node (lf 3482023) (lf 1098976173398360114) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1098981670956531768) (lf 1106053)) (node (lf 131403384971407) (lf 7527082309176361648144) (lf 131403384971407) (lf 131403384971407)) (node (lf 925775) (lf 900819988549009462) (lf 925775) (lf 925775)) (node (lf 1135041812513980596) (lf 107756703236104) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 112709673787525) (lf 95668450738220) (lf 8707854103567829532742) (lf 112709673787525)) (node (lf 94905178124558541550600218) (lf 900805692213264412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901705) (lf 9150512914241415659596) (lf 8120901705) (lf 8120901705)) (node (lf 141304224719069) (lf 972854491231862796) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1777815) (lf 107214598209590) (lf 1777815) (lf 1777815)) (node (lf 11806492703664705601568) (lf 819750793317302316) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892581) (lf 1062972117002059788) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 909820588183601188) (lf 3293449) (lf 3293449))) (node (node (lf 270353) (lf 119857706909780) (lf 270353) (lf 270353)) (node (lf 113813212455051) (lf 6863008546213539004462) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722466349) (lf 122610311200824) (lf 62129722466349) (lf 62129722466349)) (node (lf 3547567) (lf 1062952873400696870) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 107212047745040) (lf 990907372917112888) (lf 2483101701)) (node (lf 133602810945683) (lf 7084387473004291375120) (lf 133602810945683) (lf 133602810945683)) (node (lf 102158438020455122562727954) (lf 9298059835337991585850) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 115454224302088) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 117660831105068) (lf 9003074076237361938520) (lf 9731956871)) (node (lf 35738222026797) (lf 9297969746852769595420) (lf 35738222026797) (lf 35738222026797)) (node (lf 121510733373595) (lf 981897975981359182) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 9002812825677532119052) (lf 1056887) (lf 1056887))) (node (node (lf 14698373275) (lf 107214866645050) (lf 14698373275) (lf 14698373275)) (node (lf 55531042086981) (lf 918834384642424876) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 122609103093796) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 107756703383588) (lf 3490079) (lf 3490079))) (node (node (lf 10773348927599370608674) (lf 1135026965952036954) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 59928551710789) (lf 837768494254080052) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 1004421477313478724) (lf 7449731119) (lf 7449731119)) (node (lf 3293523) (lf 972870983906426922) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9740205138888510980100) (lf 963877532305375248) (lf 9002956967253887303740) (lf 9740205138888510980100)) (node (lf 64325255864357) (lf 7527172381168909221904) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 9150512907644345892928) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249018073) (lf 990899676335603720) (lf 17249018073) (lf 17249018073))) (node (node (lf 3422740499) (lf 927848737299611694) (lf 3422740499) (lf 3422740499)) (node (lf 68723570810925) (lf 7527136358968959959068) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605853) (lf 122604941836296) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 7748515293456293724172) (lf 2023615) (lf 2023615))) (node (node (lf 12684861581) (lf 981890282822516800) (lf 12684861581) (lf 12684861581)) (node (lf 127007486189767) (lf 963875879145439276) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958119) (lf 108864469516326) (lf 1958119) (lf 1958119)) (node (lf 3375405) (lf 972885277557686308) (lf 3375405) (lf 3375405))) (node (node (lf 102816082649227) (lf 702640714223419408) (lf 102816082649227) (lf 102816082649227)) (node (lf 130305886871749) (lf 9150503893848021368884) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662515) (lf 1062972121162809418) (lf 16443662515) (lf 16443662515)) (node (lf 3539297) (lf 8707809052178392956970) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13624500363) (lf 878304192388087836) (lf 8117513256112264724548) (lf 13624500363)) (node (lf 135252682399922) (lf 981863889644453904) (lf 135252682399922) (lf 135252682399922)) (node (lf 135804116164807) (lf 927851481917931592) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 1099008059235991560) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1482885) (lf 918841538447507508) (lf 1482885) (lf 1482885)) (node (lf 1135011022429913244) (lf 9298077833243826683932) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 121510666272924) (lf 122610042732552) (lf 121510666272924) (lf 121510666272924)) (node (lf 17249050817) (lf 9003001976861882023948) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 112163272949836) (lf 1564833) (lf 1564833)) (node (lf 4899528713) (lf 963883575726948396) (lf 4899528713) (lf 4899528713)) (node (lf 7315742763) (lf 105015306289202) (lf 7315742763) (lf 7315742763)) (node (lf 3178809) (lf 1099008059235991588) (lf 3178809) (lf 3178809))) (node (node (lf 59926403915789) (lf 6641611572038928285712) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214727) (lf 9150566944242804670516) (lf 5302214727) (lf 5302214727)) (node (lf 112434676557187077582389300) (lf 882782497342062600) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3228021) (lf 9002857882564526833714) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 972885277557686328) (lf 1597573)) (node (lf 1581201) (lf 8043591143241168617488) (lf 1581201) (lf 1581201)) (node (lf 7583932489) (lf 1116992771199762486) (lf 7583932489) (lf 7583932489)) (node (lf 8121147447) (lf 972870983906312200) (lf 8121147447) (lf 8121147447))) (node (node (lf 7526974222789667537028) (lf 100060054863916) (lf 9002956974950468698186) (lf 7526974222789667537028)) (node (lf 103916399583387) (lf 1116978477548273692) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885001) (lf 1117004865827668044) (lf 16711885001) (lf 16711885001)) (node (lf 141304224522429) (lf 6936741460621285212172) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3959660571) (lf 107214598438966) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151776) (lf 819754091852234796) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876131) (lf 105014769303588) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 1062942977795899428) (lf 3293453) (lf 3293453))) (node (node (lf 12953329821) (lf 136350381572180) (lf 12953329821) (lf 12953329821)) (node (lf 129206509461643) (lf 95665028497454) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016824868412175078228012) (lf 882810542942093372) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3260741) (lf 1062958370958917670) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 878301992559493136) (lf 1098999263142838328) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 837748701165731856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970752647314) (lf 1116994970223247418) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515480) (lf 134148203675656) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 13892706443) (lf 13087146028) (lf 13892706443) (lf 13892706443)) (node (lf 33539064504349) (lf 819740899725983772) (lf 33539064504349) (lf 33539064504349)) (node (lf 8191345281055680184474) (lf 117655261069396) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889000144529899582) (lf 972854491232010252) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10478020867438799962124) (lf 981891933633462330) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 97926681079912863791333380) (lf 1116992771199516716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 122610042732580) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 129749620293668) (lf 3227941) (lf 3227941))) (node (node (lf 30239724199943) (lf 138551552344176) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551710733) (lf 8043645206227906461748) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 1062972120760156228) (lf 16040911023) (lf 16040911023)) (node (lf 3424599) (lf 7231970447087142141994) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138699) (lf 107212048302096) (lf 8707854098070271393852) (lf 1138699)) (node (lf 16443154611) (lf 900799097828081680) (lf 16443154611) (lf 16443154611)) (node (lf 12544308438262711230532) (lf 963875880890449984) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 8389615675) (lf 972886377069330440) (lf 8389615675) (lf 8389615675))) (node (node (lf 1466515) (lf 981880387217866798) (lf 1466515) (lf 1466515)) (node (lf 106115557187741) (lf 864776897878818844) (lf 106115557187741) (lf 106115557187741)) (node (lf 8389369933) (lf 105014769303560) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 9002893890470824935436) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939724) (lf 1135012670153392192) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023109831) (lf 918844280247222316) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 118760074313766) (lf 16577781959) (lf 16577781959)) (node (lf 3408175) (lf 1062958370958917668) (lf 3408175) (lf 3408175))) (node (node (lf 1053944579064422562) (lf 810727101253910544) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 130305886871693) (lf 8043708256622689763380) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315699) (lf 1062972121699680338) (lf 16846315699) (lf 16846315699)) (node (lf 3342691) (lf 9003001993354556440618) (lf 3342691) (lf 3342691)))) (node (node (node (lf 15944059559941) (lf 918841536836894748) (lf 8707836088069808390212) (lf 15944059559941)) (node (lf 66524279136309) (lf 963849492611383312) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191327264458147414166) (lf 109958679658568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419804) (lf 76969572335628) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838659603) (lf 981891933230809140) (lf 5838659603) (lf 5838659603)) (node (lf 516155) (lf 963856087936303132) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 134155384815624) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 3758407716) (lf 3187075) (lf 3187075))) (node (node (lf 1564827) (lf 112163273179212) (lf 1564827) (lf 1564827)) (node (lf 48933166948361) (lf 119852807913516) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 1004410480989077554) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 882798990016725030) (lf 3359035) (lf 3359035))) (node (node (lf 11068532865973856059404) (lf 7527055287578597376016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 131405532717199) (lf 7084387493895012302902) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434676557187076642734132) (lf 93461307228168) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3252619) (lf 9002902918560800620594) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 972886377069330488) (lf 1204363)) (node (lf 32439284424723) (lf 7084369458605781860368) (lf 32439284424723) (lf 32439284424723)) (node (lf 925769) (lf 7527136375461634375738) (lf 925769) (lf 925769)) (node (lf 16712130775) (lf 846774590507466760) (lf 16712130775) (lf 16712130775))) (node (node (lf 918820095555379332) (lf 105564055535660) (lf 9003074068540780544074) (lf 918820095555379332)) (node (lf 138001260109979) (lf 783712104586002460) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626072694859) (lf 1117004865827897420) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104127525053) (lf 7969759128750899150860) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107389979) (lf 864793393975787578) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 918833285130780716) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 12818251812) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 882803388063301668) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 117660831318102) (lf 1335331) (lf 1335331)) (node (lf 8634058123378647646346) (lf 6863008549512073887796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 138554371817700) (lf 1004423675799896124) (lf 138554371817700) (lf 138554371817700)) (node (lf 3211591) (lf 1098999263142838310) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 878307490117713936) (lf 7748515319844572790844) (lf 1105927)) (node (lf 33538930286643) (lf 7379562399781945344016) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327403610195) (lf 900825484228100160) (lf 64327403610195) (lf 64327403610195)) (node (lf 13872528070710259286072) (lf 945859281344233480) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 7600842263877932630150) (lf 810743601377476654) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860061) (lf 7084387479601361141788) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 136347495825492) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 7231970430594467725324) (lf 2105567) (lf 2105567))) (node (node (lf 10478164998020038606860) (lf 1135009371618508858) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 112713432342661) (lf 102260219002924) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876165) (lf 129757338239012) (lf 1876165) (lf 1876165)) (node (lf 3162407) (lf 909830483788398628) (lf 3162407) (lf 3162407))) (node (node (lf 10847144907794593103878) (lf 6641530507245635469328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7315628109) (lf 7600959377255090946100) (lf 7315628109) (lf 7315628109)) (node (lf 1990771) (lf 1004418178912763974) (lf 1990771) (lf 1990771)) (node (lf 3391835) (lf 8117414162626811232298) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597722763) (lf 89620667007004) (lf 8117459212916736180292) (lf 9597722763)) (node (lf 31339772796967) (lf 918813494458548240) (lf 31339772796967) (lf 31339772796967)) (node (lf 12617969311018801217558) (lf 1135012667536048192) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16980599003) (lf 1062960569982205960) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 1116988376039227438) (lf 12013756563) (lf 12013756563)) (node (lf 106115557138589) (lf 900805693018800156) (lf 106115557138589) (lf 106115557138589)) (node (lf 51132995575837) (lf 107764957872136) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067521) (lf 9002920912068589207564) (lf 8658067521) (lf 8658067521))) (node (node (lf 221207) (lf 963880284506996808) (lf 221207) (lf 221207)) (node (lf 8486430125394151096454) (lf 1135017065582231596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711983305) (lf 129757338239014) (lf 16711983305) (lf 16711983305)) (node (lf 3162419) (lf 990907372917112868) (lf 3162419) (lf 3162419))) (node (node (lf 33538124898341) (lf 918813493921415184) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306960629901) (lf 981883680853753908) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727329415221) (lf 1099000919121363032) (lf 68727329415221) (lf 68727329415221)) (node (lf 3285391) (lf 891810587452309554) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42334217805837) (lf 963859940924637212) (lf 9003074065242245660740) (lf 42334217805837)) (node (lf 1405189058262908980) (lf 9298140877041540218896) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1777753) (lf 9150548940839411433544) (lf 1777753) (lf 1777753)) (node (lf 114852675792886373586534460) (lf 945832893064970252) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237127) (lf 1135006073083625524) (lf 1237127) (lf 1237127)) (node (lf 1564859) (lf 1134992876326518812) (lf 1564859) (lf 1564859)) (node (lf 761889) (lf 122604942049292) (lf 761889) (lf 761889)) (node (lf 3285391) (lf 118753161691172) (lf 3285391) (lf 3285391))) (node (node (lf 1826967) (lf 963883583041880142) (lf 1826967) (lf 1826967)) (node (lf 14564270279) (lf 117655261069356) (lf 14564270279) (lf 14564270279)) (node (lf 16846250187) (lf 107764957872184) (lf 16846250187) (lf 16846250187)) (node (lf 3522875) (lf 103358120001574) (lf 3522875) (lf 3522875))) (node (node (lf 61026049810471) (lf 8043564121643404345360) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998050958) (lf 9150422830154240180278) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028069) (lf 107756703219720) (lf 139104933028069) (lf 139104933028069)) (node (lf 3449251) (lf 9002983983354093436978) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p30479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9c1cf4437865210da23ac4f908e911de27c8476862f0bf418b44bd89ee12f225cc4f7097112de27b84b6897713dc25d51b1892646c28c5c329231545de0d49176a23706ac88d50f7860243da86bc03d21ad471629e86088e5b1cb40b347b98f9a1ee23b4c7ff0ed1470e2f991c186721fce3cc87f2a37f082403381d88ec7150c3b151bd817202d4014433986360ce28ddc3010c42040413851b98dd6140289fc419227d46de15891b2886b0ca421a51b5858e46ce26a9196a363040c8cc51af83120ac48d6c117027546ae37191a508561ef43df8817101a1f143da916102b611828d4c6e30916135456491a783161f3c09d87298f1e1ca28cbc191232d469608f8659234710ac25151a18cc20a8a8cfc4f909314676180810104d9466e0c584d518531b8c8b086370f921ff63ff87fc9593062c26a8500886b176421a4a9798522b6456482af152d466627c862706a611ea21ac0e30869465e3758501224e0c3a8cac119085612828c9c3270b0614aa614cc2916a60ac45a2519180724392877c03b21dd0a9617f82a4868f0f341a3518f81b210da8c6d18d088210ec7a7518d9eba111c7a64d379a7634cc21d8d36a31713dc27c84308447069c1114c2985760b1c61451898652036421a51878cc20a928c2c6ef062d460e19484348e1f1f0c38751818332044a8bfc32506fe154c1af5063a0c60fbc835517d85fa066c17083168b8b028c103454b8a961714134850d03821c143eb42a785fe0a9a8bdc2ff0cc20a9a8bcc12502ad45de2c1806f03b545d62db85b30a550cd618d83348e8f069402c81ca876707a43a343ada2ea0eb476983af1dd90eb68ba83b3075a3b521d9c3b322eb3b7476d83c51d9945ce1e083bd0756419a8b8c6db0cf545b608184788e930c7c2b8874922d90ed61da83b120f545be17f85cb0b9e0a8a8b6c1a500ba072a8b5c53106751d1e1e485310ade0c6c0d28059006a072c3a3833a8f331f0c3cc516982d205cc08951678a821a6c30451658d3a182a727ce631cda111472751638d8a1b1c1a683faa2c3122c280515f8dde1a9a8aec5ad05f6028c102515b901620343f1515986360eec2988336a2af016488951558a5e19c42cb5153a26a1bb436a5151864a13ec27c83628ebf20143af514f8332453605980caa297452c29b853320fd452e7a9852f1ea94526071843884d70be4135514780620cdc8a2c04f0f271c243c9512585ea44928a1c031066d2b460c5819115a14506032839aa27f10942078a5c8eab205c3aa513d82de0604065513b8f8e1c864068720a273066c89bc103022544d632e865b0a55027e2bd85ba8137026c008809ea26701941ce51318cbe13a4353512f823212921ffc4fb017a0ffa896c065073d44ae29d91298aee1682893c78b0f971f343e5512583220c42891c03901a600a2890c101223f066c089511d8cb2047c146511b8bb2038c11b510b8a1a442c2cb50f3836243c602888078e6a1c2640387088a5b14b4878470384a207b40da452d8a7e405c29d903307761cec38187990a7e405c18d8f33006e14b4879511981ae43f601c814f01e543c629f90171e6600dc0d0853d206a14ec819852d0a2e14440d881b303c643c487e51178086014a88ac7db0e6d444e01683c32223030c041510f8dee1e42886c69f05d9442e3ec88050fa144260d0803303de06d2883c56f03d21652882c0950286052c0c25103852e0612880c7950fb71fdc3ed50fd83da092487e8faea1eb094433885f48e8f43d43a350ff8326066c17350fd83b640241488fe0a1e743cc19b50fb8f321c0c87cc73b036143de315810d04e11e8e3d190f5900a1e42879c3751c6143c60f181ef1f5e018c75b50ef87b60d1a876c5d70cd608e2875c18b02ce140439588170f8943a632186490da9439e32f84b8a1cb018c04a50e38c8e193c36a4345864e0d1286fc56d0766165a1a2c58300de0e7206ac32307020d12002c0050006437a069c0d501a606121ffc5b907fd438627d85b908051aae0f38f148d531aa435c86aaa19706ac12b90caa1bf170c11150dd89f60ffa3a2d0d303091c163828744a1b720143d1479d86460d1a37bc6f70f39435e19190d69e1f15bc2b68f0e8f5b20143a347a5803e03ca37dc6fb0f491e7e08181848eeb1c143ba476387b20d1a37fc6ff0ec51bee37d879e8f4f1e9c3fb87ac8e9b0c8c1a24749870e1d243a650d98f4620143ec50d78a8a0d1a3d4c0d701e51d2638187a88e831d0440387488e7f201439f50d58e7e20143b7474b8ec21fdc3a5471d81b203ca2d3c7e70e39041e083810b0051168e2d385110b45041608481050051434e07f80fd0051434632f81270971433e27b838b07fd05960b281610cae0a3c33e86118eee205c404430f85ea0c3a305c6110a26182a866c2b5184129b6539848714d9432e06b85cf046d43260b5817302ad431e0c981010225431635f86bd064a0c9c20150c3879240f285fc16d02ea055a85ed03704a23cd27f7c44d088240c20d8c1a10361091e12390bd217e3d1c1208fee848f091c126823f04963caa860c42b12e142fe121824f1e3942f685e8247a17e091c1288f1aa17f3ce41228fe6a17b3cb47ed8249201d42ee2128a4ea173106c52b4cc38916120466150b3807642ca85bc03901e542d685a8ee9078e42aa85ac3c9078a3b9a859c3d1068d) (ReplayFast.packedGroup 6 0x1d1655692091776062450d881f0596136c6ce8d9f0dd6481c47e88fb24a201cc06480c7011e022491e81150e8949469288bdb081e2fc2919d14d17b5207e40f8bf0a20b0b1c91e481fa20a48245dd86e9103e12fc556818909ca2fbc207811917b649440399233247949468a79206903f207c5f8524f8b064372926c55706c1207e40f910588322f3a40fcaad24122eec0c48bf523e21e2c3c082cb097e481c8cb8bf1097e107c2078bc517b602cc40f910507f947be32f91eea4970d441fe521d91fa23ec263921d17de0f5c09483fd06a200a2924c21503b1491e28885210c1947f60ec81d50b0647f2922c7b70f91490e29e860ca48305a418b523f8f7e1f1a91ec30f027a48ee393878aa473483419c5237820611f291ac5d30c59486608b9218824304840918028a4330afc90c5233858e2c92918c5cd231148be092917aa45b1aec36186a6a457188c36a52298cca0a94913c5d30da948962d78204a447065c8bc52218cd20a9a8f8c2cb23e1469e15f91a6a43f1b2c108521d943612fc26386a70cbe2fba90dc1172433195c14752178af2075a3cfc4f90f3d485636f9213861e19f43f88784a3eb03ac8fa5211838a0a3a50dca1b17e1482e32f8be3824e47ba50dcbe3084a10642078a1b179e2f6c8ffc195012245325d8c119022e2fbc5d8865f23fd2f8e5f8920b084a106450d8bcf042e2f8a907c1b3241b1cf43cd520b85e2482610b9207943610945f852058cd612f28d3c11709b6469a901c039012d48063de871ea3ff0e2c8fec12f097547ee3948812a3f3047c32c828ea3ef3a7c0f78fd2a3bb1d543bb91dd040947d60728028a20b0d34882481f870a0e2c40f8beea3e70404139476b8e4e1daa8f8c6df061d474e09384ba97d705d406544a58caa12925f1c2ab155a2eec8f0878b0e4e10942078a1b17b62f8c8e98aad17760624173866117d6045408c8bef23df0e2c25d4beb855604f4039914e97c7109450d841f178a0aac25f84e517de2f8c0cc811917d547b60f79109222a165a8f5c38b07fd47363f087550eee473410241658cae19f40b288090eaa08128f4c38b23cf04bc33584baa3cb0d3420091e38d9611ea8f0c18923bf1ba418751dd8d6a0a3a8edc5a904094766375830ea3af44ec09e4beb83161b9c2078bdb0166453403983d5027a0ff4390834d0f8e2fac2408500a3ab045c09e51d389aa2f8a8e8c0650139473e32f84ba8fd71e343f551cd82c20a3a8e5c1190caa468a8e1c7cb0fd146ae08a8184a3371954251516b8f6e11828b0c17b0225455e280867d228f1fc43e3514387d60f941c584f0a20b44145f5512f8fa61f12397c00d0e5d44162408be2a1eb059c3eb50f38a6a470a614c34d08f5207e32a912e903b1b7426d85009037038c2ec823883eb1d440fa4819801e006c079481780724412406c6152355202e2458c288a97068c2a548058636451a3ffc02f21e51fde245919a8fcf1b8c8b047cd8a6e43d21dac3b707691d2602e8748868f0c9c1a345c585f617123e1c31b22d51f0618d91428f1f07a48ab41ad834206b2188c2f50621081617d8204839706940e541cd834a07320e4c1a5039107060d181c0837f068c0df41bd834606f2103c2fb040d080617d8200870f0c7c1c3420385f6080a0d9c1a1036506be0d081ae836b06840da4225834e0892110c1a704410c3617a830c86170bd4185430985ea0c2219bc31b066d0cce18d833286770c6c19d434b863a0d2a395c78f0e551e363c7878c8eff1e3c3bf476d8f1e1db23aec78f0eb9059e3e681668e4f1f3439347818f9a1f0239ec7810e791c663c087188e231e04388400d8f86003238bc7c30e2d1ebe3e187ae8eb31f9c3ac47538fce1d4a3d8c7ff0f611ede3ff87b68fe3203440547bf901a1efa3bcc80d0ef11d4640687508fa7205c3e94701902e1c023dec8170f791ece40b87b28eef205c3bb4767902e1d9a3efc7df0fe11dc63ef87708f571fdc3d547158fee1c523e8c8050fa11bd640286f48d6f207c35b481590321ada3ebc81d0d6d1f5640d86b68fa7205435b450d8fa614323e8c7d10a191cc63eb850c8e5f1f5428641678e5e059a395c73102cd1c063958166801b1c0400646fd8dfa003237cc6f900191bd637a800c8e0706842978702a39300f43ce428b85ee0a2a146c2f705190a3e17b828e87130c7c1c4442f864210ba8dfc1a9237d1d8e1918762a37306448dc51a185fe4682873c4f721cd461617e9184a1df0c8c877516d89f245b28c9c1a92325461e17f9186a31f0ca48c751258dd644928a0c327228145262ec9148a25b0c9c89651098a664422876c1ab21d9447617b911ca2670c9c89951c78a7e0352868c4e921a108461818210880713ec20141d5835207520ecc1a903b1075e0d481d6a1670c9c859434386460d0a25ac4f709690d06191834087430c9c1d0439b864e0e6a1ccc32707310ff627d83fc87f713ec1fd440189f61002137c30104dd09ce180827288630ca421842a985fe0aa2151c2ff05450a8617f82a083b706a40ed4233835608ca11bc1ab046d10e6194843888670ca42194361864a0d8223ec4f908f911ee27c847a88f313e423c426d860209b2138c30104e108ee0d5823a846b06ac11a4239835608e20eec1a903b90d8e192836286bf0c941af435b864a0d6a1aec32506b90e76193839c873f)) (q (ReplayFast.packedGroup 6 0x5bc02080c1009948e60dc81c70fa133ae18082ff246608f401b8ceb19fb33f43fa4d518a2648e267ac2ff06063542675c30105fe48cc11e92fb0b7e432c973931b02de33d46758041006e06cc39d870f263b0dd40294cf5806e06cc39d8799067217cc1ba8cf4a6370c0417f9233047a00dc0d9873b0f321c3c31792fb0a26146c98d83650acd4c6e18090cb25ce05bc19c8ceb263301040294ceb99d6111467a4d87888a361a3a5c3d70e954c5e17f83030af2354298ac1ef03614c4e68181e11acd4c4601781b0a61f0a0c00046fb8df60e1a986c00f0e994c2e2e6918281ab14f406a53098366483419b5307806e00c466853058c9a159a981c05900b6359c6a68da6a28b00c48a283389a9700c46a553018e1e445a97ec50f0a32168297dc2ff06024b8606b823aa5971a6430392398a421692907c7df0be5358602192ae9abb14843044d599a960ce26abd2390365354e17f83011b724b2c6ba4d5180c607726a2cd450361353e02c80829a9b0bfc181858300de07726a5c79b0e22014a6a3c571070d351640380529a27201c0d84cd5801a1cea3a5c577225905be0b7874b1ab20ee468980370a721d2c6ac8d47047a35142238441089a355c6a98d6104b217346a592cd25c2353c0da873b0f320cdc1b58cd49a8b344c01b85391a8e08f4907833a99fb1cf40d9474b9a26351c11e8d451aba353429c8037036a1cec3cc92fb1aba35343a583bd074a33f46a8803902a247426aed2f90e9735146898d47047a0e8c97e8d4d007a1d8c1e683db1aba354467e85330e9600cc884805b25ff1ccc39d873721b61c5c3ed83870106104c2ca52fd874635146898d47047a14e401b81b50e761e6497dc33706ea335297cc53f23914bde02d873b0e2e021295fc05d0ae20e2261ac2b1059630d26a2cd1305fe0bf497092bf1a9635140f181e11aba33f497ac69f02aa0bb2979c54521dd4bc615f8b38a5df1ce43ef85eea5db0f743ce52bf9a264b8c96f92bea5d7173430352e98a7e0d02973c2ff06024b9607185d904754b6e2bb859ca38f00ec3ce4d49807a471a3a5c56f1a9235120e5c1ad25b6020a000c0010006072c3a58224a5c3344c0f681df25c14b8e17f830325a54b866ae8d4525bf0bfc1819216a5bb053c17352cb8b9e08d26a3cd471a25352617f83030ad215b40ee806f1aa11d1e141856f0e8d351e9618d47259609046a452db8e2a1cda96cc5cd24854b5e0a890b6a5ab1a643054aaf954a2a8c1598aaea5a7018c0ea52cba59605be6a6817d02de4b441c08112a5a314fc95e52cf86060bf410c52cb806e14e40d987330ebe35249618d4705fa4b149658d610c9a14f43a2860d0c1616fc2e68d5301a2088c13c8bb3088235648b286991a9635740f68b1aa59714e401b81b30e761e649628cd51a920dd496552cd88ca4622965c0370a720ce49588445007e010c6a98d4f259311941bf92c78aa60d82962c17d02de044a961c2ff060248ca960c7df0e714afe6ae81ef19f94af601e874ca57717348c752b985ee195c3e94bab975610942078a509757295c2088c6e954f2a9c5e382bf1755489e2eb9226a56f195c33e52b580d2017c1f252b3812206540ab52b1805e14dc12792af80a64ab640381b2a55701040188053066b1e4c19a52a9825e19ac25c521d8dba4872953c0ad015e00a2952c1170cae0a3290dc2d3038a486a951c4db027920563bc88148e631cf439852a18a720ce2945c0dd0051448e03181a9224531c6945841f081e31c294fc41f08162bd294ec40f15c54a6e0c58119098e475e8eb8500a4b3062c92c52998b1a19fa94bc10d08f94a5630a863aa1370eb41da90670792426a06ec0e101ba0612949c4d709b2130c583529182ae45e409181daa16b42d483a528f85fe04940c2528d824a0a9a654cca9082229ca945cc83081632ca944c6e70b1a1954262867ca50f064c89b524f83b216c49274a6994d22a042088cb294d310942078a68a50b16e405e8400a4df49bc5c247f38fe617b2903c0fb240d4a0e15791f9838a47e2940c3ff017a16e493fd177042149f611e9233048d49ee1479277a4ee0c3a93cc19123b307141578659023e476414792778ef21e1293ac06324d949ce10c9271832e0b8c8c2526f884a27aa936c57903b11d3e2d682af038a07dc3a787530eaa1e24102815d23bd48be16e922ea4d706448ec526984923ed2905c4e52415499e0e282af03ee1d3c3a987550f120814358830ea4cb101420d841514a149869308a810832298a931c125230d498620d8425193d28ae13a8a2aa4bf173c306525d8232132c09d525b8cb22eea92cc1170cb2131c1478bc50279495e02081c0a4ab16040ed52538caa19f2876c6c321da09c2928c21d223948ce06b8232a453040c23d521d8a02451c33d4165838a0592904c329064e12da5ddc1c522ba2eec14752078c3209aa6cec39317eb04b425d4bf187162fbe35c86bd17b712ec0ba90dc979f47ec09e4bc58e4e1df25ddc7790ead2ec601c8094964b040c6144aad8232128a50dc175097523ee0ca914c8e8b23ec9038bf10e8a02440ca840f246523f617f9228903f451c280474591f62fc49048bbb155a481c9288b25058e022404780730e8a2fd4375881f0312107c2078bc517b602cc5d8923d098e2fbc1c591ef21ba1af490e47458e8a23ee5e7841917e1) (ReplayFast.packedGroup 6 0x1f029a3c237055104d69a38b0a810b079409a8084a6971ca435b534980821ffa9a3c4c7199548962a0869b24494d161f792ec9abf01046af469d82a613dc34e510d89ee44329a1c57903b54d0627b869909d94cfe0c886eb0622449c8dc533d81ae08e299dc69b1b3d4ce62bc859ea66f125c3055335806606c2999c5cf01ae095c11c4ab18a722ac2998c6370ffa1f52997c3d522814bb6022854d0695462e01d854325d91d8e01d8763265d454627c84f70866462c00d851b22a14cbe36386bf09ee0f6c27684ef02aa1a8a385c7070e161bdc3ed834b0a06165a6b0c533005e09046b0532d881e32ea995c4f70d320f7c276532987b24c9e2a191c8a64b0cec9068ab0a64713e427b84fb07360e6400f84398a4210e298ec4f715fe131c65e531b89ee13ec98bc06f0b060e82983c3cd25cd1a7634e84f0a5ff19b427852f580320252973c4f709f60e6c1cc80110a221e72966c4f909ee44b2965c29105cd143601b850ca5870f1c19d52258b9e183a055c0ab24494a7e36386bf2392054c86b85430d45020602780810e2a1c2a94ec659102a494294bc0411009497e6898054a47b1c4488b521389f213dc8a451558b9a462a8a4c0d9086544b61949148a21b1a7c0a984f0a1f313dc27d85770731356636e867e9aa72bfc6a8c4c515f13536335812f054d350636f8655242534f616d918695bb4a7c94e8adc9a7303748c14beb82d22faa69ac045037d34c60f08e189a5b016c2b692fe9a47154c1af4d178e2e43e267cc29122ed33d614881da99d7197c25a4cd18af21682604c6270a55300e2bb839c980313b409384f497ff049c25e4bf980b615b45fc4bfb8cc21a8a5fcc3b7070d2fde0818476971f18143514ab58c564a5a558c03703691c36019802f1bdd08960688245044a1c340da47f584ae497a3f7c039263603ca3f6c70d03651ebe253918e8eeb14e401b81b28ecb0bfc17e92f48ec314dc2e181b304461c363af87328dff19cc33acd7502de18ce12f8d7e8c63062491e454987ae44aa286d0fb0675133612f827e885f15041eb92da86370acc58d42eb8f1a200a000c6731a4e000468f427d8dca0c42029c2cb168d000667c842f00a6000417f82fd029e0bb2029c0011a3605bc12f82ff06020bf469192e31a2e0a0c5fb8c0105922ca2000c0011a3605bc12f82ff06020bf40298d2305d6096c13e86011a622ffc6048441056234e40a88abc85d708fc0b7825f05fe0c0417e8b9f17420abc58b427d9a46346c17f830104b618045ff867505064c5c68b40538cda014c12c823d0002346c0b7825f1a8214d42e185ef0fea1dd413f405380a634c401c87ec80a711142208d410d3a34e2000cd1b02de097c17f82fd0c5e1334000823d047e090c6918d41029e0bac33a869d1a62110469c40018c5e133469e85311a3605bc12f831b000235042e1844d0c6618c469c815119a24c1c02092e31a2e15bc98e816f04be068c383870d0e7e1d7c3e88771037a088c2a4827d019e08840b781fd05e60c041438289038a1f5c544818902cd000669e86751a62171c0688441044634e43b287610dfe054438787db0002182c12c8d2300a60a0c68b8cf5065b14440ddc5210c0d014e17f830105fa2fdc60082cb15610006298831b02de068c17f8301060619b434e8d2325c6345c2b7828303ce14345c780010b2e06ec196805319a119d601c8d3d0d921b040bb80d90b9a10dc3d78d390976353468b86750d4e09643f6c14f0e3919d617f83010c1609646918675050630023d7c5cd01b210dc01c8d3d02a2129c0798d2d04b20ebc69187af09ca1f7629e86068f5f0bfc18082fd156a300c1588bf8899b18bc68d82ff05fa00e42668d41088a11346988d3902a21c74886825a899b05bc12f8541099a34c42208d3907be4b2a266c54100724c5c68b817d0d920bfc0c0817706020ca406c85cd086e181c34c869b1a7212ec691844700ca0a0c69a8903259a012c014442f9a3605bc12f8cf9085e14c429a8d3d1a824c5c68b82ff05fa13341418d230d36096417444cd85fe0c045fd442f9a3633e421782ff05fa08f411f92dd1a4510be2178003001233441ba8d58885f05bc12f8cf9260e1f740b7825f0b86088c3b2875f0f5e1e643f6833b099a0ee41dd83a5085e34e469e8d2d1a62129c3a547dd8fba3502266c3a3093617d433684cd1a72054427947dd85fe0c0417e8ba3180a2fec12c80ed1a460ac455b450b8a16088a339cceb258619cc12b8d408f4f0afc610467399d6349c6a98cf925864bec9738d31088a1704290851319ea345c3ee8d3d0ce616841d183df07ae34e4696805d0ae2127421787a7071119ce3ee8d3d25ce34c422285c1047a000c1298d230fde1e5c3ef85f50cda19cc69c83df1aa11fbe29085131a62111419d83a30b411f762908cf51a2e4b9c69884450ade1fbc00182531a4619c40f387dd0f320eec19d47ef8a4233d468b856f25ce34c422285c1047a094c691867103ce17d43ee87ef0f5e1f6c217915509360e8c89647dd8fba0eec2cb512d875e44b469653218e7e06fa6a9cceb1aa614d46934d5399d60bfc1808d410b9e095c11a4ceb843633ac29c85371aa6095c6dc531f8026007c04c531b803e02728a2c375228933ae17f830125f648cc290823d04a633ac6818d9719ea359c0ef81af0e761c3c66f802f259e))) (q (q (ReplayFast.packedGroup 6 0x16eaa3dc6e5061951de1929476a8f3173c11b5477864e50dca3ac0b307f918fe372863ea8e702bc02554719ece41dc29c94709cbb00bc87881ac858b381472e8e691c9a14cc16254719cd23d9c9a48f9a98eb131c26a8c74a8df15541ad54698a1e51a29edc01d0032003c082804a98bf317c56b82bf184d0b161d78d4e85870ab416182c5159531169ed840f08323112a36c53b285551ae36986c50da21af49d6942b28d314442dd4ba58c2a2e92a33c53110094f1e16293c6a8cb48ec09b528b8da61b44365804b08fa0ca494554378a3a50daa31c6d30da25186030805f0309517e01d8094a2071b4c36894472826440aa2ec04706bd516e2be81d8a8b30874903545780d60612a2ac4932451514e0738028a2d71f24214916aa1d7121c07d90eaa8a3050c04e544f844e4fdc69e544d801e006404e544b80320d7a897d12f273143ae263811921d5512619492a9135d503ea078500a7ff136c9ff92a2a88f15f40eb54458d8a1af435183df0d49510e2fe85daa8830b0c92e543f81ce03bc95353eb84f64faaa1ec51b0a4216ea545ca8b150e0ac458c4a8b85860ab4545543b8c12091aa1cc12b03b147ee27091faa86f148c2dd5435822e0adc09d54338ae6167aa18c1ab04dd50be2be9356a85b1b1435e82e50d4550ae2a78566a85315cc2d053958b6a4e529e1c22d0549412e82593c32089509e00b80230139509608184952301508e23c847502160d7aa10c1ab0652176429548bb917222ec295541f84f24f2a114c22904dd190632c811f094518f632086af0c7950762f0867aa837062c4e1541989ca12eaa0bc5eb08a550561e58ed0a827019c0ec4c87a30612f25e3cc8718f6179c5e3541180fe4752a07c7c700fe1c848ea540d8caa04648fdc67b23f604eaa05c5eb0e891cb63bc872c903f207c95b5409824e139c25d51d389d2474aa03c29103ad01ee03d8a8ea80b207c6ac540381f6118294ec2f925395006212840f13c14ffe89d8500a7fb0b641708238a7f71b742698500a7f3089c69e53f782e609c237cc0510e121be28eac18b05764752659c4bb096a04a48c14c9f9966101464f47fb8fe21fea956c2bb27d10136956804ca7eb00dc19d53f3981e310413c8c82a4bf00bc92f53f1869a16ea9f7c0df03094fb67468d351d954fae1619126821b043413953218ffa18da846d3210e65353e01b8d4e9a6b153469a4e5981da2ec26a7d0fb2771345e0198d171a9d0dc608c8bcf24a50da61b88e691cb20da47284371a11a41841b89076a11b0dac1bb908c82833e541b58f96827f04fc0ac8140a6974d2c9514b8f8d8a1af45c753e9822e46a29f3c4bd09e14f965ec84111431287e50f827714154f8e65f8c5104f2305294dcad72536316a9f0cf2f06ea37ea0a4c06102914f169e28f53077a3a129efc4e50d414f769ee837906e637fa9eece0506ea3d3a9edcc49080a31329ecc12f05514f5e2058c4c80ab1e4c02a4a6794ce101453053d38822313231fc30d05d618fa97ac04908da0d825a9c70700a12cde00792f48e834f4c59b827516a505260a48094837f1d040df53d5852e076a9e9c27704f62caa9e8c0d7046d05560aa809aa24f46e489393baa25f196489753cf96422df42f18b7aa79b007c04a53cb8c2e18fa9e4c41116e544ce1ea9132a78f178c13d900e968f4f1c16282ad168d4f1e59c82b916a93b0676083af1d7d4f161dd83c31cf54f0e1d88ec6a783018c04c4b898bd6179c5c44d13805e344a112c5c7044934e68aa8d389a5b0ea4696408580b202123b0c2490ec14a6636d9298a547062c951480d890e20329dac44b27694ea62a793a8a733062c9cc53258a724c929c2c4c727094c560199314a6cb15049b2529f89d64a7a961c03525851d1e0f38746a397132c8e55195899646529dcc53927714efe0848272a77b0b1c8f0470d806e1c32952c2bf254947c60c491f0a3df13948f74be389ce2f8a9ddc6eb061545f6377917ca1a313dc86853b9806e0cda9dbc03b07a247429dac53506ee0ce29d9c4a7073d4ec606980f2a75f0e3c05b83fca75b153c2a886d4899b090426653ab8c2e09aa5d5d3a71755417628e85150acd395e72b837506de417272bce5706ce39329d4c5730a7614aa9d3c421083e102c53353a58aaa0d7a9d1c0470309297620a8421081629729d0c421083e1054530539f832a02bc0c24d139a2601329ced22704714e6e27d80b303094e662638500a703121c9c053978b0601bc27584e9073d4e562d8852aa7271b1486e510583161bac88253918b9e181a9c7c06d095e0e7a992c03726494e3603181daa7171af436286a0a713198411382db054a05cc1365387832e0c5a9c2c11902794e0e0c5813a827b062c09e53818dc64a529bfc5c304454df687c83c31bc14dee2638a6ea6f3053c8c853778e2201429bac4970c194dce2a093718af24d929b7c54122ce1a6c290859ea6db2fb494dc6e325354dae653841114e11d8e9798762a6d30f3c973536785ba1a92986d30d06b94d9634d859ea6c7053c5d8536189f213ec1bd835aa6bf1e543ed8592a6bb1804278535b82a213ba9acc4451b7d355e01b8d56a6af018c0ec4d73a6ae09041258d72a6af35f41228d70a6ab32942698cb0a55f00bc02092aea6a713dc27d806507414d4601d874ca69f13dc27d83d122814d360208d4b9a96) (ReplayFast.packedGroup 6 0x4143bd85d9012202240478217042a031c06494770d8a1af41628c4a984714cc4c5c02f21e206ca4a6c3f3013d0b16a178073074613941ed83d5058a51f43a7487f9ea63f1c0ef90448e9f434c08942c5897e16c41fe8f9706ca158c9f88351281e510c5258c230e9e0b144988cc3090221fc4a688ad02324412162c2c50a6614c47a74931932e121c4c542c5858a01547a78fc503c6497a02ac7c1006201523a7c74f214609648d58cc31f9e3fc48388fc7208a0a0c21589309f9f10f47b08fcf209a14e4a5551ab9ece3f4ca3890a983be414a851d0a320ee41fc21f9070a147428c21e844b2151428e85784452145292e0d58a4a9f2f153c2b3851725160d840248112858b385c70281e30589308e2d8928b272a510c8d54aed808601047cb45d9820a1dec36286bd042a308c300942d0d461a8416d84e515da066436986d10112031c073810f2951038e2ec80e2839701640f081ca984708546118aeda29e2bb2611c0ed03320854082877b0da61b4404480c7011e51dc073810f030a308c2b1837f28e6514c292947d281e0ff41c5813098471264a15946b1846145c1ac8028a87f14cc0d94c238d96126423e943f1846139425883e09847463c0988521184550fe1e8874d07fa51a2a1bc5312295504670881e31bf52d3e7d681e31e5d1dee0768217020a1b1435e86cb0ef6180432886a30d42159415584bf169d2bb6a1b947d15d92d3e5a794450832107c61d4b4f88fe465a3bdc2150ef650dca3e8b4f15d9324e2499136969f08543bd8199020a1b1435e8b4f18971a9c12c86a0988f131c6494b4fa942040c07e8173287a1b148c184ef097a15ec8994aed833250fc0654ad5990609e4607477b842a041436286bd0ef61a8430285fd229e51dc9eb93948ef70854082877b033202cc10b86c50d7a12fc8a7807309de03bc04e801f28c60184032810307fa12f41a48429230617f435182ab15da2b545a78419188e121c6254b4fa822317256acb4f159e312c0c58ad495db465ca5a948715da122c57354b5827e5276390878524d5521e20c8b01090e2c225c7c1170c612d3e5c7818b08322d3c62e4b8f88322b5a3bdc5b105b61dec5c7945b0046503a3bdc6c50d7a0b6c6a684ef0d4d1d663bd875901552d3e3718b4e9d8f3b1c7e081e11e8951b615882c71679307e15d8c1ea8871b4c368942581ba10ca55ccab9152a0abc56353d7802a008404e51ff8232131c9c14c3da3fe30f462051ff883e4f5a3a7c74f1295476629c9296a3571b14365944297fb1ba41884ab78a72353a54ec40f18c1255608c811717f9080e0e28202820b2adc10a82170ae6161c36986c50d7a16a436594772946166c0cc81050a9e16ec05991ff281e453403983d707be022404783fd069225542b28601284a0d8432886a501fe11fc155939b022a46ac37385bd0fd21f8c3938751153a062c09b4a9d951a2a74a4e8abea357301c56b8c57031603ec30c846323b246aa4aac5730a9e16eca36837f27e20d448b4945323de2554438894b123e25344a784d5101950465a88ad7184e4ab46284c3d881e30f2a07c2db2872308c0d593949893097c1454c2385b608b4a1c4b4f98922d4456b8b4f281e309a5a7cc4909b22b5a56ac6e30a021f243e387b70e42527c5a78c4715aa504461154459892105462051d98f6e1c8a55bc0ed042a085c2b985870d9651dca518105288a15942a785bb0166453c03983d707be022404783fd06fe4fc41a8916928a647bc0d58d3d0e9e2adc4d0c4810916268255bc5a923b22adc54b51d98322304c8d991d8956f064436286bd05561a942ee8ab704f2521c48151ab8da61b4403980c7235604daa22c6cb0ae60854a5181990b0e1b4c35e85a90a9e51b42dd86010166453c328944500e60f5c15582db07fa4bd49cd8115032249ac609878b23b21c9c09b54b38f6e117aa58c6e90b7952be3008650a95b0e2c1fe51d9a4d61e143a88ac7153e2a540e291d903ee2c14039943197d647ba609c6e90b7a1fac8ef4ab9858e0ac45a1410584e650c408294a4956f1b9418887870f161ff43e5863b2372185c55b93991592304a55bcab709822ae2a55c1df1a9d0416044808f0209345e0f08d168e9f22a44c988d10e9e24b2636cc6d081e3202a54c1310309521e15882af151150e68d09439230d4a2e36986d10d96041c945818508f2155407085bb290e00a2a53c1e11ec952960b5817b0195528e2b9949aa943518c077809ca93f185422e549d838a07daa4dc53b0b4141265ad82c715c540f682483b9074e40f2824d049074a410aa4cc32506460e0aa4bc6550232133c25153f18aaa4fc2a4ac5eb24394fbe4e18a4ca75705cc0bd807121a5426e9d5828d82be0a321dac5e10916134c90e43ad875a426c1da83cb078e41a2517c0450381270e9f789c3057e28baa49c2b705722b6a9f7c2b30596270294ac2eb25292c9626a93ea945728ac5244a4ba7de00a2520c493164928ae20c8a4081c7038c21b4a1f9c6e0dac80e4a07940e287c5254a07945609ec13c8a06945728ac3a25491a4ca2974527548f89e20f82a46c22727ee0a9231fc61704f218faa45c42508363122a44c5e30bce29d2a43c0bb020e0d6402554858bce202a513c615144d520e1a8804aa9030ae4560547f82d609ca40fc4db103d4fbe36986d101b64fbaa3ec51f0a4a)) (q (ReplayFast.packedGroup 6 0x35ac27b874b1b9a15c418f8de30ff214dc0d0921d1b6633c401781b30e661f442a39200a43b0e94984920f86ea33c2900c4f909f615346e1837d06b533f66f19201241e15e429d85a1263614dc90e83e3242637546a48ddb087e3434019909b0cda33f41278d8e99fb14dc67e90f0a43b0e8c031814f07ba2ec46ad8db319e2030402083751009483e6f1920126361fe429b8de103de34340318039029e02746788d8f07c200bc12792131a9250fc6ea8ddb0e7210fc31a920ea4031b1c35f8d9f0d4a07b46f08579213714ec2cf508d83c6077c99d8de08ff3170c2e08d79259a3752282c6dd2809140e2a192da837f01643fc85050a0606fc0e447f983621fe439985090f5a07223fcd08d03611d9e13b821d0c2e195c36c85e30ece1fe431c47678ece1ddc84d4aad89b6062c90e47bf89962ab2357c4cb24ba48048d246ad8d5e1ab4215846109461ed63df87b4aa4b0c0c2db86d4a3af062c8eb412d825a54925e7cbcf0cf5433628990cca2e30d34a9047fb8ff645c2a9bc12f240a10d4a9b5539825e54de33582a4aa6b066c18b55338a7a183aa98c03b069e1d32a97c61f092230a2a96c5170a52181a3fdc7fb0c6d54ae2da8357080130261938541181154a61be8340a9d31af435d94e8aa4f0d3452086cb07f554960948028aa471bb4328539382e605ec9c984bcaa4311dc23a817b0d96100291dd23b061911f61fd83fd0d9605ec23e551f82ea12f2a8ec65f0979546e1fd83fd0d8a286aa8ccd2d221148160979204aa2f0b8418b55158cc6199c2955513a4f653ba059c0b3080154462a9835aaa1f50ac2b3950d8aa610029d9c465094e4ecc2908430981315dc29546238c463022a85c3f528b953fe01c94feaa13019401c8098aa0f019404c550582a22ec2110c5c3049208829bfc25f26fd540e02f806521b954061ee809aa9ff053ca5451d1807205448e854fd8a72352aa48c5c704450e262b68388a4cb00b40285255892a5382630d49124ca10446304bc7802a008404c407b80fa01ea5e0c62708f526e614c925493332f1ca058bc10bc631e2480c999133626e42f389009333502c4cc85e311e1502e2f0940a8bab17542e886d4a9f7188c36a85d508f953e62218f4ca9ef11147af46118c220a3aa7ac6d90cae4864308867a8f571eac3ca54f38b96172436a5295831a1b9494a8310a9e3198415446778caa132433b4d8d831a0b241874bd7831a0abc1874bd589f213dc27d8bd517ae10ac5e94d8b9b1a362c0c254ef8a76159a30ec61d0c3614aaa76c579271953ae378826aa05b40b481a8445202d53a61a68c2902f61002a73c62123e54a069408218a9cb15642af9134a9c70d3494254e18c3e11eaa6fc03b29bb14fc3a654db8aee0e82a6cc5570da9535e9d68566a9ab0f9c1f194d38a861d3250fca1f2045534607580e5060646f40c2812323e93ffe7ff82411ed10d76023835ca99f063418754cd8a3e145c2b341bb8a8206ec2cf54cb864e0c8c29185150b3e0f823b4c76907f553262e68430a19b146c2b348a39146433459082ad167d433616082af1759228e5a690cd1765228645088a3005149ee28785190b3d477e1ad876986c2011c86e431b96320c6c5934371830e0b4c03c8370851b15d42cf426b85be4e1a0b0c7870f061da43bb828d04d5057615781c50dd216b43bc820502ba058493d47798eae1d543bc8783051e05648ef54c7879e44aaa62c1a10082335666a81aca987153c98254ab85662c2aa1bc4d509822c12406c4c110194ed62c39436a62b00c49da52638a664c52114c6250451474e32f91d2821b18ac0864c7f85ba498a639cc732956120463f4edd9dba0eec1e183a91d9952fea5f94c187760f0c75954bfa0360ef475d54bd83de3c1aa5dc6e30a0152e61d490129d8f39cc76354ab891631ce63c848718e547461ea91d0a8db51b40f781e91e1551b674c81e31cf52d865b0840f16d141a64cf89a908562652739ce7329552d2e5a5946d15213b7676e83ab077a41a276eced5074a3b72739c1f103ce07b473954aba95639e40f18e96a95707bca554415883e10542058c8ca96f103c4b154b18a9e16eaa43d17707c551ae03684b102613a76a438e9d28d6079473f84451d0d3a760f581df1d3a111475253098a7200dc9845487a90e077c0f58e98a95301941eb809c8ef71deca544bfda96252ba3f5c7eb17f952d61d88d4ea9633c1c0f48e76a95f3cdc75d81e11f6552ae0f481f11e111766a5585d88ef71dec78981e91d0152ae0f481ef1bed52a67e98ee903c23d9a3f5c7eb29610cee226833a953b2a746334d4780ba351aa50cab916a1521e78581e51cf551de5a68a9305622cfaa38cec31e8207847de4de983be37a2a35cf191e1611147885469889a11047335445833a0b848c2544383ca37daa17c543285150b65bc8b6d881e2db2403c8070359503e21e8f629dfb01040218efca7e30f6c350528b956248349dc525f888a43ca72fc3a50776397a397c03121e5011602281a300ba1cba8fbc5c30be946ae1dd9466a1e317042fa4d138082344a826d23709312e3e1588b8e9f9f105420f89749f2f00940d591a1026134c62028c6e99870b6c09845d99bd2078c6f341058bb20414a529180989737cc6988e06984701044c5477b83c647da162c041184504162ec81050d7a1b2ca5741058182) (ReplayFast.packedGroup 6 0x25f487088d29abb213421289949ab7064c9474d5785660ed23d5c6930d0e1b52213c7ab084d353e2d083ac89b3045c26c82bb00fe475a69dc4d523ad349e15992b695f3130c26c84d115f1343603683a09a0715cc2ba86d496df14e45b74cfd849e092c82a4a6394c6122c52f4cf1894e13c262fcc5f19e22b1c1658c3899e30ac4a554cdfa79227a266ac5111ab931be27290e697f7173421b4397816e0e5a5cfc5f90bfe14aa5b7c03716dd2e4620d8a1896df43ec19c4b458dde2fea5a0d015087e4072599c2231dc211147754b2b877a00d419b4b2987863a322fad1c10be92c6602d808296270eec8194b119ed209647a04397872e4372587c3d325b52c3629c8d56955f040c30f849508f12a6e8ad85bc9513129c071407b80f627724f0c06f0b06076233fc2d10bc619fa44dc2b123c1225e378953491271444290860e85872abc1619493157d1fe622692c28fdb0bfc17e92dc8e8f1d1c12287ad0e6644223eac21d1fb51de627c922a8ecf1b7c08c84cf0c611d9637190ea8ec319949e1474d85721d9a274c12723a613a4898815707ae54223a5c1d500ce515a10fc533043d18ce3198ef107763b5a395c0e315691c567718fcd03c23d7a37fc3a30646070476e46fd87820efc76a467581a25242319c3bd078641fa2f7c55b0ac214aa2cbc5250a2e16922b4c5691d660e9475a4569877a0eac809454b9d0a077c751442d87c6536c1f54389835654b412d43078776165a179c1f11ced0a1e07192bb04b5088e21e844b1dc908861e183bb1da1087e01981ef2a31070629185150b3906b628c85110acd033e0d48210819b51b47e38f5303c23b52004cd27035a00cc98180cf001203340b782ff060248cc6ba81c1043e088458b421f8346087c10e81b7112633520e0c30106062c3410e8b0e835b033c00480cd05fe0bf4681867325c635d46b3828325ba365a067c0cd1a4e1b240bb830106061d2c3a68d971a06053c97186331ace078c0e28db515361bf43b28db10976131c5c84009847a0334693816f05e60c0418182fd0bde35d433a8b0f1656002468192e31ace0a0c14381fd1b2e09640a78db9151214dc2e18189035e04dc399871f0ebe1c040678222801308f46938033035a4c0c17e83010cea2cac1818b0f0bde35d411e80cd1a4e0bfc39987370e7e436c3ed842d0012046c06780d10382359c8bb92df03ae369c6da85690e2a14cc5fc91ed0712165405582b30caa1de20e0cdab05fa0c0433a8b2b112e0c0c58785ef1aea0334693816f05e60a0c14481ff03fa071c6cb82591afe36e429b81c10a9615346d192c508fe119459984610f761edc39583070fa910b6693803326060c0433a8897047a10b40b746758cea17be11e80cd1a4e05bc0d182ff06020c0c17e92e50ce636ac019832104a64bec12b8d7f1b2e16fc2908db903ae14dc0d68d670e661ce43ef86ff0bde48e458945ef856609e42f746ff86020bf459582b101da2a22216d4c519bd03360668d2705fe0c04319842d24662c641108d74885b349c37f8033260605bc066830305fe18cc58881b705fa2ce444d81a30d820c04367823d035a1ccc37a8d7f04be09e46ba8b4525ca095c3288dab167e12542168b408dff1bfc066463382de1d3433986331ae9033617f830116521d3433980cd1ae91d36693807303de4c4c96f8db4819b033418082ff16521d2c6cb8d270e9a09646dc8761005e337a3a6c30105fe349c5cf8221848235fa066c30105fe2ca43a58d97019a35d41108d7e819b033417f830104a608ca110cd2700060bfc1808241173e09646dc85370fda08823a5cd2703da077c6da92df1acd1c5617f917725c6369c1db8d028dfb53fc6814597877a0ee477645478c02548a18fc56f0b2d068669d85471b660c7c6e181a119e10c7e27c84fb06fa54420d0c5471b6606849a78dcd063e13e427d83ef16de06842a38db3269e37341f7836f09f61bf463783811bb6120465346fd86de1bf418f84252692356a37ec5471b660684299918b1bc1151e0d086fd0a8e33c237ec4f709f60e8c1d291411b9906860d08cf08683193482641a19a1a06846f185370682373418f803303621cec38b931b1ad61bf487c878f1bc11bf698d8d6b074610be0618d16868306846f185371a1a016c2178033063e06c437e873b1b661c3c38b853f01860144041836507460d020d0c42f03411bf618f85390e9652d20d0cd0d03421bf41d58dcc8dfb0e8c9be41a19a1a1b1c0bc87151b9a4c6c6b580590a8e36cc2a291551baa0c840d080cd01a21bf238ac31f0a8e1d346d946fd9af200f499985cf04ae03cc15382dd0c1d0686019831f03421bf438a91108e9b1514686818302e213ec01e874d06fa032c6e180c307de27822a3c31f0a721d2c6a7442f8082356a18fc31f1b9a33c43fc85471b6614e401b83a50f821e6c38893191ab50c7e18f931b1ad6078c0f0908d1bc210bc68647f98a8e483c6d9474b86ca13e427d836b2a22370a2a3c31f0a8a1d2c1b2854726a234322a3c31f03de07840f585471bc11d2e18f874b1bc207bc68687f91b8600ec2a2837d0e991fe618f874b1bc207b46cf81ef1a1a33c401d814f04b203cc06b8d791ac2363a3a5c31f231634340f081eb0a8f35ac9b98d9e863f378c67e8d6b03c6077c0f08de11b3e343418f823d049244646bc431f9ab6)))) (q (q (q (ReplayFast.packedGroup 6 0x115c2f086d90cae0bdc4af933088af072c6cf8325064e0ca423e9111241e233a0e5c6570322355a0adc28510b6118c0ad845712221d3407688f282b7216c14286d90cae0bdc4af88b71322263448785ab023e25f40ad878b0fae16bc4698d9f0566072a231c85b050a1b6432b82f712be0c941948ab509be22dc4c8898d023e16ac4be815b0fae16bc4698d9f0566465a0adc7cb0f721e0428084a502b60fbc23145ab9f8e357226fc28510b617841928329156a097436c865708ae267408f88af057a0ed433d81911012367c3bb92111185115e142885b101a115c15e88b288af203430a85e10db2195c1da867b031e064440488531b3e4ae47e388d90b5e2602142c4d900b222341428d7909ce25ec22b84051311115e26c8059111a0c9c1948bff0d8a0c941fd428589b226bc42d899b101a06960d289a4839709e49dd41a5a5f6369c4b4405980b213640e58d9f11c620fc42d818b12be1b8c4cd84d50a021f143e7878d034a194c19383290cb226bc25e817502d21d5422b82ab050a0c5c86280ab1311115e02c84d910b6266c26a818b12be1b8c28087c70e4246b20e5c85b09b201640c5895f0dc6266c26a85010f8e1c848d741a583161b8c46a82f70fa606944718d9f05620c3a0d2c5ad136d01660998db30316072c02c897d116e216c0d285ab00b226520d2c6d90cae0bdc0d241cb80b222dc42d86d90cae0bdc6cb8fc711a621344ca81870b5a069635b872924b90166293851509b2181c08b84df0cae216c36c82bf0bc253d433d88090eee4a944088727101e1ec44af8133004e005c07991fb08ae114c09f823d030e034401a8059034a0e8c18c8325039638247ac836b00861be2409c47d1311137e26c84df0cae20bc4bd44df89b2204c43c84e309be266a43cc97b09c225ba409c4d910b620bc4bd896f0db20afc2f0867b1012204c3bb878d23e2367c465921b114d20be0998dd509b320bc26c88891b7212fc4af8217107e0ac48cb482f9112254c19490d11f9a21dc0ba8325064e10141fe887889b31364194888921a220ac7e6841b10ed13664448fcd1b7212fc42d895f11ba1364371818b15921f1c390943511de45f49be44d99bc2257c20d84d9105d23764448fcd12de106c42648b790b60c941948d6689871304261896e9113216c1928327065237844b68977132a26a440684c1133e2ad448b8889116e367c46e85af08fa261245bc95f04f2449c15788b691130c94194880d133e2ad448b86170cb2130417b895f064e44bc3e988890f8a1f9c0c7847d2026215a4bbc96d12ee103c4c08fc7273126ce215940292ef216c4af842512ee3f1c4d985ab0b5a25f4467880d0982367c91f8279267d26ce6f0842512ee103c4d94d678c2a185c6b349b39f8e0bdc42d895f12fa203491f8617225e404c43c497790b60c941938329109a2034427840f08fa212a4b6c9b312da25dc212884692db216c1928327065210144b68419132a26a4406847d133d4e662128852a6fb46dc41f49b39f8e25b420289b2a22316ac2d788dc9367103c4bb496d930a10644b64987864e0ca425e8c010969216e4d9842510b6103c7e3898690874444421534f8816107c4c2533b85b24612989c6e32731235619283290c2a2352981c2d723814bee20f89b6a5bb178c79c52c3a51a4ade35c9386a51f1aec8f94dd5874614542918323064e16946ea525d857e46b291fc3250652242c55a897e923b48144a048d58c2e2472461c3250652230c55a88d4a4730a8415181690d720c5a915d3fd230940c61928327081e51d44ad4d6185961d9a5a0cb41089610f48184bf7814235824afc95f090a120491549a385b2225a37fc3270dfd257e23f8bf7131a122c24489a30aca257a827d04f087a411a915c95d08fe526290ec425083625da907c5ad13093ed631086509e733ce47da81e11d79482649992051339480632a86df0cf52fde192832917ed47b603c8630a3c307bc7a051d796663b428e9c1ef1d6d472e12c82f097f3367c4694b2b86ce0fbc59587a317f1470609282a09563092c558450d8a7214328adc0170746008c04c51319626405a7f0cfe1049240d20dfc033037d446636e93fea22310944b25109829e025287dd121043143ae36186b90ca128be2a68a2ea1c31b0c351491d923a2ad44d2508d8046148c0ec922ea0273f34011832309d602442164fcd89ca36e27e3c325064e51d24a9c3270652547241fc83f12a53d7e2d28edc92930af40b2483f907e0c94193840f129120fe212883e9dc3136c0c586dd0902472c91f85009bab509c76e4949a8ea25226dacdb51baa22326cfc2151b3d3ad6171889692c3168476e4923864e0ca4491920512c137a62c692b69bc749c404a4de18dc61b9c4d94d9f8426367a6edc411084a26126eac4c7135d37366f68de91bcd370e7b68f2704863cd26dcc327065233aa6dac4db098a22126d9c4db09a621f26d8c22704b536ae2f591fa9b4f0c941948da38206124c23b4d9f907e254c6cb84131291365e2dc8325064e02f42014d8fa14241d422290ac8d571aac82b8fbf03c63d0a355cd8f0d563daa6c7c1df03da3f526bfc64d248535e609392089aeb21f46a7cd7506460c9c1f185150a460c8c1938d4f12dd35d66ae8091132a10644b74d61864a0c9c05180a51ac135ae05e90e09acf243c55a898c9ac3) (ReplayFast.packedGroup 6 0x3ec22e8027002e03cc04082db0a460fbc03a88371096089c6cb943880eb02041928327084a376c1fe891702ea4fe202cc95f0f92216c30a86e32641008e82e836500b2011442d895f00460c641918017064e0ca4493896f104a077490284c31b4e25c417a861502b2211c0c787e70f921edc3d883f108c221dc277809701ee03e48378ee3006a01d437a8791066e14d42294159a0ba01646d382f512e207742618045124e02044af832f07e21f248dc815887e301640228927024a020442d861503ba130c4b7895f0f6e1ec44d9890927f223bc2f38452865f417402c80c110b6369c4b8861505ea077426186e306520c9c0228927240a0d944af8323064a21dc2779313210a41bc73187c9008620143fe85350c6d0bd602c896f21820772142c3270652214c902883a84d70c9c194920883bb016402283270652249c9028972834b0bd417d8bf8810302042d5897d081e2652040c1dd034a0204022885b064e0ca4278849b240a21bc203892b0816248c6d389330c2a1fda0eec08110b617841948327008a250490284f1034b020413581dd0a4e1454303805910b6008c1918325064e06941f782850bc225ec4c483e328ea2ec2142c0810a4e1454303832f06520a14853432f808a0c9c1948db51b662472142c26b0102149c28a8607034a0d9c0138017088203cc11e805926123db20d2c32506520694226844521090696192832921121104848408180b2020422b81a51af209ac0ee85270a2a181c19283270652134c84890a707de0a14a3a847d20d21094a658846850b0fc42158980834b118c040c28504d60c9429385150c0e0ca40d2908906ce04cc0ee805902a23b9402d80351cce030c0218080834b0cbc27681dd0a4e1454303885b034a13221f8c32512fe369c4ad836706ea396a0d2c323064a0c9c1f78dc502a20f942c381a5081e26a20d2c3f1093e10ac0d2832506521b6433b88090fa6185c207899f156a245a197c059008a0c9c194832e84d701640228327065209ac252832f04d60a1429385150c0e0c8c1949073064e0c9483184c989b210ac264897f269e369c4ad44c9864a0c9c1948fc708fa132442744d9864a0c9c19489811f8e11f442984c9884a41a2252c26b03ba149c28a860700b20c8c1948d7908c641f4839849d299625ca231c05910b6178422bd4cb12f509ae0ee85270a2a181c42d8323064a0c9c194826b08ae118c25285e1111a5124265906f20be10ac1f7881313491296191832920fa41cc24e888509c25122231c5270a2a181c022885b0646250449b85e1099241f222bc5270a2a181c022885b06460c941938329240a546c4a0892b0bc2418a135c5270a2a181c0228323064a0c9c194826b20c613c4902892b080f3f1c41d8425127509ae022885b064e0ca42f08941240a13c20eec5270a2a181c022885b06460c9c194826b20ca41ac2f08443120225040ee9205066303b4278432f89ce4814493426b8a4e14543038327065e09ac1949097088207740a88edf064a420c1b380591cc2030c02188050a723d6a197c26b050b03b4480426b8a4e1454303826b065e1134142432f84d6149c28a8607064e0ca484b8441050b13c40ee426b8a4e1454303804510b60c941938329093648144a0886f0bc2138484183671246062c6d389330c2a202a0eec323064e0ca48339095088a42720e0c527004e31fc076823680b301641d18405130a3f1c90e885680b301641d185150a460c8c193896080b30e8c0118017013a011402c915b064a0c9ca3a80230a460704924922e8383101c495405980b20e8c42d85270a2a0c8c1938607038207742f0858b213e0e9483f41dd8746008c00b8325064e1bfc203898928ea02620e5c95f267e09e4a27891282b71b0c35241599b3e423202cc995064a0c9c203897d083a51d44264045808a016443e815b0746216c14286d90a4e145426c860712be135c0ac89010396077441f82df1aea13b495b898683bb349c8a391b882b30e8c19181590396070483f415987460e940ac81cb8b2222aa0acc3270382427a022c15b050a149c28a84d90c0e0a0442d80270046148c18c8323064a0c9c19485e109ba056411d81cb1b3e0774022885b050a056c0e5883f0746136427684f5130e1ae4135815b09b2115a022d09d214e41f484890011fae3e7c2e380d1065e0cc42a685710089115e1d185150a460c8c1938f5f004e4b5a0acc45708c635e40ac446388ae056c1d184d9004e13d44c3810101da43b222bc15b050a137442d85e10746149c28a84d90c0e148c191832708ae427483e83af0b4a42c222bc15b07461364276415b82b6056602c885b050a21f42f08db30db2195c22b8861057a0ed433d81590c21115e02c885b050a21f40e58d9f10ca0714430415b82b6016422b8d751af2216c14285270a2a13643038281004e008c2918323064e178426981cb08c6367c11d81dd20023f5c1419059029e0f8a22bcd79050a149c28a84d90c0e0a0442d80230a4625bc4b984c30bc2072c6cf81dd11963f5c0e288a682b70c9c19484d902b613b45ff86b910b60a144b781cb107e009c22b810104d643b222bc327065213640ad84ed17fe1ae442d828512de072c41f89090e9a09ac477415b897e139c0ad84570b5625f42058da712b9115e25f84e702b6216c14283250652115c309923688af)) (q (ReplayFast.packedGroup 6 0x1d9e0d5919c8e53040c92a4677834a22a215cc2b9042a19dc394841110a91d0e23f81128e53033c4c142898512099c13490f48dff135445446f989164fea35bd4f105cd19e636f8d8c8cef0ae4067864b884a103c42445af92a21bac4da8939116a145c292859f03520bb44438ec709b616ba322c6211106130443d4621898e13544c7461185662262307c60f110e26d43b389a68c1f1ba4307888b135a0464318460f8b1a217c3b388b08bb3176442f82b11131176615782c710d9137644f8957057a247a26cc8b512a20abc49c40cf817a16e406744c98f6a469215cc8db0bb2136446d82b90992086226cc4d90572231ca4e860f10c601cc26c84dd111d183e048860e89bb4e1446b82f5118a13748ea460f857208622ecc4191191136644782b9118e0abc16482c1118a238426c88be8b5f01cc5c745ab8a52145c3074527899e4802291c5290a2e4dd228ac5170a4a06a47968fab22fa078c2cf900c857306ac15c919d11810ae615c85230a2a231429388bf22fa03b44708863111e195c08b8217106216ac393881111b61b6c2c686788b5701e495145278a4e225c28a88c5043a148c0d580210a4a06a400a888f042e236c2d58f2b1e0a4d94794858d03d223846f18e748b57236c44785230356145c0108525035200542d785ab0b3e4d949388fa9012a078475745af911e06ac01081a903c616340f788e11d2649c45d845ab835600840d48fa703c24d8c75645278572148c28a88c50a5206ac0d488df0a4e22fc10e82771fce3f6c7d08f1b22ce16ac7f2452781da218c28a88c522fa238432b88df11b61b8415c85230a2e1494447859f0b1a19e44048777254a149c780825f1e6d149e15c88df11b61b842918515118a45f44708657111e163433c88090eee145c292859f01da16bc4478515118a008400a8863254a486412f81e10a4e3a422d7d17d2a5a40e22d5c1e3111d0ae61558515118a06ac15c88bf04b645f447082bf10c653aca9642b98a2a231415b82b910c649c447045238356177429182ab048e096c45f45238b5622fc29188e10bc6237c28a88c50356145c29291bb1182087444788db0b3e16347f2824f1e51148e291927110c516ae29188630bba06ac16f825a8a4f085c04a45238bba148c47085270266137a293c1ab05c2096a291c515118a045c46884e1111e4e0c393881111b6147636d8de88a2b06ac0d4851505aa48e228ac1ab03524c0c26fc025002a03ca17ac12f05e9137626a88d089b306ac0d482db23411326207914f1199130e2d98210894b07142d691cd0b79127e36186bb05aa4904152447d8dc64f2a231c2e322bd1166647840f193d115e1b5803104be28bc980874288a70a9415084078b024d5a1f8c6450c961b52197c15100ca480a194c42514250c9e212841913bd0c9672b837306f20db47244323889610fc83743198892111c21d907285eb06ac0d4866b05510a1625e84b70cbe13d2135c53506710776799903303c63eba0e5d4111c69011630c89b2802f01140e588571f8e072c00b840b13090116060801706ca01120e5c41f002d069626a9434802f005c0d2903112c9069642180178aca005a07cd2772239025e2ec8c4a81031b1435240758de2086202cc62104e501162108842804f1b74280402385ae4e1a00bc85b0dc6025c02c802301023f1c8098fcd12be009c00b899110fa01d426393eb0f9223c43fe941f2712243a00bc08100b2025c013819120ba008c6d3885b0dc63f1c8098fcd008a257c07c91b90f921f1c3fe8721283e005c13588811222510408088f301ef089c13640178102008c7e680591f8e404c07c8097004e064442d8615002e202a013c199267620fa00bc85b0102008c7e680591f8e404c07c86e3012e257c2f380270f92005c3fe88f722fa20fca0f93891225009e4af91b9159220fc8be8868802f10ac42d86150102008c7e680591f8e404c07c809712be009c00b87c90f8a1edc3de89b308ba11840af84a101e60fbc9c4890a812f016482e802301023f1c8098fcd008a216c4af892f10de24dc07b892b0dc62b246d387c90f8a24cc3db87bd0c2a11741f7919480b302040118fcd20ba011442d805909d6353c0d2893710761b8c260818f1b4e1f9c49987c90c2a025c2f380ed11d107062f3827b25290696040802300b213ac04082dd0cc2149c28a81c101da183494786a480b302040118fcd00b203e44c884c710f903e626084d51109016604080231f9a216c02c807512be1b8c3f38ac9031e20aa03ac85b12be2644989887c80b302040118fcd10b6257c03a80f701f201640d28991109a21f45fb8765121e056441f93eb271223c202cc0f908b201d407b808100463f3442d85270a3a10ac02c85e711ee45f441f93890c5a072a0acc19b267503e682e80451b4e09ac82e8da7109e220408c818f0f8e1c8409c8079115d03de04080231f9a4174022892f126e10ac6d3893280eb1f1c39087c50f7a1f2404080231f9a011442d8075125e21bc49b86e30f7e1acc04b85e711d245f48ff883f058e227203ad05d00ea369c4278425133d025e3fe809710b501d64af87c90f6e216c30a846101f602040118fcd008a0c94193807513220a1448980f70bce23dc9fc817507fa376a07bc85b0dc61f243fe809792be18da03ac7c912be1edc42d861508c2057c3e287bd0942) (ReplayFast.packedGroup 6 0x6a40ae91a1235a2262054c85f113e0ae493587830eaa1e2c39380c1031606ac0d4815d2342226445a85ad040e02a420f8e0d0cee3972064c1ab035205748d0889905720bec0ff81fd0a4e225410b889f0dd649ac144878b0192059a293c2b903fa085c28ec1ab05720bec44f926b0f16059c07a826c871302ac28a40c984c63f6a055c0a7035606a40ae91a105720714055851d03c20e240d581a902ba468443685170a4a03249eb85a11d8d03260d581a902ba46840648597035606a40ae91a1127249ac3c5840f0e4e24a49c29431126903260d581a902ba468449c85290192031c10b891f24d61e2c207841f0e4e24a44909385126a197c272838b17b62fbc35283fd096a1b4c1a68d388a3b02ac0d581a902ba468415c81c510da008400a851d00e602549eb852724d6165e10b891e8a4f06ac0d4815d23421e2c3c287270ea24e140fc89350b0e197c27286a717e224e420789288a3b06ac0d4815d234221b473c87bf00fe249449c8217123e49ac3c5840f0e4e24a45f591ef23fe24d2055c1ab035205748d082b9038a21b416387b522fa247a053c0ab014e085c28ac82d051f109445a40ab8156029c0d581a902ba468415c828f0182227c42f88b50bb216b444d8fa31e121e0c3aa820501523eac20f8e1304823972147c1ab035205748d082b9113e217c41685d9022e028c93591dd0f0509a615c81fb043102ae05381ab035205748d08898814f06ac0d4815d23420ae42948025033e0a3c4118515123e1764134926b1eea3e8c78480c10f061d540558929127216b410280a9014e107c4908e13005e014438386f70dea4bb40688fb91f760d348c14515835606a40ae91a1042e0e2641c8309884a24e2147c309042e0e2418482bb022e0a3c03993d724b214544d3894f0dce18845c745158352062c0ae84e51f7e13544a5946524d50a3e0d482bb02ba145c2928ec70b4214544a8828f129e50c42078946851f045c32c828f0efa1c9c8ff451583520aec29285171d8e1684739818b022e057415c926b24f21e0c3bb828f0d6a1454a188c13134d145615c926b0f061d540558c1313050e2618481ab035205748d08389055e1ed4a228870871306a40d58fa31eea3eac12f919d10d50c260108015012a09a41848829084a221a184c1ab03520aec7ba8fa31d2e01e441e87f7106a097c10e8515106509a615c81fb060a08620aec51d02ba09a418485270572165c0e283888b2f136c43643898a3a09a41c483090a4e203c28b85250352167c7e0858d0b5d1476292909b0a3a203c15c81fb0352149c1c48ec70122086228ec2b90a4e183c0e283890352165c7638fc10a3a2f1a307c26906120574269892c82bb09a418485270ca6183c293815d071206a433e85971d8e054482b467d901e09a4329891f02ba0e2418485250cfa426c82b467d89ce24d40c88d408ca705741c48527057214940d481c51f7e194c84d8fc08ca706a429381511ce514760d4852706121644739858d012225d20aec2690612149c40782b90a3a21c4436865702b9147613483890612149c40782b90a3a0e241848527057247c43c587830e4e1ddc90d86530cfa07a409f467d8a4e0ae418491f10f061ddc90d818906120e2490a86b504d2304c49c46538712145c29281a90ca6167c7e0465384d20c24293860f8b1a24e20aec15d110d147648f921b0eee202428e895084d306ac0d482a1024a0bd4184826909bb136c33e4269835606a4150812509ba01cc13483090546194c17a83890c1e064490a467d898a220a134c80f035606a4150812510e20c2417a894f099e209448282a30ca60e2429384dd04d2204c1c483090a4e203c0d4867d1f8216344a8467d901e0ae41c483090a4e0bec0d581ff12a21b6c2c6867d1fda20bc4044269835606a4150812527ae01cc407887106120bd44a784cf104a241408a82a30ca60e2415c82fb07be3fac7df8f8d04d207fc36e934a89bb0e2429385170a4a06a42cf8ec687130c24293880f035606a416482d309ba470443843098a4e203c0d581a912ae0c2415782c7127e470444543098a4e0ae44078957035606a441581c5127e0a844128125022a246c4458189071223fc13a86df0f160c221c4c1ab03520ae4293882b038a24fc150825b071219348b4482b835606a47ba8fa31f56097c8ce891a8fab240c3eb893c855b0ab43ea46df85720bec0d581a904ea3f6c7bf8fab04ce07f40b34611843a241a293c80f0356227c45e86df0c2220c442f818923e21e143f8882b1122096c2ee852711620bd444c8657022e47ec454482b901e227c45e86111062217c8f887850fe206ac123882b0bba46ec293889511621f5417a8898906320c444c880f117a184444f81ab01da224441587d5237622523eac2750fa920c60d581a92381184644f81ab0352184416582a1024a217a417c2690fa520ae29481ab0a2e08f4a1d47d7835646ea308c611113d171e36d87d6844b171c9878224904b06ac0d482a305421b0c9fb48139eea3be40f18f8e901f085c407474d912222e43a68898901f06ac407825b112e54b2407c813101e23e2409c5290356145c12388970c11203e21288328fef06ac137826d0d7605ae0b583168faf2a6c92947bf90da01e441c47b9833646123dac7b50f722264166886c8f730ad415b885e8f6b224447382bb10cd))) (q (q (ReplayFast.packedGroup 6 0x6ac28b85250a3e06a448c88bb0a2b08740e287bf049e3c12132c2b903f6159410c83090bca029c010801504ca171417180950a2a07d62f285ab014e0aac15c81c50c4245743df85870eae093c0fa45c58bca108c4b34265857216b436d85c50fc21d548ae81c504ca22522e2c6db057216b4012801d0042005421185bd0b1a2282132c2b90eaa171413292b886130c2415c85e5014e0aac0fd8219116a22643ac82d705b2217c45e818702321b6c43148518c3e1942184c1950bca0ae40fd80a704320c541848023127a24e42b2842312410c2615c81fb0432179405385170042149400a80950c42167c16c83088c4306ac0d48621049e090c73a88419e0a07a479446218b561efc31081e10fef07a47b746218b5606ac4288eae832b179405382b9035606a40ca827b04ee1fdc18a879d0c42178c12782431e0a07142c88767108239d403c886a8c43065413b827b0fee1e7405383150b560ae428b80210a4a06a400a87bf038a1d9c310890310d20b6404a859f189616ac0ca87bf04f609dc3fb80a7057206ac292879d038a216484d82d9233a240a42cc19504ee1e742d587bf0bca06ac06188511e56078c80148518b5609042c88e868f7f06ac0d48fa904823c622c8c0a7004200548844195832a179c3df88a8832b16ac3df85e5057207ec0d58fe7043208f40d58591233a029c15588b5112a217c370821d030e22643ac819505b222f22c8c62f035646742c847bf8b56029c01081a9002a1efc8848f388f7f0ae42d580a703f6086440a81c5062a145c0108525002a178c41a8841012a39dc30787bf05b2167a420c0a700460b8c49f48358b56205405381ab004200540f0824922123a9a40ac1ab03523e849348f068bcb029c15582b905f606ac0d488550b5a210442c86e10bca2144436883504de09b430986c302e60aa441c8659023e20b440a921090db179442888551082216437082b90b5a16ac05382ab03f600840d4801504ee185c94e8839043220b416b82d9012a4b7442e45e59082216417a88390b560ae40d581a9233a20d413b821d1fce3e847bd8f1b0bca07146898e1c90d30ae40fd80230431210642a85651081164605382e305ae16422d5c2b903f616ac10c823d014e009400a82e301e516ae11e85aa9083109420f88408c9721a43258411130521a6325885490cb0c7c86c92be90c719546d588a88eb3226417a88b08e9b07143ac921a8b2322f43a688948abf0ae40d48975127226d42c8807d038a3a8a2acc0492745133e2af85590a550dc6267837090c304bc33592a9086a0a9242dc0bb00510ed60c783b490af021c04687f8868714fc01d83d106fa0d0a429ce6906ea41da427c51f0aa6012c014484d80c25142425d2a9226648123e9c655098a1f4c3e2802690931554a6c44c98992011200bc017173d17be00b85ee908f005ca8a4623802e188a096c0170259048600b81209087005ca72461d802e187241fc01729a11d3e00b874e907b005c525483b802e4eaa41bc01727b520c600b9452905f005c9ca482b802e4ea2412c017254d208e00b91f4903f005c8914813802e45d2407c01722a5202600b91348ff3005c8694107802e041a014c017005114ae00b852a8fef06ac8ce89048f6b48348ac479d8ece225237fc9a112611b7ea5b89588cfb078c0f78e888c43029c481891505b2188233bce7103d23bca329c4c7220918862c6891a8c233de40f08e908c1f06a45fe419d831606722ecc18b22310c460c68310834b062c0d2432388920c8a2d7c5311655165e52e8c60817302e402545278a7a530a0aec20b02b9147632f94188a0714d43fc44d981fe460221bc6f12a2d0e5e29f952887130f3c28142898b620e5a0ffc01703f60ae48de419d8dba207a0cac4cf281905762be9102819302eca4140ab8dca507a054c2b911ce071444840a7833a032405382b905f614a428b85250a3e02ac21b876702ba065444f88b5112a16b4374926b0f061ddc0ff92b3024e22c432c92510fa6224430b80a883ff07fc0cac0ab014e0a2404880a702ba42fc055819501950a26064815d03520ae40ce81c51f7e3c240d58fa31eea1d9c05580c10a2e14942d08fc10a66384c0208fcf077e18444c5415d814e03240ae85170a4a06a427585a105120544763428982ba029c27581ff916a106445241fd823e496a0cec2b903f6067421b8218833b029c0ae8289035606a40ae91a10339032605381ab035205748d080ab071207f404880c9055e0672064c4370156029c0fe8091019107f60ff81a9014e057405581ab234210dc47d81fd09b110de10b80aa83ff029c0ae81ff01550e2605580a70712229404880ab014e05741c481ff11490e2620c88b4851302440ffc4eb17d64aca054c0a9117507f620c840f12d5067649c8419124903264a88419128902ae053815d24e209a2054c15d0356180412d40a78156029c0d581a902ba46843da85d922fa227a053c0ab10be062c0d581a902ba468444c8117014e0ae417d80a91df23c740ff81fd116a1b9c14488950fee1472054c0ab10be062c0d581a902ba468444c8117014e0ae40108389019202a40ce88b50b5a1bfc7c685270eb6081c05085971f2e22c40b78529004a22a421b8f8b08561e7c456459782ba145c292801509ca4f5c45285a10f3a3a2c7c783c91f11149e393818b0356) (ReplayFast.packedGroup 6 0x58429e826704e213dc07c8645033e1b1c35f817102f2467c3fa855d051e1a6c2cc82a50a5617f410d8d731a4a0c5c451428f82c20c2413884bf0d8e1afc14786a686130c24145430d95ee121c57e430982c20e0417ac54525790a3e12c8161033e12fc29e864d0c1a14841f5935307c10a2e0bf81710225099e07c828b09ee103ca1b416184e212fc36386bf09f213dc27d86a1051e536c9b4801f0866099c0b08dd9088236ea0b0c44302c109c607c82f504e24c7217ac4c109ee13542698b06851f03e413382f505160fbc14784c109aa13dc2058ae085170a2c265830885eb374422182f4861313dc27d84d515e50a3e1478443087611046e38ddf06f636ea17ad2131b910a3e1478449089a484c6e98dbf06f636b2147cdd922a2371a145c4f709f61304579427181f213dc26d8d5084cf099c26382f484cf03e427d8afb081e2bc210dc0f909ee2f7c2638aa881f3086c26080f9051d086e17a84c509f6086c655840f1981086e145814f05ea0b8c909818302e2086c0cf84bf07c6352427e826684374c6c06586d10306084410c40f9a4260a2c0a780f9033e12fc138843b088611041848d49043636ea184cd0b1bbe1a6c6ee81ef1a6d09c6909828b029e03e468482711ba611246ec869b1bae07bc6994271a426067c25f8d491b5a11346ec821b8d360faa0b0c44d1b5903e607c84c109ee13ec5b8840f170503e627b8b77098a2df414582ab05c62d3427c8b7505ca2c8437582dd167e19640c88161166205fc3668271043603e2145c28b097e05e40cf92b309f60c2426084c51956104453a430989ee13ec184841126a90c2653784d314fd0a3e27b84fb05ea134c665840f19610a2e25f817102f2067c0ab92b307461b1c35f84fb0d4e0f5c1ee84fd274e2eac147828b1b5236bc6948d9906fe36046d2824b07de03b45ea428b833e0e8c25f817102f21b1c35f81570d4e0f74959921307ae13f427d93a717560a3c22082f504ce1274145837f1b3636146de8ce90a72092c021880501da10945f042f589ee13ec9968ca4851f484c6d68dd31a6614e401b833706fe1e6c6df923d19d9058630c8275043a0584186428b9a5e127469942698e5a4842133cdcb093a374a0cfc19f09ee13ec133840f191613046444267833e13dc64d84c1192909961328aef098a2ba2132c4c709b63272130cbcd081e2f22100c20109aa311a100cae909822b9a0e3c5210a2616820cfc19f074e071a0cfd0f9033d071e0e383b91b51071e0e383c12316341a0fac5c10b8636b49668d76838f0efc1d38dce833f13dc27d914125ce067c6db83cb1a09067e1e283c71a1d06562458ac882d717ac270867a82cf1b2c35e85b50b6202a432841658c32500a08ec49f291a09c435c816a82371b743fd40f59de207847ec40c58b32166c30e40a98c0617ec29540258a7200dc22285f4802b04bc3358d4d054a278488d9204801b06540068833014e0594012885c801b05940ca864b05720bec05381ab004206a400a80a3001a224447f80c511d60b6417180a911ce219c04a8117030e01e41328e9302ce3a5407a826104da2392062c0c50dd223e2062c3051122029c15594cf0f161e0c3938777018a219c173807905ea4e1447a40c591220ae405382dd11ce4a0c47a920b083623b2006c0a7001a00961708268801b0594053800d031a061c4ab82df111500360b282b903f6029c006893f05aa0862006c165117a065415c80a30c96029c0e281c7022a045c08e811f0236222c4d682df12ae003438d85a70eaa1e2410286b117ad003605382df12ae0ae40e2882701460aac0cf926b0f061e143aa87510402009493380c503e600bc020800c804b14a4012801500e601f44bc838b17c6139c0fa94d4838f0ae40e280a304ca0ae417d81ab02ce03d40e3826d1235071e0d481c704c2099c7b942658572071405382ab0eb61df4131c2050d6a48420e3c0a705560ae417d81ab03520a2c7b8877d02ce098c7d04165838e0ae40fd8219051e211442a882d0b1a1b6c15c85ad032a20cc05382ab05aa0b7c41c826502c90a3e42a882d0b1a1b6c15c85ad032a20cc05382ab03f6086416a82df107220a42718164838f06540538269038e0b7c21288f8838f071c0ca80a704ca0c2416a82b9051e1094443893900f2486c5e291d4861319b405388f911220bbc43386db0b1a0bd41b888f484cb008400a80950cda192c28b8525097e13741c5859f07cd07d625b91632305071e20d866d032a029c15582b911da229413482d505be071c49288750cae045c5dd41c7832a23e428b85250b3a0ae40fd80a7116a2f1c10c82d50abd0036006873b287d06e673b8ebd04923a9a0cac19503ea16ac0538269062a099401182e30372164426f41b98b22145c292859f0b5607d440a8195057206ac0cf8309112a226441088bd043a071c2ef85e91e363a9c7bd8fe503721cc493144df835606a47f38f39112a087444c4309906a183a132c23d09bd097632f93de832b09740fa81950b560ae429481ab0a2e149428f81a90fae22ec40a826f04da0714361817305521f520fac1950bca192c05382ab057214a40d585170042149428f81a9002a099412e91bb04de09b44d886c302e60aa43ea88bb03fa07d44d58bc717c60252132c1950b560ae40d581a90612171413288b50a2a24522e2c2b90a52)) (q (ReplayFast.packedGroup 6 0x107c5ec44b389661bd2358c6b10e163b640f08fca8e17078c0f78e9a8deb15fc1d046e9908e12ea36ac1ed0da307ac77446cd825a0e4c03846c78de2194235fc12b00511ac673e8f5703d23c3234ecf151d0607a47b5467b9786103c5df467589b61314570447388e6493232cc53b161d192e41280ca8c430c040808184840716b410140e39a9a038a30cc0e701de07fa1cac3950cce547c201411d844e0b5408e460fa32615e41f2426589c20992301c53927e917d60ff82108797090c1e545f3a33a043421a45e9870e17960a181848bbf48c42e684910c19175630f84950ca1171633082d90d4916ae03581848b4f195c15f8aac873b0e741cd857f097115662a088930b3d009601285588b3b009442443f1804a0fc22b6c0251a05157e0128d5a8a9b00943d54545804a438a28fc0250e95145601295248a130094a1244fb804a53ea27cc025273913de01294d689bf009441f44dd804a518224fc0250ba9121601294f2870f00949d84371804a4e7a1afc02527590cc60129226851f009440f40dd804a0372145c02511f90a0e0128816850300944074271804a43a2069c02501a5099e01286d4830b00940c242658db250720fac1170cae2f3a0d3c189056248ec8d741a18c3a19420bfcf2504be3bfa0bcc3ff249d020e012855906bd000e0058003010505c6949826482c314241c340f9890a32e2068c54d0fa100961458161004a03441408d4919c203e4667828f19d20e9498440f9804a352467080f902c203441409309161a0e8c1d884df264633a207cc02501f206840b0869d19ba03442a28cf303da13e40b8849902f20e0467080370f6a2ac20b8c62f02c20094068921319da19346a48cf719c2137c2e084dc82c305fc0b881131a920094133827119c90096012836505160584068802f050213e424c862f04ce484c6a483710a6e06cc39c87df034e17cc0fa82711b4907d61b59358834f07d42e0836b1b7d009607c81a109ee069c27684ef253e058406882830a3e0a0406884f7034e03e40d084ed0cda00941408539255e484c6aa428385160584068802f050236ec29b81b30e761c3c14141a781a20a041d19309034e00bc0b08dbb0a6e06cc39d870f05160a0e13391171b49069e145816101a20a0407c81a10ec60f641e6849f0abe03440bc802f050214dc0d9873b0e1e4ac495791171abe33fc10f8dbc804b1704012416181a20a0407c81a109ee14540b081a7050636bc98483a309de4d040a88ddd0876342a0d3c4f701f206842a281a709da19b4277859d01a214540b0869d09f6193407692430a420e6476e83308a8b03e40d084f70d32193427880ed0c15069e1d180d10a2a058407c81a10d3a13dc0d3828f02a213c43368331a2aa00bc14086cd04ce19348268365261236646db8da91b4a15b40f683ef00861c2c88b41a78746034428a816101f2068434e915505021b34133853d0c9a41343fa83e506ca4c6c9848d691b3236dc68287471aed058607c81a1265200f498392f301aa0a046ee8dcb043e342a068c17f02e2044c068862f19a60a042a282670c9a35246958d431a520584222836b0e5d034666980f903421b3427b82671a560c740218545242635248268d2906ca16ac6a1853d0fea34740d380d10b4e14c469f869906624b522d3c03101f206842d38cfb0b3a4cac1d18d3f28ce0cdc06087910dea015ca8245ab80620a0407c81a109ee111429a826b0b4e1e5c67d87df02a24bfc87845a781860ef4402459d81f2068427b935a851f03e40d084f709f64cba141c365051e0a0c6e044dd806e13722c8c48717b9157e6e88d11043e37922a2d2131a65147e1408d631b76060e29c92ae82f3348466c802f030605fc27c817102f214546c5851f09320d946a48d8104ce360c88b82810e121cd43ba451fa426362401782810c5e19341338d491b2a360c6c085c106d6497a28ac17f02e21d0a271c55d0a55137e67b8ced088a338226ec28119c243cc67b449f89f213ec9b0837b0a1e4c3224ec02f25421e4c190443b83de0f2455b43b3887a0ddc5b74321805e4c62140c321093a36541408d7d04a23482140c321047a1b3421d8d7102fe09cc919828105160c8424f8d65087635c424e8d9501ae13dc27c912d1b1208f407c81a11a92443496b8d811b220ecc680449f864210ec6b8823d02fe1b34148827324651276190843b1ae205fc3668273219510ee190843b048a348221dc43b0642348412480f903421a741908d9488770c846be43b3888a0eca1b8ccf71b760dac6e34321864234541b88321049e358a1b8c6cd02fe09cc21d43218d9a05fc13981a3047a03e40d084f7242610ec1b8828b04ce352424e824f049637646bd8dc71b76368419080d72466153429c8153221a08dc14884f109de37942df8d6d0cda0e8c2b781e32215127621d837101f20684909823d1a66350c68e8d29049a035c91984451a4a4b5c1408291221a33ec68c83b31a7d10ee07c81a121961a746b98d1d047e349221cc25f145d0c7e0f1831e8797097c33a4371848609046a1436d8aa60d8a141c36d06de33ba112c28304490c2621c83a0851f13e427d951084e30d9c1b78ce084cf13e427d837f2a21086e29b824923ed05862e085c31a664b3468e40f982c205fc0b880f90c9a044a07cc17f02e203e4089419f8eea14e490693f481f3) (ReplayFast.packedGroup 6 0x25ce88792ec92e310944ec496f888242924b6ca5f084a32524b5d04125163d02159cac515fe0acc56949698a26167a4b3d07525163d924b2cc0907c51f5e4e787d7057e28e24b0caf50822273a4afc82f080125762a0868d0ada16824adc105103d256627094168383120c0e0416b85a205aa4abc16d22c106fe0f081be89bf064c26f491392262a2a37dc3670df5244e1608912863f14cc18f42a38cca0a8a40ec18b10390e562d883948b8b1bbc2e241958dc60652197c3d5065d02e607f80b8853f175c14f495385ae4b0a3b2c2c723d90be617c87648cff1b6433f46af856e1aba4a8d017074a40924a7cfd121163e642b89098928f3adc1d590248fab0e8c3ea4221844241dc1de8ee892070eec1d290289113240c4444945a31212f249dc26d04e606ac31448fd91fa24ec1e08eb29283005c328493f81be0612151c22d0545209605388248257007c0959346927b38a41e48e34927723f480c491f8a421604462826681f3122424780f89113247c8b9888892732d745a48279165924de0818935892a044a499c36f2021189e313826686372d1c18d419d857e067204ec03901da02721cdc06d0735021e043808d005124be242924280a70ac4029492d8cbe099a353c6c50d4d24965af82cb151d0c2e372830a91171b0c4454923924624942408b809247248c5bd46b78d6e0bc2495c36f1e9124a6a8188a2924f4aa421a8884924b122c491c48716e9248661082bb15a5247e8b98ed286a70d4c1aa8844923b078470941e59d06079478a491b83d6077c7504919a0123ccc0f58eb6922f0aec5524915855e0b1c561484d909a1f8214fc29f01be08ea489c2af058e2a8a488ceb11e5a07847d5490f9f7e3b140f08f42921719ac6434909a8e2242474f81df1d0124260f281eb1e25241e26d8ade920b1b748ab490387820e9c1dc8ecc84032be410049018dca2e3a1b1c01906c521364268bea8a0b136c28244fb89f62f0429548ff9fa2529c77348fd87720ef475c48fb80e2048409582ec91f30bfc0c248e791ce381a47bc039070d0136017804c90eb053c43a82f08ceb19d463a8ae491eb130458348f38092040c1b148d791ae3c0246ec8dd03c607b47ba48e791ce3862478cfab1e5a078c80646118c223c02213c375084d23be4778df703ce37f2477c1e303da384a476c23d0c1521d612988748a973b1c2a581e503d63c5a36ace810daa3b0a475c50f0a36181a474c37523b1239e0ef8e4491cb39bc2228e6491c7093c58648e191c20dd41bc8fc491c338541b98e1691bf42a47e946fb874a15c62b886fa91bb3bcc0f38ef88df701741f786fb2689236e127898a91b33ecc0ef900c91af3de40ef8f8e918716040eb48c19182230c55f82bd15b51b4682986d11ecd23566f58dfb03de38d2469c1eb1d7523460f681ef1d61233e0f7901a919b3b041db90c2919738140f78df0919352bc46481e92979232673b81e31d29231e81991d31e6522fe081862c810721e445f82ff0b3a22fc14b80828587230416148c58aa218b2461c2af05922b2a460c2c705a60aec61548bf83ae075428c944a917b175c12d48bb87020f8a45cc4dd26c522de2bb90dc916718a413748b1807a534a457c06b27a922b62378266915701ac0ed48a98a76221a2c1c58307c1229e7118ff506d63fc2433c5350a724ed47b742a98552199443348a381de20c2450c27b04ea2af244fcad9154a09dc559489d8af24ce49b8861d0d2a194244dc53b29de49ec34a868909ed213601c884c826b04d426d84c51609226636586bd0ca1225633286690bdd224640a8e34911f154c5e0488d8d9e05f423d488b8b0a188a429c85306f20dcc72848219042147a444c3a51db5221e2b6859e90f3160443c48858cd64f62441c54119aa167a440c4dd013921f62cd85990c5121ee29285170b3d21e614c81d690ef127c8c1487585520bb2438c38f21b921be03c8aaa804b00941b04855803e02fa345c68b10a921b6176810505cd21ae94d8c5c8ef315d4332852a8c4f1de4313852a90d3291453982791449029617c80a50ec9219e334852a90c7066c1c3485f83b620ce28c883290bb103c532485981ba460a42ac69704cd212e9429316909313d467883e48c5318a4312852a908b211c41fc12d097520e60ed8521047520d689f88348aff15fc13348358836299a419c5210c5920b63168266905315e429548278d3e0bc2410c2970309207e344869504cd205e40b8e3b06ce38e240bc36f06ea40ea40ac3752035203e082943288e7012423947fb9c220dd47d645a595ae0aec613407f8b4a196c295407d80fe01f44e247e1821e04440c247d7939e28e40ce8a828fab0d1476e47d180c6114c0ea47bf80c202523dac7890b3d0a1614284ee8f57180437686a2884f14c41dd84270f811d8e3d5876315991eae16482c715c91e4e3c982c9058e2bfa3c9cc5505a62b4a194c32917c1160e031858322ee212c1d047898c3a0a023c1c68d09091d8e1698c428eb750f4415409989ba0262359c1210309128e06b802888bf1f243e287b70f7a117422f86b302be128a3acc4810fce4914a4f47579442296413c8a3e8e971d0458b8b1b0e8f09e43a2474393b6276413c89ea8e63041414044779a5a498a083c10708ed1cbe2bc94068e5b00cc58c471b8c3e508a385c331046d19ee33d840b0cf6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfea5ffd0dd07fa16d41b04bb797ee1fce3f98bc2976b216c5d0c82f21b928369d08a0c89932ea45db8ba109922ed24cad149024e2652411c823217e012a083c0d9020d2ff620c841b15052fe642d8400826b107c09a4bf7883e108450c4bf185fe08ca5f7c12d16d121c6014885b10e12f762ab92349487290c5244bdba5de06ba5d2c61717492f66226819e963f2c7c0044bd78c4648a25eac88f29c253ba5e9c48717d12f3e340868d09ed2cf659e8028979310942088c30978f26fc2128aaa941b283420c90b89047029c4114bc58dc618ea5e0c0c300a92efe4d7904e90ab20641c3885501e512a624f84a8977b325c2438c909323264420c8d3097771a345d9c57f0c1926568c491490a361ba241ac835132911e68b686cf08f12e8e0348c02954f2a9c5d1948115c92e8e16882b7185d290e207842514852e7e20c8c5e972324fc2f18a68971f1b8c36e86e71999216e05b885a941b4e8485d8c6681031af4040421b8e1a14dc0da92c10435056e35d815a9393103c4e448ada31a3d923f9c425141909ae7ae84451ed1053613585350fe5051e0a68147030912a68c784a9115a0c8a223c44717212dee40486a496eb175c946496f92de2dec5ba4323893e462218cc31906452dd6a7c8f5492df3db4a7b8f50889351a472584431ca50c6618c8449089a2dd2224c31912de41e2223cb8f088e11248234b8fa0aa11348204479820611e421ec6bb171d0c8e6c7832320fa10f48534b91a0a241642259042971f1b0c36586269047055c091882281f303e46394b8181c251aa5bdc44d08823d8a47cc8f9046d2dd6221906c81c7038c9724985930a165620c8b908133052c04c4337866e16525b9c2bb05a630ba5b8c23f0496346a5b4c84709792d3e5b48b4f04f609d460b4b69969e301413b8c52959f0394075814703fe1f8248ac915183e2b3a5b1c0192685242e09795390456242a5a7c745176609e45d14b4790121a8a5a0cc1904ea316259fcc0b187609e46344b3d8ff2012a59dc62923e5293e9588632838330ec6318a4f18d231940e08bbc96630bb412988849657135499f45ab80ce16aa58fc37506ce338a58cc61904212996004930900010a2e1458a64962f004c9e6492b962e24ac6ff4b1786ce0dd47004b078126022c3fc4b05821e2bfe26e8bb0924b035c27c4763910a2784902436385120d8a03ec763124901ee03e807a95ef2bdc22283671ca92bd671b83772039224644893e103de2bd475942c385860c6a57ecd1f048a35ba57cd0dd0dfa02ec1b04a8f951e0afc59d48e791de239a57bc3671cb5009e0c78026917b22f45664af586ea37aa579c251203924f649e8dea95e3097498b439f80d20e7a577c0cd06ea025a19bd101066d23c601880371bf523665a7901a8f4f1e9c46c88f095d314c49af915895cf05cc570c175009529e65a0902c94db29e45364adb9e3e090c7aa4ad995b2093c1218df895b338941208e0895a73f74797824920392b36970825a95971044565848b090232b253cc48b090229e2565cca90822121c65145918e8a122c2c84903920652e480d4ac3a02e2adc799496984b24592357c9df16ca2a445b38b63163e2cf40c386ae88e311c442c48f5807a0e1a239c96911e9100e2398402957b066c3a74857829e029c42b4283835200e403192e30ff20a0a55cc31510f2099a55ac355009500962a980248f471e8c6a34ab384a64b2a0f4cf111cfe07a47b04ab183a608422c8c5910e892ab62dc8d6b017a49fa554d1a710392a8e1af852a953b053c04d4a9b8c5209ca545d26d121129fe6689429042129be0f78ed094cf16e45334a2f83de42aa46fca2f11be07b40f18fbc94d7078c7e24a2f945e3d9a533c0bd04212996910852a94c34af41f24a0f83a2283a52ec2670b3a18b2525c22d22ed1fde74387f71e31013e018804e91b3079c0f68f0691a715f42c08270913b06a444e48d1a01e112c80247a791b23cda179c2f30f4e234c79b45f782ea08422f8c0db04750d4e1a9918e85e71e9c46882f28a0f17dc28385f0935b0e144d64a458416516a517cf1303ce3d02512c6490c862892160c2c1232d289614084852a65284603c9384936b38cc3378e3492d333f47a0824d1ed123d6799900904a240d23d3ceb11e5a07bc80646fd905e0fea37ac4d509a623d2256c3eb07ca12b437a46d58a4225a2159ca1105661e9c62a46d18da226d436a4307860e1bf2508cc3505651bf637e907b07863b4a507c1ff098526de1058330927f24fc207842514d526d60f891e08a9739cc2a549b193623d524d9c43f1d9d26c67a7843f1e9926be225843f207d26b608c84a093570d3c1c6852a935304b425e493f9506104465a4405880a2dca06dc0db127d169655c85a52941269e2a0856d0d02167a4d2d4790b9e23e606f80db11f208d24d0c57b073d267e00b84f092e725cc9dc492d8dde24b22bfd43d090915ee2bd857e933b2bec21289ca9337129c2194995a27e29842088c8c9323105454e498fa7ca10942078a10931b10145ec498997a6103c5f049878502207c053497992f2278a4c2cbcd084a283a27dd1e309f525fe4bf89e0924b24945a449838dda1a92307c5190a2214843074981815222624bfd285068925f626a84d315c925ee30086a8864f0c9c5b44979884a2de24bbc40112eb1b2c36285db105d) (ReplayFast.packedGroup 6 0x13c4518529014e1d9ca3e8259118a2f4c04fc09f07d60c1c452404f833215742b18493092e0d948a680cb015e45fc6a480b1015a028489e8beb009e48c46bf860b0a461fd4290857f11661adc347854b07d60c1c1ce84b705f1013e0cc80cb016202b4a52914d17d611fc0608c63035610d45fc809f080a0f9402784e507221bcc54d8b60809f066406580ad229a013c1d0868b8a424cf204fc8c9012e1ac46328043149e4f12027c4bf0332032c05880ad229a44f45f5847f018213bc27883a307ca263404f82ab0d16184c0278c65232e313c56894851635319604b80cd10ce0152027c0c1009e50b25fcc3eb060e0e7425b820108b2311413084ad84f62fe2184c2170cf6193c3268199229a032c0578d49016202b489e8beb08fe30845b088a328fa1514256830896c3318c06b8b61046d318e63186b70a96091c543467b8332032c05780ad229a2fac86694cd042e228c6109243158219ea568c18b15a2103c56b4c4f989e103c62e467b8d6e19ea543c91716422a1c8d98b1a8cf7091c33d4c638d6e0a823adc53b042a156c3ad87b498c3361c6c9440d98c632242068c9498a71a5c8e746bf821e06a406987e10d7e147a621c1f11bf9308608694e70931305e42c943d10ed013e04b80cd0d622a34021804e97e3197c6594be5814e20244c14bd38d162cc4278483980d6036c14e88389777182c2a0914f177512767a18f8d208612747214bd1a58e0c92047c089011e1fe25b9c3c50a192a863a2827915412d7e13a827b18352b965e9874490d7465c43547478e8e2e9a499ce5103c6385219ac9331c51013e0188335009d2b0686693d0951f2a3c5b98ae5057a2b02547ca8f16bd2d86a1e870a9673075c28c92f4951b025c066836b0d610e6e257839a856f2ce415b8a8c8437092410d4805900a37f255fc21114ce51ba466c8cd20950c268a6841481c3038418449a78d861ae44d344b1957e245a184c06d09620c224c6c3e5095a2784153426184c210644c641df9fa241447fd90ab1eca42842b781de88174c4c636841f081632ba202cb6108321012416d43324f620b2513c617144d2b8625e8ae113512f2e0f18ea496d7078c7db4a91877637ca17cc2f9152123be4778e5096cf4c248c4896e96cb4bf4316895c965f4bf40e394290c5a207a521ca43084a4f4a385cbf10e15026604d803901310be65978b6716d60be45b24a5d893e29725b8c0ed09e92d165348afd927e178442e4071a2d2255c0384af3a03a09247ee4a4b94961d12558c8eb25d62da2525c4871429135e12d881889a313445e584d317a1134626884d717c90db61b68382849b305c610824d04963db24c8c24b15e5089699e824683bf077c1124415882a26424a2cb7115f902ee05d924a925b0b5c911491f85fa24b205ac0b51561242e16c8b44841f15f410744b380da12ca251c1ab094520a60d4882891f7006447d488b908e2512431c6cb111517a62be891e848b00e42f44225848a08922e9c37523550c0e17e886281270c0c145890b05fa084c0cd87b924ea0c5c36a86b90d7a2c1400680ed01264a3407282390ba5242e181828b07be003410c853b06fe272405c890b162e464401c85f492172c1c26f430387020c0a416c6d5051a1bcc41646f58dea354a181c28b0606066c8c28c2f0606066c8c286d5062e1aec249828b07a647cc52584f11886242c5664c438daa2b3c36a800d0a760dfc37e898e959f08f46214a4b8daa1af4145800d01da03ac07293d10ba721c4634430386060a2c1f18577043200342e9853b06fe314c4e49285131e096c5258b188ba70c0c14583e30aee086411e85d306fe426c9428c65048e4c5c93e829d2236439a2e9c00d020247cc13685d318a50c0e145849304320f4c1ff8acf0606003429d855d18c2166434984e50a562cec633820b0662096c634c247131d319e1ff830318ce186414387e1022a246c42e896114d23a748d44c67931e3196123911b123621745348e9d0bce311c7644c618a760c0c36a909b0de613c4a1993390ada084446281750be62da2567c21906062b3a62cc24f200908be37e83fd045e216a42ed36b084a217262ad2170b8a4ce2629c53b09c5312e2dc887186a221c24cac9950a264622623cfc303c23d1a621d3d1048d2fe681390211f6215c47c2435186a22fe248dd40119bd243e1f1837b07f5079648d81e5121d2b161578ac493930204a19496192c210944e489609877510c6fe41218242055a55fc2cd12260ad455f4c3584e605ec1084c31948a099a617c3e3185715dc84d4b4b81ae2d2a5bacfef20392d2e9e88b7504650a2e14581c701ce03bc006912b0a762ed441a4915922a2d2a5d4c44b281d29fe2bc9439242d0c9e193841b083227a2515d48b14550a2e4c285a30f72071c2d18247267a035c9e8853b19a20a2c8bd86bb02e609ca06fc237046a037c8bd428b99a250a497e81c7001a08e4145817514fd245e4898ba9122e2c6a613ceb3161a39da107c20f2825309610682189237246c4874a7f94fe0862610cf43049e41625a0c4811681307e08480c89833063ca0d4c17a17a402a3bcc779054d11262248e4e981738dc71484451c5d25564aa8119022e09e46124c059076044a151c0db046508ae151822b1769270e9f789c3147a0ac44e945f78bee4882601c1810da643721a7c34f0b6a)) (q (ReplayFast.packedGroup 6 0x526c9c9810509e605c406580b0813b06640048113294a255c47b84d9051e040489b916904b6101c04e808f0a5218b42058319126204e2205c3d517a64e4c08284f0813b4f5c04e82a910da540a203c1990012044ca52913709b245248c488850a5221b44944405a94a023c8e3439987d60e621cecb3313650d6e8a48c1718a61bca19acba913610b062ce836085674334921429f8082389a14dd07f1cde0dac849423b925608ec1278ad904820dd47f9423b943e0cd412483671fbd05be39590f6818f502c5c48b26809f13542698a988013013c00480c7092a124c0b740c78332013c063800925c623dc3f0884d021e0854969927526ae101c4f08821025e144411d84970f564d44a47423b8932013c00492e3018e0664087828f06fe51ca115d3570fa2148447c417785ea096a0b7c1ad02dd04d63c9813482df08549ab413596fa2d345bb8d61152502b62068c3f181a31e413c89028013013c05680392952043c29d82c1018e01cc0cc80c1026a08f4073880f21ba05dca26888122fe05bc0048001163e14e49578cd719c61bec6734177847a085416080c700e60e8c044884f02ee125424b82f906b62c7c5324177847a14ec2b3836509260dfc5329473114614a4053876710f623144ad4135807252a4160807311ee1ea440c87ef02de00243f6800118060e8c8bf8b1f261247644a28cda815b085c0cc804f018e0b040568495092e193409a823d0612043c01c807308fe05dc11592c7073a00e404484a311461b7c12d894310e652b41558c75232d08ae0bb80ad092e30842ad8561042a066402780c7058212543268135047a0c24323862f021e00e403980c1007e0074a26947307465444532939b0e6201f411d825b086a0a7c2a2894d105e0f8411585bf09e2126c14d8805080905de0568497092a043c027803905820664159944d02ee2202159c199009e031c16080ad092a125c3268135047a0c24087803900e603041d18089081600fca3982b32a221b4c00480011806433c0cf804d07aa4524224440b847a0c2406084a311464b1c294892b2312102c026804100860dd47c9440b847a102c57b819e881738a47288e0f1c2a38840f1825f0f390ace02780c70fc20e8c05684971842156c2b0821503320b0424a864d026a08f4323862f021e00e4060803f003a51cc39895110476096c21a829f0a8a253441783e1045616fc278849b053610141ba8dfd1c12380c22282b2880b0c2479d8f551ea63c2c7a588c10ce2219214dc309009a0a6c473819f0eea1ccc86d88e5080a386c95f8e60880b2f6c22286711c7d0a6e18488ef1ca238e4729867117b508ee59882ed09e20a6c1f0894d0a8904d601c88f70606206409a8177a58e2c7a056c217021e013c16080c700e6066406080ad06ca0dfc11d853d0fea51cc0bb823d04b2029c451806509ba05bc004800114ca14e49578e5e82ef01cc47b87ef02ee05bc004800107461adc55b91d911cd08ee0568365021e013c01c82c1018e01cc0cc8309026a08f411d839d910202740b78009000201949578e5f14c908ee0cc804f018e0b040568365026a0dfc044823b0ece20dc451423b809e0b040568365021e0dfc249847f0332031c09a80e70072022442783a3047a0c2403980c1042a2994a3988a30a4a14a40539189118a04e411d8bd307aa51d42dd423b96ce25bc2248c231316010c7c94139814e0aac4cb894b121a18fc27f9196826b00e403988f70f521fbc180817705fe002400083a30d6e49f498440ad821e013c01c80c709324334056853d1afe159c073952b109e022420a40ad98425334087804f018e066409a80ad28e6228c04494632a061052056c199009e031c6108135021e00e4056944d110202748bf86d32a0502b624c846b08ca154c0cc804f018e308409a80e705820854a6690cd035a01cc23f808911460d642dd80ad04a619cc11d87e11a9a045468683e1097e31c461e8add031204e439087c7081502b61d1823d0332096c15580ad0f3e1b0417f86c900120004176819f04ba1a8463084bf18e230f456e86e312aa18c2056c25b022a05dc5e983e11a1a12cc0568b30826b00e4160807308fe23dc3d4871d10321fbc36781770d821b4c17f86c90012000435b83a3209a49f448b86a3261245fc867841f026a21aa184c86722950b061c094de84c318042cd8be481972e7c48a40b1a0ae410c721903d0a620152057cd4d121613c2056c2ab0d421b5c61e8add03125194187404f8332032c05880af015a453489e8beb08fe352402781a92826083c4f0926d1146146428885210b020f942a281ad042e124c445820104c210141608c44809f44f40cc914d019602c402782f90cf6124c29d80af015a085c2ae8309101e228c29480a70ece21ec462881e8613124c29d8199229a032c057917f1a9202c4056913d17d611fc5dd8309104e029c1c8839d1746071c44584ee873b209c05383d3073a222c28e86d4873b209c05384bf09e2166459d927d1312132448b91968723029c3bc430989260d941848ba3038e168c622826117e2222410084ad08b10c2623f84930a7622ec2168577124e167c17390e7086a17cc1238989150e245c0f2891109aa2a8455242f98a76191c327856d110e156c050c5bb130d013e10b83090926125c1b28199229a032c057917f1a9202c4056913d0182) (ReplayFast.packedGroup 6 0x1a54346800105151b5e97e8565293615d429d9429038e099c31686d7227212ca36bc53b28523344369c95704211b3e0e282bb24b116ee36d85ba8d93166c4048626809f0cd402784db16f91b062128c40824f049c1c583e10dd20f9ca98951a8d7f15042cf46b190ba134c49f405b80b600b4061816116a51a9e29f90ee8cf709041dc4655802201945f7434b8caa13144824161a1b61bdc02183ef02c20d2a1aeca6706ba2afa136d07b1cd60dac8474109821209b2339c67316ea40da339c673205e111480c46739fde110c80a4597954e19d4828445386ee14c46a541c98ade015c0e44281a45a09ac140440780024b3a1ccc0d925ad0bfe2a08bce854314ec93d817d0acd04ae36986bd0d9622a2033c067080d01a6229922f032601a407583a105fe03b4000800d12ae431c89b82a1124e0b5c0a788fb112a15942598a6702564b4429086d50731114e0c9806901d60e8417f8063039e24b425943a1800200343a742ff81da01a40a9889729ce0a8425980eb0326000400681cf0e9d0a860928b4b0541083e1fd820f07f901a60348001092e04940c982ff092a00941d092850b2d0e863278023096505f63278647115101a624b812505fe000400680e501d61f840ff885b0742139c0a8817d092e1254075812505fe1f8407281ff0002003442d806901da4704a738b4a82fb043c0c9931702fa16ac936851114c10e8624b849501d6049417f87e101ca07fc000800d10b601a4076819322f2114ca738b4b27a214840be4069829e054ca6a806913c2249c1d0842d0a224af2338c00113c51976660842514e9192e10594b0853f0a7c7bf46459c6e092470e46318c6207bc0f68e8a8c633e3c0f58e90894b163437082bd0cae12922ddc5ad0b1a25222afc52b102602d22abc6f11f69117e240842b0982117c8dc447582a2132221ec43d08e901fe2ba807e8aab007c00881cf0be9148e29e9304877300041dc85231fed14a61de80c311d10ee67be8e2500823cac017836f07723fcc29f852900a21c1c38486f70e6a4d147fc94c72166400c9318eae8a530ee47f9853f1c4a0dbc795802f1efa030c75793190e0e1bdc9a290b31ff10ee6712836f1efa010479585390771148e7be8e2500823cac2918ff30a720dd41dcc3b91a95148e29f837d25790ee61dc83a5077a40047fc832f1d5d13fe1bb931889bb010c1b592648993044426444d98002039458b44c980022c1225bc717222512ce00082188583189c16044b18a7a193424d87dc895b029c376855b0ac22d1a24ec6bb21c1126e3478683090a2a8a238c3bb15d111be372863888d73cc41d78f36833301040cc44599eee078c7ca444988261a820fecb2114262e2c5ef8be103fa2eb2209c65d0cb617ba206c6cb0da602044ae826a881700cc97b9334880f26e41078266880b3ad410c440382f6100a082c10523ad0e760cf9074872f11c40c24371a3060c621adc11923450cd600089bb084a2a5218dca8b0da10c0679788cf1d650be65948f9485ef26e461842b786ce4a2a159c6ed018a16644a0422b845642d2135c6bd0d4d08ae115941520ed09a617b80a304d108ae1e383c51dd1088e29d878929dd06660178d4482e306a43fc817082fb043c07580e5032606a40b8801900ce137c35f417183b607640ff855e828f2d6c21289dc8273112c586413598ee31ac2098a52820b088c1ce8ed681fb373461d81eb123902c62c081d881230a8c47c81250cca08ac153408f87ba0f6c354408d87ba4fc2043c5551299013648984b1056e245a01fd2f116a9002623785570ba218b2000c00901ca03b4046817d0162029c000808f010e51cc962837f013d000605880a700120394076808d02fa1b2417f86c106020bf4060808f00e6024497192d7010e1a9401f94730b460e5c184800124fa013466d88e7063502c60468009029e44f204fc64d0565023e89e808d8012066404f808d01da023a04fc0090332030410a80ed01d60394a52914d17d6192c08980b106e245fc0d485291a9235fc07e94cd05f20fac183809f151a229207ec199294a044c00480ed01ca03ac32585291afe35248a6821528fa1d9c053851717d60dc48bf80b1042e03041b285650926231404f881f1059027e0d4809e81972d3c2c8848b1681023e072808e8163054c4128146815b1af436286a2811f215c12290fd1049002600492c5042a023a04ec33504d626c2047c09d25a20274004819909b2044c4ab9137294a00e405681ab011e128a056c0090332044c07e94a5216e136489b8957015a096405388a3011f023c0328bff082902b60048199022603f4a5290b709b244dc5e892c704b602b444c80b30dbe00240cc913709b24b1c0598113294a023c20a40ad80120664089821701fa529485b84d9226e2f440808957299a433444d88a3011e21640328bff015a29e4851893927e6163c59f409d801206641b284d90226255c8b4913701fa529410b828f0ac6159404e837d23924edc8778405074651d4053835b096e191437f894e813b06640048113294a01cc2ae81010072255c47b8217226e13641b2838311e602740d58253086a432c251808f00ca540c9c9810509e60c640b8813509390276004855d0332044c1c188f312ae529447b85650ac645a410b913709b20d94060809d04b248c405384531146023c03295030512))) (q (q (ReplayFast.packedGroup 6 0xc401b8de6896f0dfc2914007818614cc99a87ff0e76001c25b491d9a920bd43284913801a1122486c6ed05022142131c117038a098a35ac6b5040924160cd893691bb2bac0008425138d235e5de848b09023262306c435021a446a302cfd71dde07847b645818b0217ba2b6cdf31bce07b46f6447b880205ec23d446b88d63cba27cc36f008512c63268527035a4334258433b8a6a0cea0abc91309f2007c0ab80da89d3440418f442d91ba235a202d075156e3d9212ac5cf04aa1832122c98f14d209ec521415784120752091d333024a48bc09186050a22064c8df86211349048e14087f480971a04346840504ce1504a14869b014e064c076881300960834583824480971a04346840504ce204c2dc869b0002064c27486990a8250a42b680a70502432485f9291120a048c17a804b06f6246c42e8a6909162422091c19302ae048c2164813800249ca202c0ed0b92150430682818dda18041408681121a17e42ff82b908090a0614085ff0bf2247415c8812880b0004202491d8c020a0434286ed1219245e00780190741204e17184b2857307ec15c88129227082ca234281814e17e42ff86ed0c860004140868304ce204c2024281814e156c14049118bfa1814417490d84e22092483c66126cd112637684489047208c2108146920b03ac35949038cc2223247dc1010d6501fe97e853b29de01fc2a248f9a06e3cd41248fe291ef25f44838c7a91eb14f4242852a917f20ac29e94ef117e14aa479c5410d1a16642ce852a91df4d94292801703590fc6a1983f1037523a634c85a2917f15d413846c9829e132217cc6c905f116062c0854485fb075c17e851f0a32148408088be91cb38d41e18dea87933cbc1e48f3691a738a455b8dfa919f4a1410c485f90be0bda465cb97000210944fd4305860a51dc1638ac488d311a40c248c58c6239c2460c191101522ee8158043204522e610c85b70421062619a8189030e276a364c3bd07763a421cdc17507364e3c290895e880f101c36446fb880e1bea130c40704c117c620385f082fb101c0be42a1880e0a82140c40705010bfe20382fe872f101c1cb45ab880e16aa24dc40709350b0620382c08963101c258443d880e10f217bc40705ed088e20382228123101c04848a9880e2eca3adc4070eb520e62038838914b101c47a489b880e23da050c40701410a8e20382a29127101c52e4323880e0c8a254c407095121562038854911b101c492422f880e08ba43bc40710ed009620380249117101c4694887880e268206dc40701b52206203888690ff101c4d3457b880e15ea2bfc4070afd207e203881e8bd3101c2f44627880e189a3f0c4070fc121ee203889a8f13101c3c447b5880e1ed22cec4070b390fc620383f08adb101c2b6454d880e15322a2c4070a89147e203851e8a13101c28444f9880e13e227bc40709ed127e203849e890b101c2424387880e0e1a3cfc4070f3d0d7e203835e8663101c19840dd880e0372138c40704e1034e20380d284cf101c1334185880e0612439c54b1235194e08c865290db294c5ac807915bd160e1078582876740148048f2d1c4e0ecc80343d589e20f544d4486b8002018c72c886a8deb1bd426384d509b632f2435c0010c16224c9c680692321219e8c18407287a127a432cb5b00f22b8a3d2c0110f49014e03482e8807f230419a8053007d16ce2d9898090b3232c73448578bfa181429546b3880e064c359484f878a4c92426ca73084a32fa425c9ab17411e761ee879c905b101c35d86c30d960a9c492472f880e26dc3974017880e14ec32486430ab615b400b8886841f4a144f0820e904f0f44a83440988124bb2412c407125d208e0a3841f13d1208641088231e8e07bc82d482383d607c47b748219d0e3bc40f68ec88e3b101c38e480f94ea29c42c58a5e900b4104829843b1e811fb629992ae8e6f14e401a81b108760f2439b87db0fda345a3f7c001140d1fb61e48423220d1f76232951083cf079c43f47d790b60ff23d5c4650f551f4e24394ba8f57266c00f93b28ecf28dc2128c328da745dc4f0953910950c761ba87c081a30c7406841e783ce07b45b541e79e16079c79d42fda88e0bf2201cde71886381a130c9e10a3e230ca23840304cd016e130897a8087010c02d415587b60552366c0010135192e01086cc848b101c122455f8d361b4a0c0c0210abd019e0c0806689ff15f432544c9880e132223ac40708e9132e01884fe86b71d9c59d435189960d6a04cc4070131007600e835085070004141428f880e0a3a058c0b123f9100e36584028f3b00049e040b58b6602d22f2c14b080e17920c8c191000230623c9c19310451e0e33687d68ef320bc57c422f8a7a28920d5c1ab045d0cde29883368eeb030456542fd85fa2ae2366c0190d9913ee44684fa8dbb1b743e94351801e0d42090c0a702411d3e2038afe8e6b101c45c47318aa6477a395c0a7168d1c762d581d88e0f00f438e46ff8ac6138a37dc59b09ee0d7c15946dfa9da521a36bd0cd046d1b4e96f87830b9e082c53f462d880e14eca148cd10dae1b4c36b862d000243ea36bc62d2936149429d912b038e0dfc36b84b322fa056499e919c8daf071c37e8215106918b62b2949b0aea14eca1486d70c5a085424981c7165e2d94049462da5fa071c25986ef04ce124c31646d78dae) (ReplayFast.packedGroup 6 0x51e0008baa8287029c8c880630286052c25180290fa2082406940ff87a24c5203dc07b028e066c08980ff00f644e4a6e8bd0828f003c01e913917a101ee11f84a9085e066c18b86b9112e1ee4000895722d2448400390cd1e82051c15385f11fd2090403d8039012a026c03283a32612410417a83db04b612ec2cb407b9e82001c7f482411d86242403d8b1d02ee25aa0a3d191035a426c0a344a9833644dc44b80f8851716b414541478da2051a217c21303360c5c35c87b9151e447c0b982a713c2040c44b8001232223dc07c953709e23d9477381eb028d08fe89080ed112e1ee4305899901ca000489c80f9000e415436b83b9047e1fca002c63504be09fc3b787730ebe1c3c0029318808f11948a484ab2592011c3f04305860a51da1efc64d0702148c2a9855120990f463cd871109950ac62a982b087531a6400b81ba850f1a6c3dc88ce8473149428b85a083bb007c2aa823883531a7c0d480a710fa47ca0d4c4eb07b20f7c1e984e50b361664000869f014e1a643dc81dd04320ffc1d485650416024c8b4917b24fa06a423c8287131d06a68a4891b10ba06a44848105135e311a1d4c3d300021a7c3dc821907fe077427583d90b36166405386930d0e1a642a68627018a024c1c1836d17ba135a0eec69f0f720f4c000821907fe07721a1c42519050a2e3738501238616f20d4c96112360b1c52140ab835202ac1a1869f0d320856000809281571a4c343835f068606a429d869f0d32161c00380ab0d9616a42b9821500020a2c8b487b907b20ea41e8872b14f2508415285a511a10f4662e848b18a10ea61d4842514da290452143a983221faa055c0010a9a06a400386930d0e0d7c1a1869f014e1a6414587b90b320f6443e83830952101c5368bdd14f2109405543438aca06a210ac53b09d650a20eec6930d0e0d7c29d85670d3e029c20a8bab0b321d6a0d4c6930d0e0d7c29d85670d3e029c0d480c50b3215340ee85b90eb62eaa0eec69f000203020d4c6930d0e0d7c29d8567035250a42a241a98d261a1c1af853b0ace1a7c053869910a2194430d912b0ef21052060c7b90431016e2ad805a80a31bbc16c8260807719ec6e140079c62001c01d94df0076001c79990170a720dd40288f83018240cc898842e8183405c1ba80070a92254494b87c101821e4486d81a91755014680b8375000e0144819854912a22b0a028d01706ea0eec561403b800e3ccc01d90330a660d947c18051204a08541a1882707a203044bf81dd2691085601d8365202e08540ee8b131585085680b8051204a00ec4f08215162600ec8198365000e3ccc56181ed075101467c1803b20660d940038f3300a2405c1d78ac3085f47640ee81ed01820ea69bc900880a33e0c02080071e6600ec819853306ca00bc1be901f07524d142b887a11f5e1c14388873d00c634d4028931103f603040f692d30432517c16b900880770d940038f33005e3e0c0208549204a10bc1be803b0f3a407c7d793450ae21e8420d9376885f0d940038f33202e14e42a48f83008225446a541a9a04a0fb41ff8d47099d001e7c181a91e663adc29490170a5a531c8198533000e0f0c21783651f5e278410a88228a5b3adc7998529202e030c02081a9204a251c39687130e2e1c2439d926526220d9429b82f5206906a67998eb70a5a231c0f089191f5e227499c9373035215e443d8695206a3e0c37f83650e5e14dc02080c31fc2262a267d2751f5d0c463338663099d0b2e1bb813885630dfc97a42ad8c8a37ea0d3c6730cf625ba0c6c38b2a4d02ae8ce8c510aca32fc372800114e230549f1818d08fe02ac401878d062106362b28cbf182a185c9f18c510dca15742b1800114e206348b482cb18660ab45f080ed15f60ac40d3947b0f0e1ff431c84db0bba1cac66042cb93260b2c15286650cd21bfa165cc510002159465f89930aba158c3fa80d70e5633049e38be101da03bc3b0822703562bec37f882927c60b2c2be900f201a264c42e8871101d1cae65f86e514e2264c40486a50e5612fc14584eb09ca2de457d8cbb02321d92490c9d7084a2c8a474c54509ed203e40785e117fa328245cd4c7285e0fea416c14f02862d2c41691f290eb000441a480f92da106c407486383de001a422c25327a10c1618289208db321fc346848511e519ee127867a83eb168c93d86d512c9055626182188293168c474869f0515023e000800d29be0df401d853f2166462c076808f28aa4394431408fa9be0e04006853f238e43bc0a4808f0746462c859837d00760d942b2895722d2157407682830dd2055437a86ab1245077e85590ad0a5e077a0d5c76124421bfa0aac94f0dea1ba4573884482930aac00681ab29be0e041be8365007601cc29f81550292209c45c814f01364394a8083a310ea0b8416a85650aba1ba437a894f227229b449f8a6912c22f2436c8afd030e07d243ad0e5029208642fa86c5271621d245cc01f26c506aea6f837d00764a1445c800d0356209c3eb821905be2c5a0d5c53f29be0df401d825b216606aa413c03b104d22e6a6f837d0a7e42cca3a40898112018c02f88b8912b22542a2492b962e43942fa450b8e7e1d7c28592568cfb19f430848dd87ca3b7446e440b8a6607bc20549298aa6148a287c001001a143c28c8b3a80a7014c17849258c8615ec47a47ff806a)) (q (ReplayFast.packedGroup 6 0x2c0a206c6630cce17ba1e8c7f703de2f2a11acacd0469089611e8224876f0f8c3164351814e2dea171c00106a20edc17182dd25010ede37686890b3a0edc40c8360876f1bb42ea435187260d441e88aaf2a210e4e2a994ee86a31bb4428951084e71544a7741e1a6f6272a0efc3b726e903ce06b801501e5064e5488dee826b44ec92e4045808a044e00a8334808b2de400089e9031e077c5bf848102262e1c9fd87cf0f1a1f243d8891b064e01148f88b8316a20e2c8d38b432a6e481409a81e08227000448d8327104622d40c98335008a2e0c272838b23de02ec09680fb867e044c1f1404596f21354000891b13d2104420d81df16fe12040c7811904e62e14a738b3501f6011435687b30f8a2b22139c11903be2dfc21584d50902065430a880d0eb21f243e283490f6e1d543de928508c212841a88b1502c61d2435a41938002246c193882303be2dfc5bc848113d2063c0c982732416204c2758b83250a02f421583490a121d64850849717090d8e425895e83bf0d8c5bc8015066a135420684d116a2077c26f8b8509160e4c13d91b7166a2c8ca278b4289bf539c24a8547166a09d459144d18206066c2688935170913461b1917d1646135400089e9031e06543e38721286a05645a1440d89aa0d8c309862b0c3e2cd45c2819509161f243fe839316a245f459182770bce2f121c9c27903bd0d8e5bc8b87002a0cd41748393170a122c1b1439382060004a97891a86c7124c40e87cf0f1a47c489c8b5085d30004411427389a613045c3920b170507865918aa905aa2d0a0efd33f03be2dfc2408b7883bf4cfc0ef8b8509162de20efd33f0c3e2de42448b5b0002290448d41c18dda18042ea41739856053a0b8c3130431053e1fd85b121360fec2d8814f0d3e0ff40ba91cf02f605b49428169043249c4a4d8735095505a62a194c707fe0ff41fd88b9016e50cc19f800d0176204c418870702ed053e006882b0a261b540e381a9139104d62148958824320ac2a24113800205a40b9874e820f14641b140eb8aca4b4200fc01f020d039675e88bb1c6d033e33d81b90fee090c42040b98d3a07840f181ef1d4102462928272802b03b400081350aca024c863801524e2044c07280eb03260e840008219016a324c4ab80ed14da0244a4d80cf0ee90246065892301221e9c03182f28123248c0a78091041601bc86e8774802b04d40c98c930126255c0769169122e03ac1d090c70ac615742b28001001a182c00a8219030202e40898591048e0ba40e782a88227001c063c52d140d02e636a800d2466175c0e782a7029e02e43bd85a5000d02e64918a6d012314b44644015826a159407681931926024c089895701ca03ac1d090c70ac60004109801512a6024411980651856182c05c8591124629b40dc80c3012d02e6305877b000e031c7ff8920812303b430580eb03260004006883b02a2053c58385a3012249f44ca859109a2077a00ac0ed0c16064c649891701ca03ac1d08001001a018c99c80b902a60c5c090927d08e6005449184ed10421af44388b908243164436889208173064c49682fd024102668e4837d275d024e087813506fe02e46a4856501da00041c981c124e2182c206809302e2054404c83e113c220b46344171800220d40008171123510360a9814f106a30bc1f5439381ca03ac000800d10b6032435941c1826a043c1bf84b30173000400680b909bd05164028ec2826b000409a81451046054c07680e525ae03aca6e8001001a28340b8853b0daa19645da8baa82e30394075854b07ca183c0378170828b0004506814501d603940c98001001a0704583818510b62eaa0e0c13501d653740c983eb0002003429d82a121364ce42bb8c04826b051407594dd01ca064c000881303fe1f843cf83a1122e4b1c2068153029e0b74556852903820fac0258393026907060c9814501ca03ac40981ff0f3e1f84a6e80ed122e00041d0840d0a52053c0a980b524e2526c2aa83070381103696380eb000210342758a0c881b204c31c854d081a15ca0a2c173000204940a280ed0326044c610809f24fa2eda1c9c8b101ca03ac0c98001001a1e7c0c287e106e21fe42678513086626541c991288a17097c28545a591f61d2a267c8b10631102e33d8fe0876f144c26741a3876e102a085c10b156903460d180d0804300842d246458022192a2b9c0110ae512de2a984b68b2f05d42cb401d8036007231cd0c90f25101e2cc8406824f139c09345f1aa5a2ac20b0c36f02c1174633d8af28b4b006432a449b8a7a126a1cbc5d1072d165e0b48838819f033c62544cf8a42173c45941b9837219ec2678e868afb27ac13b89d88adb288c2128c10816710540598a0c880715b420181ef03d639122b9c01f00c617d22aac281122515360458193074114e620f8a288a5b109428b4525a33a189499e45178a2e1492294c36517a114966038bb904ee317228bcb5f0e8d140618392db1111078677681e11fa9135e2458a3a899f090c73a402b8aca00b401594dc899751d400687d6805b1ffc3868dff005a39ea25dc6ed018a099a255c3e307ca06a4278406d90b600a403690dc845f156c11742638eaa1ddc131403b807623e2254c1cb1c6a07b4713842f80024de21edd2b500db01b40c243d186fe1f72063c0c7279d08fe86691c482ef0fec3eb80d712e9) (ReplayFast.packedGroup 6 0xb0c2e582a48193060410c40c189a20c3205bc46f05d609f204fc8df25a61b42049c093013e000400684b703be02dc9d7810f0192228a049c09f000212dc05b93af01aa0f7c00b80c107d6024c5d840c18c9a182c00084b7016e4a148b280c082eb3bf46a540b7860a0a1414480b7002e0004326853d0c0e084c2bf831502ea21ca182c28522fa0a26142864d0a7a182c377821311510a1600a800108fe290c4b0891b236a217205bc001016e086400b809f01aa0f7c05b89e107ca19349ab832d22fa491a05bc017013e03541ef828907ca21ac1428017013e03541ef828907ca018c326868f016e291441240b7813e077c000828509d61a3c006853d0aba202425f864d08fe17742fe8857057207441338613042602dc8cb8a42816f02dc1824289850a077c2ae84b7013e193429e9193262e173c2e484e50c1601bc369917705aa1bcc17b428581aa0f7c25b8017013e160c1f541df8a46154406a84b7068103562e6864d248603540bac0ed0991035629e864d25d6173400b8001001a027c0ba94c917f6119c00980d507ca0fac258868f0af61bfa0bac0170002027c27283e707d60e2c1c08baa816f230454b40b38fc2039c098409f8002283429e837f0002003404f887501660e6c05b84f509de1a0c34784a7072a0d7c47a83f70fc102de04f80b70c9a2dc430540b786fe000443a928524e502ce1bf8875250a027c000800d0c9a14f427686fd07fa17340ba88130509027e1c0809f016614f42808001001a0dfc98f88352a1200e43eb40b38002027c1c080b3001a14f400b855d060e2024231809a8167000410c800106fe4a1441a409f8002193423f85dd013e02cc930863d10061e348928a2a816700341bf80b3013e005c1bf9271106a0c9c107809b1191027e006864d0a7a027c05b926122fa26140ef82770ad902de04f800d06fe02ce99b883501661af4200801d016e228a059c19b04b20c5a04fc64d0a7a027c196835b0a11027e006855d0c9a14f441a850903be307c42b8289114500ce00b8e3506ce027c05983451bf6001c01984fd1c6500ce29983cd25e638b46f5803308ed0d9e1b3801701660d1400390d71bf638a446984890a190d9e00b8e3511ca0efc1dd8e3325e638a21a2cdfb09522352059c0171c6a12dc715836701660d941c08e290776382c6fd88d312e6072c1f683ef068a38b2059c367096e149c0594367802e38d46a4809f9bf6027c6f581ef0746234c1b28370813f38a41d18017013e0ea46fd409f802e38a41d1809f000e37ec254837311a5027e71480171c6a14f4326809f06ca0d9c71983a312d237ec46981ed1c4d0d9e1b283a3088238bc2ef823d076d027e71483a3013e08f41b383b7a61237ea1d4c4a90a190dc600b8e291bd638d41b3843b1bf50d9e1b98367000e24a471541b586e2036418c4187a22a06d209ec419047d045607d8425083e159452940fb81f600040c38a7081f703ec65f801515f60114169800114e2136c09e811518a21c843c2867881f733040008a71084231dc0008a71083603ec11f422f8382159411741878842159463b40fb802a2bec0c384c701f5061e65f800110ba0edc00a8afb027a3144538818707521e2c3e591b90fa6101ca938cb6875332fc00a8afb027a3144375800114e2449413d854717c20ea43b28044876f005457d813d18a21bac0008a71097e139465d81190eca2de209ec13d002a2bea09ec13d09b6131c66080fb81f632ea09ec045027a0004538842118ee159465f84fb022904f616982cd0822330208ac00114e201e48ea8c33083608fc42e8187027a28440af8115197619ac1db838b196e12f430a87d3090e45aa27dc7210f8e1c7c3de800114e2061c20d842110ba08fc63b8565197e52ec3e9847f196e0d34a9083b72a4e10a44d68cba882345f45f043b7800229c442e8421076d03ee0008a71083603ec11f4407871a264c23f8487196e040c8d891e5069a30a4a7484fb07ee1b0c203853d0d4103ee00080fb0716217207dc51d09ca197ca04800114e2264c210841118ee329c05d80fb107d157e1a684f98716546a1dbc18d18ed0ea608a811727f230ca1a1c28702d10bfe00a8706853f0d340a742819d6a0a043768bab141a13ac4839280845f1bb424a8729155e24342ea85cd0bfe08bc4178819274908fe000896c83eb43341c986fc8377066c60240a78de20682025c34314b1005e0df8017000215942ae80a70376003442b804b0b32026a053c017037e1574000800d0752029c000800d03ea215c2bb83b6814f005c000800d0aba15940df853d0376215c2cc91c8802f06fc00b80a7047e156c475423fa9de17ec45f40a791de029a0dfc53d037e005c11f86430c92220200bc2ff0d36029c00b41bf8aca491c2b2800126de220c3dc82190b3a13e4942804b2a0207ec006855d0a7a14ac2af916f009a09147d58f7f1e5a0a7c0df8eb08b3b1594000936f11061ee410c804b001a0d942ce882b2946082c2dc83a322de01341228f2d1c4e0a7ca7e90048b3b1594441868d10490f0686a827e80ff14eca14807e81cb3af481b83c101c9155600a91908a9b13140134547a7c6000421288688a5b186c2ed4525822e34ea28cc5110a4215dc37e44ed980217c427645099456498413c856c89f30df41c943ab875613e226fc0010eea29b2268c48b0902)))) (q (q (q (ReplayFast.packedGroup 6 0x400680430a860f3c4c7897504dd021650c886f008901760008bb6808722c46a4823d037e4ca401d82ff007a150c1b2800106fa159400694c702ee20d453483dd10ba1ac42f385990772039421e824109be3da201ac0011bf2010c1b280350a764ce47828c2b1e4601742d183a300420ee4042838106fe3c7c790853502c21e443e04085806a010c2b2802107723c6c79286351dea03fc78f837d02e629a2021cdf90a7600d42cf82a11e4a06b401083b91dea03fc0758f1e806b00840218577077219b40068f1b0a92531c8958e751e3e0e8c0d480350a6a3c9c19d844d0f361e5c38887df060a18bc31a8f25010a21ec1bf8f211bf2030c26e408587723c6c006866d0086531c78f8535225606a4793844d0aee0e8c2a48e75006a0cec3cb87df060a18d4792879b0e323c7412d8247010a3c140648a7e860b14ec2f685070b7e091c135852a808714ec021825b048e263c5db8985029e06a44e4837f04df255c86e40439e460ee429d869f1e4e0e9c021932719a220d49d08f1f1bf23c141f68535089a1e8c18240439e461a7c79383a70d2a003429d826f10120ee419083dd1cea352437d8df906ca010c1be8f2086433c8c34f8f27074e1a5478f83e3089a005429a800d0a76166429585bf101219b478d832d09ee0d9419987970fbe17b431a8320865b003426482b284df003429d851b0aa2153c2a9826f103e1bf4567825b131d0c862648f2486372b4c1bb82ac861b073c17b430580620ce2181c4ef123e13d2050c53b0ab6191c05042f581b2219a082d0a3020a07bc04e42eb8c2219f433b42cd80c60b0e0008bb0842f03641a99182822b085c08a42a5802a13220d1c1330345080612c8200851314fc2b342858002439213fc4d921f909c601e80f2800b090c002426b8aa2153c40f927a84af299ca2e42558c6a09fa115cb390a3d02aea5f88fd015614ec5878568843321fc2a083f084031a6c2ac406b80d61f820efc00d12221b6414341458002003400780190036255c59e40d58002012a03ac00100e9032e918843504b5030610b8897033601ec10980151926255c89083031136229400880c108e6032a060c5910182248c12382cd22362efa065c31b124103265db898f01530dfc942409b9e4a090c7b4406f879239da026c553069a159a012c1ad03b10086026806f0c920004006855b004200941388925081a4aec55791de804b0084026802500de0054000800d166e13640548d22804314f4026802500de156c00b801505ea0004394923101362ec426c806500420f849ae92d68153024c0b390b680df013429e80010126159c866855312ae00344af8baa804b14f4026806f0aa6024c2b3801512ae45a4000800d01962abc96380251032066c06480a88197024c29e806f009a154c2b38957000200342e692310bde44e4064c88b02a901be0268001012614f44ab8a0d1756543c29e855b002e005417a8001001a01bc1f5838b071a267a037ca6107fa1052026c001001a024c29e80150aca01341be90d7007a45a44ab87f50196464400b855d233a032491880d50c16039c59e806f07ce2da4278410b805e201c19040d582160352064c09312ae0004006853d17ae007c89c852101922cf206ad23118de0352085d28513c20ff206ac4ff262e0f9c34785e90935032e065853d0aca1fd4049895722d20054000800d002e157415480d50432055408582110dfe051430586b704d5051600a85fd04b2077c355410ba502246a06ac0170aca0134049895721ae0df4000896925e60f342a583fd1235032e29e8565009a024c4ab9169007a435c00a8001001a44e455e8303002e48c400c809922fa096430381df0b96246c2a583d50d5501360658093009a159489c923122d215741098017002a0004006853d232227845b48edd246200541b280d507d2235c11f8201115a3b9c517840481ab00544b487b909e1032e049804d0aca44e48b4855d002e0054000853d019603541d1809b0c16077c12c8b710d56248c11540d5a272255c918801506ca0004006860b03be08f412c80ef157a035427884f50042191206ac6ab1246259a065c093009a159489090cb22d20004006853d0aba0aa489c923112ae005c0cd801522fa4614377880912d212e406585c90606226c1f580110402221c05c83ad0d5d032e2b2804d22fa490a026c04d01aa17f400a8001001a024c37f8957019646440aa40cb809a095c06a809322d234f4000800d0a7a15744ab85fd0dfe005c00a80cb0432055415c919321ba1f54307891481970354049804d0bfa005c07780e704aa15941b281450126255c000800d0dfe157400b853d0432055405a919300522334085860f11ad013612a80d50aca00541b28001001a024c29e92d9050a005c3fa9247230e22cc23c8289009a051406582f312450a2600a84d9216d0a16049916884ab024c8b48001002a096406a86910d0a0d7c12a800d04320b9c10581d111e909562b2853d04aa096413ec0150d6d02de30b80b681ab00548e5853d0aca4e440499169002a03540efc4bf0c0e4bac2e584b90de903562b288ed0aca035400b836503be024c2b291690aba005c00a80010a7a4bac303800d0de613d4278848516d20e2c19784ff10e5077e7218f8d20ae1fb47a140d5812645a400a80010a7a0354303876118be10944e140d58c12) (ReplayFast.packedGroup 6 0x49e00681268c0b003445142c1801a0b02159c00d0565088e00682228c0300344ba45ff8002292a2fec00d15c117ee0008a268be3000452145ef80023092271c00d09c517b6006883e8bd3003443845e7801a22ca193c001064d177e00689a88baf00044bc45d580022f1a2e7c00117ed17360008a0c8b9700345f745c9801a216a2d8c0011309165600085948b4f000442a45a5801a188a2cec001162d160e000874e85530034154457f801a2da22bdc0010e8515b60008b368ad7000449f4569800226722acc001131d155600089608aa300043c1454f800221722a4c00112e1150e0068626865300041944541801a21f229ec00d0dd114e600093628a6b0034314452b801a1e22293c00d0f69148e00087be8a13000448d45078002298a280c00d0bdd13fe006884689f70004a82412d801a04b2277c00d181113b6006884289d3003430e44dd80024a0225cc001291112de00093a6896b000493744b1800229a2254c00d101102560008094817f000405f449b800227c2244c001142512160008a0888f3000450e44778002282a237c001142900a6006802888cf00044f64463800227aa220c001147110fe0008a3a887b000451e4411800228c2203c00d0a55101600089fe87fb00044de43f1800227521f7c00113dd0fb60008a0487bf00044fb43d9800227ca1e4c00114690efe00089f88777000452943b9800228fa1dbc00114b50eae0008a20875300044ee43a7800229521d2c00114a10e6e00089f4872b000453a438d800228da1b8c00114d90d9e0008a7686a700045244347800228621a2c00113cd0d0e00089fc86830004501433b8002279219cc001137d0cde0008a2c86670004542432f8002273a196c00113810c8600089d0863f00044e2430580022a0217ec00114510b760008a8285a30004500428d8002273213ac0011465090600089de845f000453d4201800229320e0c00114f906960008a1683470004523400d800200320c3c1e3030e0c7a0b5c271048d059e01b866f089a080208ec58d00d103f66fe811d1c7203f472283bb02ce389a07ec11d1c72389c07e8167074a152471e416782d6047471c824f033e068c98440fd823a38e46f683bd0042059c72380fd156e14340d1c373102e11342228e411c86011c71f41679c4e14ec0108cd12672391c0d4824f17b2390a08ec167023a389a0b3c0171c8904766fe8d491c82047427e8e42823b00f429f81670d4e0d1c08e8ded034638f20b5c0211c8d059e29f86a7068e37b410f8e3c823b08f412087a91c3d03d681c82491fc901de3fb83d101e901a608e80fb12c607040008069188201dc642828115c62cac240822f18f901de0e08069188244943c287f10f161e0439387cb0f0e1ec4000811d1756283452b80fb08361bac269802708fe120463e8aaf08524a1c57181a502ce2f0c2f5816b027e356422a856b00f201dc19b40698002295c08e80fb112e09d403482ab15c613541688c85004e1f1c390828c85a303ec0348ae309aa04744828c7d0002295c0e089a322fa30b45ad94e710ca2f0c60791d50ed651620e0c015038101a607d811d00020a0464284d300d230b432b8a57031e225ca758275055652545e141c1838209d408e8897055603ec57184d50002295c0c7821316b621945ca813f01461c7c39082630f8e30b49fd89a3190909d607d847f090244e463e41c181f62b8c26a800114ae063c08e8c410dd628345d581a5232e0c3c23f84810f1631f43c0810302ce2f0c13a8059181d059e4b1811d155e255c21481c102ce32148679497190106968248c40823b03ec641801515c60474620848b236a011208ec0fb19060054571818b09aa122c0d28bc322fa32142f085a7185a04746078617101506960008a5701f6320c00a8ae3032a1f1c39084d5034a30b40ac8c8505a20a36432813e824731fc16e81230d5107ae0f681eb1da908e66fd8e3511ca4a2c10f8e29051a38b203fc23900fd0a1e4e2842515c509ee968837d04f63d0c3538dfd1cf20a1c146c3cd25f10a1e79e83ab1e7d09ee6a484fd1e8109be00089d28193000406440b1a3ce02c44618bf484cb08fc54483e4802f000400b4217800215520a1c0390285080627487c283eb066c17e4157852243fc1488156837f2bc41f240f78cae0992025c00100961b0451f404b837e0404000804b04f62edc07b81e580024a045d541bf80021d5c0df842515a906fe6208001084a1d5a062c001050d005e00685430192005c5d58a0d079e07d437680c51239005ea6380c90a86462c99383d90b320cfc1c0837d0aca0d0c42e8161002e03a20b0c00d17ae137a074ca43123600548da8960802f005c006821318aa06ea072c4210a71032645880438086168c1ee83d90a8650cc1c480c9121e09ba064c5a307ba0f642a1933910ba24fc48d89610192138410081e48087150ca1985a3067e003407280c9123621c407480d7008503960768558819300542d183dd07b2150c99c86d5051a0e2400688b1007a0324072837b042e159425a86f50c0a23fc38a8635087e2132072d329000222c48c5838902d2217449f89610aca13845348afd1dde39b484883ab2139032600088b1231603241be8169123615945a28f388193150c99c404385fe22c4000800d007a010c2a180c9264e0dec1e78177131d03262a191c905fe)) (q (ReplayFast.packedGroup 6 0x3a436a8611185615d465940e98d36028403f80e9009a021c1bf838b029d03a6050856505b60b8426e854f09be03a2050c20d00fe14ec17a887b04d613fc6ce82b30c8e193c17b80a1065312cc171ca67028d028603f820d05ea21ec159817d0b32008410982e101420b8c27c431b975e109424242b380fe083429d82f504d613fc43d82b30daa30ac65942f58a76008410689c905ea225c2ad852709fe2f9499c85771436055217ac53b072606b42cf87b909660a2e942814684630e747b2420d80fe139436a823123120832118c07f09ca1b548c183d304620a2c8b4840d09790a2e118807f09ca1b548c1927b07a653bc122d1690ac615fa118c07f09ca06dc07786d523060f4c0878231093218441bf85750bf908c603f84e502f9083603f83d309ca49ec009801b0a76172a0dbc04d00b2021c1bf817281c3062c282408781c2013404382a081c3013424b8087002a1564026847f0b0e15ac2a784b10aaa138433f88110f962072043c559009a024c043804d048e1b24043814700fe06a400b83e3009a04440638c93002e01342a781a706460bd4070820d0fc1031e3468695036d021e0a3804d018e021c34681b78dda0852043c07f018e06a40108086818f01fc0d4859b0b321a549128147002e09ac308856528420cc4a1e8213048a19cc2a740878102240c352405985420136139855912ae14ec11880210aca005c1c1804d04e61d1402c807f06c614842f38ba505160e7c34a865b06920aac0db84bf0b0e45a400a91ef0baa031c109831b0b521804043842907c601cc1ad832926da1b842de43298fca1fa43db872708ba4e145f3431b91260c6419440c78a7608c42b2805900fe0d8c29085e7002e0e0c0268273018e1644003428b8a7609cc02c916912ae15641cf87b9230e13720dbc53b04e601fc0db83d70ab20ffc259828b0f72255c1cf428b84fe06de18d823100421594139836500b200548ce835b036e109414541b78a2e2e9c042821302fe3bac6f88e8f171a06dc958428b84e6161c1a387ef0672084c0c5828b07dd0d6e02c82310aca467418d827306b610943f791390bfd0d6e28b913915c90c6e118800704e615943a2848b065109ce03f853b00420164123826b04e600ec0d4815326720bbc8b482a884e7016401084fd013508c61188273072614eca1580590042051c02e847b01f2026a13ec731064908c601090eb00fe226425d86d50042156c44c853b080e15dc11886f110a21da40a342318a7600842ad840700fe43ac44c84bb2672255c0aa409b800e102c04d42018cf60c6c20541c7a2d209f202cc05901ae08dc290851b00fe071ca7782b32135071e03f83a300b2035c11b823328f2446c1b2856522d21b5400a81a918de1714079833f06322d3c07d8201084a07820dac1a90b8905ee53384b280b3448402c40df8daa1bbc198405980b201fc259916923e6040400a850f0ac6024431280df10520e4206fc2e705e208c4330859b0b32150434a8515080d0166010807f01be156c44c853b0566149c99c81b500b2155c0bd8154836b037c03f855b05661b549e840df9582037c2bc853b06b5037e866887b00f621ec03f84b32a26166c0d480df0572056c61a416d82da02f48c284b2829310941cd407f8b4618b403f413d802a1b3203fc07f0a76071c00b80210b4215dc2e6887502920a7c0da813c82e705cc28c86be827b04f407d439f8b3e50cc45b4337884a131c1d342878d820ee213dc5f90d02188c062400d8b6e003213cc27b1e7502c64f080b0843b10941dd42019f0a40649558e32832708040c983c31ca102ce3f08111021e00541f283eb07b612bc0594203894e1ebc290938f073e1f82100c3bd032505960b2821d10061f3c19b820306660a1c37186170c760e5425c819508f20b7c1374165843a200c19b8203066605941db848f08f9059619982010dca087440187bb066e080c30b82ab04f211fc24991270c7608bc1ca844302c909e61998287066e080c003421d866e080c155878d043a4eec100421d8eda0cdc101833304f211e42d9864d076e124c11783950972481c9c0821d100209bc32ac7cb0329193620f82dc8b67001c143c48b072909e616f826f05aa10f408b8333055646a41ca421d85be0b5c23c821d0879080e199827704f211e4100820306660b7c13787cf032a0e52101c27708f20b5421e82df04de045c16e84670556080c10983ec84071dfc3ae81c51892080a006c00d0b6500060008286828700040a140e9800203a2021c00100850216000808482c300040b041df8002077a063c001018d14660068518814f0034053429f80020a7a325c00d157906ee00681ba88270034209428180020a02206c00d0819007e006801e829f00040a741e180020782090c00d02411926000886c8c8b003442b4171800205c20b9c00102e5190e0068b3c82d300040b444d78002135a122c001048918f600088728977003425d457d800215f231cc0011539039600080e482ef00340bb406d801a01b20d0c00d03410c4600683108c5700044904629801a2252313c001125506ae00681aa82ab00040aa4149800205222c0c00d0b01062600081888c47003447941fd800207f2224c00d08911876000884c8c2700344bb4363801a0d8a1eac00d07a9184600686fe8c1f003437d460980021d9a303c0010cb9) (ReplayFast.packedGroup 6 0x37ac10f80a51c5a0d941e692e881e308f40798028814b37ac02c8e29002e235411c405980b2006c71a40598656029402c8deb01ee38cc29885871bf6235407889b5089a140c10d884f0f2a387412887db01fa437c14891771c59029607b8e331bf6029407e81ed16e60cac08140a59bf603dc719842f1c22029407840f78b0e03e40838e2d075e03dc0198dfb11e238dc301879b0e7a1c0c07e842f0396143207bc0f9065603da083c0f90656474407b40f982460cac2c38121127a00cc07c8265020e22446fd8029264904862c3815123a20e646fd8e2d047a0ebc07c9325059a072a07cc32b006603e40198e370896001c6f581211c5a16bc0238e2a82470cac0198c0a82430cac2c3893d1bf6235407885dd0896302c0038047151238ac01482b6820f161c46a832b0b0e24f44694103806603e67148e37089a112c7198475000d03de2c3893d1c5237ec46a850c81e300cc71b40599bd6384471480591bf503b655b807900a903a60228b5708460902063c01b018d037e23b8425177103762d4820681b7125c02e80c9818a0b8424b80c9096616e40a340c988261512063c6ed09da1a82062c021003612b2052c3c502cd028615f80f6810f124c89c401f8026007a01ac0351e51020600d812280ff08f4139407587aa13d2038c01b2285016e00d884880b3078c39b40438576098a014cad9055900760758288803700a400e82a1003a124c00d403b862a099a00ec01b020600a400e801b00fe010c02c83550c0a016c01d83dd071201c201dc01d0086006c02c83550c0a00a436a9199007601d42c1819b0966158c0c04075805201fc61780290086006c02c835500b60074302807f07a601c202dc56326710166014804301920e0a021c01b17aa0e4c014801b0c3e0084328853b111e4ce42cf807504ae130a01dc0ed003900a6021801b00fe00a433085990b36007408685a5096600ec34488bc8087007403f85990036166c2d28029096600ec021869500b2031c8b691b12842096a02cc0430dda00a425983930515010e03f8029096616642cd801b0a8606a400e85a500761a94021851529de12543074043805200741728191055612cc2dc85650962153c2f885550dc60c3c32a878a80771a3434085150c8900a68be801d803601fc00e8599010e00ec1ab8043096616e401482228087006c00e80430d361ee2021c07f0036007404385990052166c01d835709520d6437782c1009a11940d483f319d60fe4938840708da16940da86a50bb60c4c06d81850262004403094d4807701fc00d801d0b3606a40439285018a12cc377803b06a205b4a95403b803601fc00e80870b32166c2d2804d103e16d424a807f003653bc014c01d0b32166c2d281a9010e0134248834d29c60084259829f0abe06d410a927102de207c18980290546184c5c08468803b021c02c834d02e5006e00e801b036d007600d86d50076006c02d8219003a125c10a82df0992007401d801b00b6086424b821505be010c00d80a100fe30ac255405b8076006c29d801d267230ac03f805b07ba0cfc0dd405b8076006c00e909b18560e0c083805b032e03c41d0405b814201fc16184aa807702842188021003600ec0be8498807722c402d80f9003608f4050807f0746005427886f50075016e00e801b014253ac08a84f1099d007600e84b280770c64118401d8a76006c99c812b1631006e02d801d0102029402d801b007602a4259403b803601fc2cd85990426138c02d807f0036007434d80a501ba06a493884c907c60e3c2e28111014200ec1fb80d302621f8201dc01d0d2a037c24f801b00fe007434d85650352016c05280dd0b8a49c426482ab014200ec0d3874506364fa42ea403b83fa06e401d81e10bae01e42b440dd86f605a2014c3f707f2053a00dc07f0352007434d805b003602f425985c501d2029434480a10932452409094e7246614b200dc0a100fe06a400e869b00b604dc2dc84b30b8a006c0089271002604c43f080a48037016c09b85b500360d8400e807f0b7205c434d859b275e00a441e80dd0c01006e03f805b026e16e40d4801d0d3612cc2e2859b0d9603a4050801b277e08cc2198600826f029400e86890d2a01fc2cd88e881d30074344869500b601fc2cd859905c20b6c25985b9250a0d745b182c0814b007402d804d01030b8416d84dc803b016c03f81a902da03a4052804d03be020409b801d21ba0e3c302413780b601fc0b680e9014a01340ef81a901020e4c20040e980fe05b42cd81a904f62f94040950c814b1264010821480b70084052807f0352021c02d80e90142452400b83190a9d03a610a8498814b021c17282e1032202940748044814b0aac04382e105ca064403f85990b36051c2b2826b080e08a416d80a102b60294375830f0f161c9c2aa84b1026e0bf41b384870c7d04de1558bc900f2045c09b40a598b631741a98c4d18ae301c0528ad682b7021c17082e5032203a603f808705c212cc16d82ab0352161c00b85f10dbe304c2d48b188143083403f80a101d2056c1598c2b24f61b5465986b90d8a0c4410a832304890ace10680a101d201fc0ad927b0daa21fc2778cb282b7197c0ad804d010e031c1c591ef0d4a33ac094930a82b7197c010815b0102260c48f8215004212cc8b4851d079e1864040821110c21b7a074c20d0142))) (q (q (ReplayFast.packedGroup 6 0x9a067c25b048e009a024c14b0bca012414740b98036224200cc10d06ba4b1c00c8cf5021101f600d82791d7e07bc82240518056107c21083048057005401540358cf603d2015c0d5003602e40108561006a084c44b817100fa047421b890b00a20014015405182e201440a3402b804e01a42c6801b012a23241e8881b049e00ac0f492bd0b8251b4222814c80fb05c400d807d086e242c01380050f4a539c0ea80b5a466025606788c880fb0aac25f80690206052436d85ad0b7a1f8c3f89299012a0b5403e8026812b040c03485bb012901f62f58114806b03542b0802100d2006c01a80c5023a01f495e900d1e8a416c822824f08324c2201ac4b301aa158401080b900d2006c01a92bd01be047437680c90ca221440d0861b016a462427d81050439037e2b092bd0966008400d80df0dda032432888510342186c05a918909f6428c324812081bf158495e814702f610bc03884f4806b03542b0802101720bc4209803500d216242c78027257a037c08c81ef0372167496b4119804e00a408c8f03269a3d5208cc02700520464569934d1ded046601382431bf23bd49a68f1e81bf12cc96582e2806b0b9c013802100364af406f8f371e02381c7b78f53048603fc01a8f67052615142f787e081bf006c01380df207219ec96580d721fa01da06fc0270036093c1248fe52596035c87e88c88173035400d80210892047405c889700fa23dc82b40b980d20aac06f8213029216b408c80b111ee006c00280b88233040c08e80690cea171c21283a681bf01a408e801b05da0bc411e80df0cea3dac7358f9d2162010429b84251315037e01891e6812b109420840758dea02e202cc0591d7d017e83b8a6b1e9d00ee1fb8620806317341c58146800b005426c90b7007208f400a84c90a460a1404a805f00ca032c12c819b0f3e046400285132312023c018856305d1001600a84c900720a1404a80650196096402f85230232066c3cf823d000a1ae43628323011e00c486e85088063084c02f819b0f3e006c36683a30ada018418480310a5204a2018c09d1196049430481c51e25001600a84c900720a1404a80650196096402f85230232066c3cf862105c2094c155801b0d9a0e8c2b6859d047a0184039807500761af4109808f06be13dc184836501be17b42e584bf0852049c01884d1124604fc39187250f621d4c09481f9000a112c7818e090082114a002c45511b23bec6ff80051e3d04a6984812d126500c6155823d000e00c40228335027e1524391817f0f624c242284031847a04ac1558129029e3d3c7028f0f026e00c4238414fa61204b4726413782fe2c442f08c1a825b4c24957845882531634094412b9cd23d9c83b81831f3504a62128164824f03ec46586090c3a175c2528606824b03ec08fc42506e1037e2788433063218042a74075802a00e404a80650196096402f852303360b8400d86cd0ada0e5c03a80de8233006c3638561113243ac2c284e8819700e400a809500ca017c264801b0d9a0a14291856d0b3a066c3dc807b0f3e0c5c06586b90d7a01d42ef85e90dea1aac284406180460b5416b859d21f9008e030812500461ae410b82a681bf023c1f0406185860b3403082a70d7254d205dc4251615021601090ea804f009c315405d903a120407d4027804e12cc06f80bb00ba1564096928529c62fb41a48be908be03ea013c1190e8a02ec1a3818f004e1ee45f980850df203ea042c0150f8e1c84555808505a6136c09f4119912e009e05d8559023e04cc04283470316049c18a82ab04262e3417d80a30b6201740138bed02560464367871f0e421c045d787bd0f8e0b645f99497029e1532013c133010a0d1c155801b071603ec26a812905de2fcc90284292a4e2fa421a8481110a1764013820f02be1f241a494b282530e2c8f7825d09ca33ac094855f261504b68f585b0823f02ec1a38127155649c45f982ab05ae2ebc32b841b179a04b42ac8213171a04dc5f684c5023e47e4134877d0f961e042a6919b00ba053e23f842908b645c45f44137868e2f8c07d83b5081a1d12096c18f01760d1a093c2ab002a049a095c08515564e145f6412781be49ac3c58727096602ec2d885590baa0d1c8f58a1117d903760298565050102ee02e80bb0aca1d1205dc015084a122405d81a50982122c2ca85590b9e01742ea819503161f243e287b70eaa1ef4093838507fe0fbc2d6952708de1854215875908c20d240b183fb01ba15c41024127823213042ac805d232a12842378429069a368a05dc4250912156402e85b100361b84317838b01760f8427384e50baa11e40ca87c90ffa549c095846e817701742ac85b1071602ec1a7848b003618bc195833f067a04b4093853d0b9614742ea84bf085211e40ca940b0f921ec4227412b8c2a502c2418636824722f435141219d763bc47428ee91daa37cc12782ca80df0cac037846b078a474479a40f7961201e4182408b87d20eb448a8447047d02269cb808122ed018e25980630116022417682f105520a5411682b901ed047608e8102820f07ec259410380d210941db40f9808a10941f840f78b0a101a06cc4cb01b205da063c111007a169a052c021018d01660f58e7a806737d473781ef1c11005e00b8e3300b238a46a484fd000d005e01980591c521a9c02c8e29007a03c46fd80171c6a) (ReplayFast.packedGroup 6 0x58426f81d3010e12ca04ad2d1070200f41be853f041e05ec04c864a80ef162c081403b804212dc44c8957080100a6a2e83f507c9004e009801510321e9401482a5004e0ba400d8001001a18bc01092c7021a06b486681d927a20252012c02b0751004e01d803d002a1e9401482a5002601dc00d8001001a2a34317802480ef00a417440138076004c00a87a500520a94088802701420ba400d8001001a01d43178021035a43340ec922b133201da050c2e90002003403a862f00420094050403b805200ec317800d05d100ee0148d49002a04441c380f300760e8c1528027004206b407881b9024e46fc00d809506120cd411d80ed02e900ee2e680298052012419340298052012405485088053006c152802907020faa014c0b3092e00544b48029007a0cf41bd80c7079a0362014c0b3092e25a42598315074600543d2801b00920d941528111004e0f9405e815904ba142401d8309005206e45e081268077005406b888d246604c401d40bd802a20643d282a505de13c4038812f017d02ce259801510321e9402482a502220c5c8c286bb0d721af499b804f017a13c40668071016602fe05f87e0819b00f417f83cd0bbd02f6126802681730d9403680af85d201d600084b280db0d940cd831700f61af403a810f01ce03bc24c80af03360d9403681468167006c2788303095e0f92036c35900d902be1b2807b0932043c0cd83170d76084c8268093021a06b4067871d01c501d61b2814706ca17343dc860b000a0054013816b00e101ae76a907f0186236a024c06709660dfc942801500921552033c19b00d6124c00a8159015e0c5403384f1025e043c3f08075110a057410483230ec501d600a806b02b2019c27a83a3015e0b5499b831500c2006c1b2815704e2025c17580cd06124d32033c06b015e0b5418a815900c2124c00a801b00ce055c493807480cf01ac0ac80af05aa4cdc18a84970926467405987e10172019c41991be81730b54050802681670b540138297014102be01080af019e005403581590926218437a80610036035c2a5824d053a009c3f080ef0c3217244f083e710e902be010806b02b2124c00a821300a101ae010806b22fa125c37784930f72009c00a87a5021e0244919885f0143006c00280948087062c03c80a3027e1c7c39080430f8e52ec61b406b8926005423f8497171e02840358b0b05ba03ec61c807905761492035c493092e02840358425066610f4956839480d7005403540a1802a11fc04480a10ad21094269832d06420a3432b82bd0bc2185408d40a18b1a0b4c0c58425033a14141c685e1087d022607d84d3010220743e387f101120c140508440811320743e3872105a601e409f4081958e2c241978657057a0ed2035c0bb04dd014600d84f100a202ba029cd4d00a32784a9b404980a211fc8da80490be101462a78049896602a40004031a36a17c200cc077119218d43bd400180a20124006862f035a4b4410980310002006c9ee832510a602e400c81ef0a8e123442c83751da10146024842f022a0002024c031001a006c01080490da20bcc31a88208093003400080310092082401080cf0c5e43340a180f5106e4f4404783248093006c46f837911cd00c615280490062009c010800d0c5e06b486680010412014402980291a920dd4093405384160a440ee81da80a3009c1128053048d00c601080311a92006c2a58209019e1734028822701650146010805080a70a743f04051819e165c3f04031806201260008d4901bd00c6006862f035a082445787e08003084c000402d85c2009a000c02b077201a420783a514ce02f400082c705920abc18f8103082202240e78178800301a401683b9001a18bc0259125081e0e9453381c30f0a1fc43a881f70b9a47ac00083a72512040a016c11d050e00b40f885cd00030034317804b06161e2c3e58049000202040f24001803601cc006862f00960c2c3c587cb00920f9c0c8805100d200c419b800080a301a400684250fce0eea024c00d097e13ac0c887e70c9100b62e68147050e047453383ff23d6022401583a70ca60c7a015c42500d1003603584b300920144015800d00a60374173855b0ac212dc53385b903a214aa00ec01b20ee29bc7a7400d847a01ac02884b303f6012400d8021001a094c0758125061200b2006c00d0042006c195830900d608f402884b303f601241298125002a04843ff820b003a001c42c80db03661ce43b8812b099a3e6c0f78e8e8257006c7fe81ef1d55036e77f817f008204b200ec0db0c520bb2006c23d00d6014425981fb009200ac00d847f001a186410880210ab6005400e8ab305060c241b9802d805a006c180812b026e06cc39c8771099a3a340f78f94826f37fc77d804104be04b61e081bc8257006c7f88ea903de3c7a093cad30ba22b6a092c5390d9222642b9412180d612cc015811594ce12da035c06b022a001406f802a80d7008402480510de2048432382f700ce01aa090c0510de2214444c81150056084c4f0827c82330b54013411581d60142024c119022a01440158021112e033c44c84b30072035c31381ff0bea0124968832482330a9408ac0510056006c2a5840306f2045436841098036042208ac021112e193c25980cf04160cc42c0410983d601640f88f5281eb082402482cc81bf006c57740d585b6)) (q (ReplayFast.packedGroup 6 0xec15287e10b2e05ec00d863c80a7003c11a92e50b7e0ecc53c8b6f00c9010e11680430a0100ee0118213001e008406b82270c3247cca7380ef002a040436186cb0be6189c2fa9177007645a400d808b097a1274278403b81de04443f085ab1156190c1bf81ac8047005406b800f00b2432c01d8027002608dc119804d0062014c28d85210a2612cc0538567004603041b2882111c60bca038c10900f9019680d87cd203900ee11e80592196003c25980cb112e006c184803b00da100c957863080b3003c0108059004e004c02680310966001401bc821049e0bca018c02700a600dc009804d061200c40d8873b00ca092c12880171f0e2bd40cc40658f321c3c07e931506ee4c647c84059801e0162031d185093a51fa02cc0211b6212cc8be80a880a7264462c904680770114259889700a601b4008c4250751003e01d800f04260044422804f21990046129808e801f094c079801100b209fc30680210076004c013807f001e05ec03181050a8e2322031c0270e82011453c8b6c80b3094c148868b03b5003e02c810d04a603cc007801302f60db202cc03b04a6004c866933d052212cc4ab921f23e500ee129801301ae18bc010856511320034a73911b0e160c54376803b05e2054c18c8b588077035c129801300422264a73870b062a48cc148911b0ab6159401d817b0e3500ee129801301e6003c2b292c70075015e1b282e8808707442fb4009826601e4015804900ae018c00f83830086006c024801f0042158c2b2836509660164379808905e20bb4186823d03a214d4004810500e1018e1b2801b003e00842b180810d9a001401c85390a460194031408186121b341d182cd085a239c9a681e680e3151c61340438426010a02bc08700e212cc010802b009201e400d813300ae02049c580a5003e0224104808d05b645dc86e83e910e9023601392cb037102260bd80188103015c04380710966008403c808114ce0ffc67c917703720352040c02100ae00ac024801f0aca021c34b8019003606fc43a4019803600642584057810e0aac03884b303f60084336802b00920d9403c801b02661b342ce856d0746020436586bd0d8a082c9c585b904ba023425f836d0612159429c92d7027e015c11e916d0e3e1c9409484290f7a1d4c0f981f90ade10942c987d90f5a07343208c5b12023322040c13300e2020425940878266006c03c802b004201c405684b300920164040c5730585016641086d1118a100c00f80ff00b101c601580678426013a030c213007900ae210802a80a712cc027c01b0086021c2b287b922fa056404781f5009e248c01380132466008404d404f804e023c00280210169010e2b28087007a013c022801500a6018407d84d500ce022416e8c390576010a033c48b09023312030cb0b00bb020407d4053809e0114024800522420054043801b00a62c245808abb090e001c13b802705aa1b42029c04f008a012401080052242021c00d836500a6333416e8cc7183a01e424380071dd23bac7478df104ee14bc9578e8080a7011400a808700360b4c26d805301ee331409f87210f8e0172029c4db008a0b4c0c58049004200144ab819b122e4484043806106ce0bf424387d3000e1f1c13b8721004e47fc16a80530381018626d82d3009200f40518079027e007c38f836d00321d540e189e123b64372027c04f010e01840338071084a118c243833a80e300f42d68425010e01c405082d500250286338833b002a014c19a8ee1068901c623180870676185401e82fb002a448400383350afa062c01386dd05aa014c1a24067810e006c1b280490b1a008408f80071f3639a4857804125623d9a030c087003601c4024912100c21094117848706650186030842502ca1b42027c04f00ce01c6212846680cf021c00d80492242019c0388487084a059404f4071884a0cca033c425045d013e0278015000a1064212840f04ea0f2400f8070809f006c01e804f009216342dd81c5002a12fc27e86f501623f4a027c113009e1b9c2d680870316136c15f811702761c7c21284b50bf64ae2027d121002a11fc0338335009e20740c58134807b12cc01e80f8812b0404048403d814200f404a40a18c5e0282054c19b233a47cc35d831704a60bba050c565001902565cd84250129026616f8026807b025401e8099084a2e7204cc0950142204c04c40a1812a1ee40ac82ab11964fa42128b92812b0d0401e83ed012a232c01380a107b202a400a83fc8153122c59240a187e2009c0ac849b056a4fa493883fc812b00f41f6917d096500f604a834107e212cc05080a9002a00f2028c0610da100f6168858d0cda0ff40c582d3083206741a58505007a107c1ef849b080a17741cd82d523d2063402840a9812a0d041f884b301420b442c680270bc60b3c00a80e107f9028624784870736021c1a14095802a025404cc425153d0256259809501f2109403c842100d2021c0338b991196121c2f0800500423baa04ac4251735023e0099120807b103c21283be8063009c0098472803f4b441be8381028a008401e89570aca025401886430c0a128c00f802709be026a018d2d10702159404a84b10a12153c010801500361e94047801901321b44018821305aa07d2018c5550062142204cd2d10702006c01080950a121594258837d002a1e9404780190a7e) (q (ReplayFast.packedGroup 6 0xc7974053800637da026c0ef004d012e0018f52808f000c7a7404380063cda01dc0031e0d00e60018e04806f000c780403580063bda019c0031df100c60018e06805f000c7b3402980063dba008c0031e8d003e0018f40801709e4001c0030042002c0078639019d000e0058003002e00c411e800f0746007c01483652612004472680210aca033c729842f0c6a00140bd84b08053002c0078021019e10bc002832880230084005800f0d92033a005c01b003e1c340018017006208f40078021061206cc39987390e7e1dc400880291c1e3884729800b06fe010c726402980220d9400f8003006208f40c993088023173400f83e507d600442a98029001e00840678003002e00c401782e910b200cc31a800c805f054c00f82b102220f6c0698185095e330c27840118022007c0018193082a03a410780968023007c3868031047a008418481b30e661cfc005800f019e000c1d19309033e008400f83eb07ca0c9457b81530f5e4334064805a8017000c00b800f1c1e388421c8e488007006c0108003074604f40178031047a007c18481b30e761e640088003006a004400f800b005e00c411e830903661ce43b8800f0075004600f8003006208f40078037002200841bf80cf061201a436482f9083a308a008c037003e002c018823d001e008457680cf0612262c36480c3002100de00f80030746002c0178031047a003c01080cf06121b240d980ab0e661d7c01b8edd060e1eac1ba8046806f00bc018823d003e002c0018021061206cc399875f0e7e003c06786c901560e8c01b80110536229c0a083b1078e0dac1e5908104da080c8434003801600bc018823d001e000c00f8021019e0c2400a86c9085e06cc2b680050e661cec39c817b0e7e1e643b880390076348c1b293b88007002c0178031047a003c00f800300420c240d9873b0e721e643b8803b2772002c429403ba0363fc47ca907720fe097c12a4039806208f40078369261200da001c01f001600c411e80930612000c984901b1f2a01040354003803e00e4007800b01260c240178031047a06cc399873b0f3200ec38b80cf06fe0ac4001802300022bbc0b882d50a3d011e7f8907f1f2a0f2c8384003902a0dd40618ff11f2a000c285403b863a3b5201cc01f001600bc018823d001e024c18481b30e661cec39f8799063a00de80d8ff120c210e47ca40119d223b547568ebb08ae3b62005c02100720e8c005801f005e00c411e943f0e761e6400780cf0c7200d401c83a3001e033c31c801f0022002c0178031047a50fc39c8771006d00e6018823d00224c24005801f005e50fc39c8771001e0084067803903f600ec0f781e3008e10bc026403b801e00bc018823d287e1ccc98480cf0e721dc43d68863008e10bc29c81c9009900e6018823d261200bca1f87390ee212cc002803790c6011a008c00b003e0044010836500ae003c0678365005e00c411e943f0e761c5c2598171000a0c5416a803b04c2020a008c01f064a002e00f8031001e024c06786c90016004401b837f00b2530417080c9009500de008800b001e024c06786c9003e00e4038843b006d00e6008800b001e024c06786c9003e014c4f08edc8023002c1d1800f0126033c364801f00620d94008855305623b74183950b02a600e40008417008900e6259817105c2061425784f280230d9414583650016003c04980cf0d92007c01884b3062a0b540328a8d08320112005c093003e00c411e800b261200e41098023008a01c41bf801080e307ec00780cf0d9200bc018823d287e1ccc39f886327d900e6018823d2612003c04980cf0d9200bca1f87330e7e12cc0b882d510c600e4038837f045501c67468ecb1d6610e4754400b86ca002c02bc00100ad002e1b2800f0126033c364801f006212cc18a82d500ca2bbc0078093019e0d94259831500620b54005806590f2511c0eb851111d1002e1b2800f0126033c00580e880a7007c0298863006d016603b8068806f007c0178031047a50fc39d87990e661d7c37b800f05f20c1c8ac82c5081200da029c031047a4c240178863007300c411e943f0e661d7c299800f1dae3aa474c80391d1a170c2b780d1006d01360078fc91eee3f147d280431f59011e0078ed71d1a3acc7548ed1008718d4266403b80761e3c470403b86ea0de476840398a663b5c74c8ed30cde061a005c6c90062096400f83eb005e00c411e943f0e761c5c399875f001e0dd41b7803722261e3c0058fc91eee1fec9bf8fa4806f3b5c7468eb31d523b2c1e580471d9d00d63199315044100c60138013009a00d4002801f006100d6013800f006a00841234035804e004c026801f006a00c60108030806b004c007842f038d00c600781b9006a080421d81268047012403a400f803e00c40118027003600840078037007203ca018c0230042003c0184023801e008411e803b004600041b280490086006c00a80808087006c03886d10272208201dc00f01ae008c109803b01de00540c480590086019403c8053045a283c3084053847a00840078023042600ec00a805901de010c032801b061206bc39c87df008a014c03ec4250af501e611e8b5d00962d245968b59002e001c05b810b08963e02032c00f0171010e8b482130042031444c80851632010c313917700364b949f3808a80b3008c109800f0c32) (ReplayFast.packedGroup 5 0x3c0018011000201a40068015000a123c009800704ee01bc17e40018006004c008800d0c5e000400a8009003201ec0ac8093001610440e2803a8017004400680090026006424780068013004c008800d002e001c004800a8027004c0024019800600440068015000a09dc0ac808f083e0eaa00bc0030022003400a800504ee01bc07283aa802b00ac007c0670005002e247810280130014008800d0bc6163400d802100510016001801b00c2007c010801700220014004800f009e0034247811c80130014008801b0042005c02c80390082002400f8047005e174c01c40098006006c030800b0132013c00440058006004400d8021002e007c030847f002a0124006862f035a002400281190032024c22082dd065e07143a6855100a6109c03540058006066c002810f011a152a00cc0030c5e005c1848119015205942c68037009600a401880410bc24512004c003001a18bc00480bb084a01a4036811900b9005e001802d0dde018c48580268023000c030804f05d1002e00180510135000e00d800b020e004400f8021002a0c244ab80af0ac615940018017020224ec048807102a9005e3a0808100122284042400b8036007c008810700420c24026805b002e02bc2b1855d0006002c00c80cf093a47cc2a3808b2842021c97240198016006c008801f00420c24057800306ca005c026801500ca03548ce8023004a002400c828522ee3b7400e83e50a0d007642c801d269a016200cc011002a005c00d801f00420c2405780030556002c06a8065233a151c01180250012022c2148365020e05ec04480190d7a4e2c03986cd04ba12fc09f83a30e3e1c843de87850066135c32081a3277a0702019c05f00aa00e2012c01f0036002c06a804d002a0094142917711b9009600a817b0aa9008e03e80448017006c008801f00420c2405780030aba158c00b805b002a45a408386f300160194176919d055201c414c854700ee150c43b808a8017004400a9169001600fc04b80710106184200bc0110aca007c03f807500490046083802300220dfc03c85088023008c174400f806e00bc018804b01fe00a2001c365002e010c02b803500064d32005c0fd0022002c00780ff00650006000803c809f07ec027408f847a0252009c23d002501be11e808e8007000c03740278246009a048c23d0121026e0fd809e812f06ac013409383f607d2046c1fb0e39022e001809c811300f458c8026810f283c01e4085847a227a041c761004d020611e87ee80ff000c9ee4079a50a00f203bc20b007901c60e8803c80d7000c785406584a6009a02dc0e7004d01660018efe80af)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30479 : (runProg 6 (evenMask 217) (s30479,get4 s30479 0) p30479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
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
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h74 h76 h84 h86 h88 h104 h106 h116 h120
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30479 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,Z7629,(R u1 Z4 1)⟩,⟨(R Z1150 u24 24),(R Z4810 u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2028 u104 104),Z5597,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3004,(R (R Z6755 u68 68) u82 82),Z3004,Z3004⟩⟩,⟨⟨Z269,Z4168,Z7774,Z269⟩,⟨Z1447,(R Z4901 u120 120),Z1447,Z1447⟩,⟨(R u48 Z2243 48),(R Z5780 u120 120),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3208,(R Z6912 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4420,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5180 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6056 u92 92),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3325,(R (R Z7186 u82 82) u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z754 79),Z4632,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u116 Z1858 116),(R Z5406 u86 86),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2744 113),(R Z6456 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,(R (R Z7333 u83 83) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3911 u86 86),(R Z7656 u92 92),(R u65 Z29 65)⟩,⟨Z1257,Z4828,Z1257,Z1257⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5656 u106 106),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 Z3051 127),(R Z6808 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z300,(R Z4274 u86 86),Z7833,Z300⟩,⟨Z1494,Z5102,Z1494,Z1494⟩,⟨(R Z2317 u47 47),(R Z5815 u120 120),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3224,Z6942,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z645 79),Z4474,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5333 u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),(R (R Z6188 u82 82) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z7218 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4686,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,Z5510,Z1923,Z1923⟩,⟨(R (R Z2802 u86 86) u120 120),Z6532,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,⟨Z3651,(R Z7411 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4010,Z7692,(R u1 Z91 1)⟩,⟨Z1290,Z4850,Z1290,Z1290⟩,⟨Z2141,(R Z5714 u120 120),Z2141,Z2141⟩,⟨(R Z3097 u52 52),(R Z6834 u68 68),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z353,Z4318,Z353,Z353⟩,⟨Z1511,Z5128,Z1511,Z1511⟩,⟨(R u48 Z2349 48),(R (R Z5851 u106 106) u120 120),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3252 127),Z6984,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z697 u10 10),Z4512,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1759 u106 106),(R Z5357 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2572 113),(R Z6230 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3500,(R Z7243 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R Z941 u20 20),Z4756,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1939 40),(R Z5544 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u49 Z2920 49),Z6584,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3739,Z7442,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4128 u86 86),Z7739,(R u65 Z225 65)⟩,⟨Z1344,(R Z4873 u120 120),Z1344,Z1344⟩,⟨(R Z2212 u47 47),Z5753,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3154 127),(R Z6862 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4366,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1539,Z5152,Z1539,Z1539⟩,⟨Z2367,(R Z5992 u68 68),Z2367,Z2367⟩,⟨(R u63 Z3269 63),Z7022,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4572,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1815,(R Z5382 u86 86),Z1815,Z1815⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z6290 u83 83),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3557,(R Z7281 u82 82),Z3557,Z3557⟩⟩,⟨⟨Z1082,(R Z4791 u86 86),Z1082,Z1082⟩,⟨(R Z1971 u104 104),(R (R Z5569 u106 106) u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2977,Z6696,Z2977,Z2977⟩,⟨Z3826,(R Z7573 u92 92),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R Z7638 u92 92),(R u1 Z9 1)⟩,⟨(R u88 Z1158 88),Z4814,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2034 40),Z5606,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3013,(R (R Z6763 u68 68) u82 82),Z3013,Z3013⟩⟩,⟨⟨Z277,(R Z4180 u120 120),Z7786,Z277⟩,⟨Z1465,(R Z5075 u86 86),Z1465,Z1465⟩,⟨(R u48 Z2253 48),(R Z5789 u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3212,(R Z6917 u83 83),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z555 79),Z4436,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1627 u24 24),(R Z5190 u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2514 49),Z6080,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R Z7191 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z761 15),Z4648,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1896,(R Z5417 u86 86),Z1896,Z1896⟩,⟨Z2766,(R Z6472 u92 92),Z2766,Z2766⟩,⟨Z3617,(R Z7343 u83 83),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3978,(R Z7665 u92 92),(R u65 Z34 65)⟩,⟨Z1265,(R Z4835 u120 120),Z1265,Z1265⟩,⟨Z2083,Z5661,Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R (R Z6819 u68 68) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4286 u86 86) u106 106),Z7842,(R u15 Z317 15)⟩,⟨Z1499,(R Z5108 u106 106),Z1499,Z1499⟩,⟨Z2327,(R Z5821 u106 106),Z2327,Z2327⟩,⟨Z3228,Z6961,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z657 79),Z4482,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5340 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6196 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,(R Z7225 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4700 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1927 40),Z5521,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2806,Z6540,Z2806,Z2806⟩,⟨Z3668,Z7422,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4018,Z7708,(R u65 Z129 65)⟩,⟨Z1297,(R Z4856 u120 120),Z1297,Z1297⟩,⟨Z2148,(R Z5722 u120 120),Z2148,Z2148⟩,⟨(R u116 Z3108 116),(R Z6839 u68 68),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u88 Z393 88),Z4334,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1515,Z5136,Z1515,Z1515⟩,⟨Z2354,(R Z5866 u120 120),Z2354,Z2354⟩,⟨(R u127 Z3256 127),Z6991,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z705,Z4524,Z705,Z705⟩,⟨Z1765,(R Z5363 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2607 49),(R (R Z6246 u83 83) u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3519,(R Z7248 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z1046,Z4760,Z1046,Z1046⟩,⟨Z1943,Z5551,Z1943,Z1943⟩,⟨(R u113 Z2940 113),Z6608,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3760,Z7452,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4136,Z7746,(R u65 Z233 65)⟩,⟨Z1356,Z4881,Z1356,Z1356⟩,⟨Z2219,Z5759,Z2219,Z2219⟩,⟨(R u127 Z3165 127),(R Z6876 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u74 Z491 74),Z4376,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1548 u86 86),Z5160,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2384,(R Z6000 u68 68),Z2384,Z2384⟩,⟨(R u63 Z3273 63),Z7029,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4588,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1820,(R (R Z5387 u86 86) u120 120),Z1820,Z1820⟩,⟨Z2700,Z6312,Z2700,Z2700⟩,⟨Z3575,(R Z7286 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z1086,(R (R Z4796 u86 86) u120 120),Z1086,Z1086⟩,⟨Z1975,(R Z5574 u120 120),Z1975,Z1975⟩,⟨Z2983,(R Z6716 u68 68),Z2983,Z2983⟩,⟨Z3831,Z7583,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R Z7643 u92 92),(R u65 Z20 65)⟩,⟨(R Z1181 u83 83),Z4818,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5622 u120 120),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R Z3017 u106 106),(R (R Z6781 u68 68) u92 92),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z288,(R Z4258 u86 86),Z7793,Z288⟩,⟨Z1478,(R Z5079 u86 86),Z1478,Z1478⟩,⟨Z2276,(R Z5796 u106 106),Z2276,Z2276⟩,⟨Z3216,(R Z6930 u83 83),Z3216,Z3216⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4448,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨(R Z1631 u24 24),(R Z5315 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2526 113),Z6100,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,(R Z7196 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4656 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1905,Z5438,Z1905,Z1905⟩,⟨Z2773,(R Z6488 u92 92),Z2773,Z2773⟩,⟨Z3632,(R Z7352 u83 83),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R Z7677 u92 92),(R u1 Z39 1)⟩,⟨Z1274,Z4839,Z1274,Z1274⟩,⟨(R Z2130 u106 106),(R Z5684 u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3075,(R (R Z6824 u68 68) u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z334 79),(R Z4294 u86 86),Z7851,(R u79 Z334 79)⟩,⟨Z1503,Z5115,Z1503,Z1503⟩,⟨Z2339,Z5831,Z2339,Z2339⟩,⟨(R u63 Z3234 63),(R Z6971 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z669,Z4490,Z669,Z669⟩,⟨Z1730,(R (R Z5345 u86 86) u106 106),Z1730,Z1730⟩,⟨(R u49 Z2547 49),(R Z6210 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,(R (R Z7230 u82 82) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R Z887 u20 20),(R Z4722 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1931,Z5530,Z1931,Z1931⟩,⟨(R u127 Z2846 127),Z6554,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3710,(R Z7430 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4030,Z7723,(R Z164 u20 20)⟩,⟨Z1306,Z4860,Z1306,Z1306⟩,⟨(R Z2158 u10 10),(R (R Z5735 u106 106) u120 120),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3120 u92 92),(R Z6846 u68 68),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4342 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1519,Z5140,Z1519,Z1519⟩,⟨(R u48 Z2359 48),(R (R Z5962 u68 68) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3260 127),Z6996,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4542 u120 120),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1798,(R (R Z5370 u86 86) u120 120),Z1798,Z1798⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6262 u83 83),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3528,(R Z7253 u82 82),Z3528,Z3528⟩⟩,⟨⟨Z1064,Z4766,Z1064,Z1064⟩,⟨Z1957,Z5558,Z1957,Z1957⟩,⟨(R u113 Z2952 113),Z6628,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3765,Z7479,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z244,Z4146,Z7757,Z244⟩,⟨(R Z1390 u92 92),(R (R Z4886 u106 106) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2231,Z5766,Z2231,Z2231⟩,⟨Z3195,(R (R Z6901 u82 82) u83 83),Z3195,Z3195⟩⟩,⟨⟨(R u74 Z502 74),(R Z4396 u106 106),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1552 u86 86),(R Z5165 u106 106),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6016 u68 68),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3297 127),Z7036,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4600,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1827,(R Z5392 u86 86),Z1827,Z1827⟩,⟨(R u49 Z2719 49),(R Z6404 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3585,(R Z7294 u83 83),Z3585,Z3585⟩⟩,⟨⟨Z1096,Z4801,Z1096,Z1096⟩,⟨(R u40 Z1980 40),(R Z5584 u120 120),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2988,(R Z6726 u68 68),Z2988,Z2988⟩,⟨Z3847,Z7595,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R Z7648 u92 92),(R u65 Z24 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R Z4823 u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5641,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u63 Z3037 63),(R Z6791 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4266 u86 86),Z7808,(R Z296 u86 86)⟩,⟨Z1482,(R Z5087 u86 86),Z1482,Z1482⟩,⟨(R (R Z2289 u106 106) u112 112),Z5805,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3220,Z6936,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z622 15),Z4462,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,(R Z5328 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2530 113),(R Z6176 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R Z7201 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4668 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1918,(R Z5496 u120 120),Z1918,Z1918⟩,⟨Z2787,Z6496,Z2787,Z2787⟩,⟨Z3639,(R Z7388 u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4002,(R Z7687 u92 92),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1286,(R Z4846 u120 120),Z1286,Z1286⟩,⟨Z2135,(R Z5706 u120 120),Z2135,Z2135⟩,⟨(R Z3093 u52 52),(R Z6829 u68 68),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4306 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1507,Z5122,Z1507,Z1507⟩,⟨Z2344,(R Z5841 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3248 127),(R Z6978 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z693 u10 10),(R Z4502 u120 120),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1736,(R Z5352 u86 86),Z1736,Z1736⟩,⟨(R u49 Z2551 49),(R Z6218 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3493,(R (R Z7237 u82 82) u92 92),Z3493,Z3493⟩⟩,⟨⟨Z935,Z4732,Z935,Z935⟩,⟨(R u40 Z1935 40),(R Z5539 u120 120),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2852 127),Z6566,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3722,Z7435,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4042,Z7729,(R u1 Z200 1)⟩,⟨(R u74 Z1333 74),Z4866,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2189,Z5741,Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z6854 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4352,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1530,Z5146,Z1530,Z1530⟩,⟨(R u48 Z2363 48),(R (R Z5984 u68 68) u92 92),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3265 63),Z7007,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4558,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,(R (R Z5375 u86 86) u106 106),Z1809,Z1809⟩,⟨(R u116 Z2681 116),(R Z6278 u83 83),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3540,(R Z7264 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R Z1072 u86 86),(R Z4786 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1967,(R Z5563 u120 120),Z1967,Z1967⟩,⟨(R u113 Z2958 113),Z6672,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3810,Z7488,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z261,Z4160,Z7762,Z261⟩,⟨Z1401,Z4892,Z1401,Z1401⟩,⟨Z2238,(R Z5772 u106 106),Z2238,Z2238⟩,⟨Z3199,(R Z6906 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z530 15),(R Z4410 u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5173 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R (R Z7177 u82 82) u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z750 79),Z4618,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1836 40),(R (R (R Z5400 u86 86) u106 106) u120 120),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2733 113),Z6436,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3591,(R Z7305 u83 83),Z3591,Z3591⟩⟩,⟨⟨(R Z1102 u24 24),Z4805,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2022,Z5589,Z2022,Z2022⟩,⟨Z2992,(R (R Z6751 u68 68) u82 82),Z2992,Z2992⟩,⟨Z3858,Z7611,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,Z7632,(R u1 Z5 1)⟩,⟨(R Z1151 u24 24),Z4811,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2029,Z5599,Z2029,Z2029⟩,⟨Z3006,(R (R Z6758 u68 68) u82 82),Z3006,Z3006⟩⟩,⟨⟨Z270,Z4170,Z7775,Z270⟩,⟨Z1452,(R Z4902 u120 120),Z1452,Z1452⟩,⟨Z2245,(R Z5786 u120 120),Z2245,Z2245⟩,⟨Z3209,(R Z6913 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4422,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5181,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),Z6062,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,(R (R Z7187 u82 82) u83 83),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z755 79),(R Z4638 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5409 u86 86) u120 120),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2745 113),(R Z6460 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3614,(R (R Z7338 u83 83) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3927,(R Z7659 u92 92),(R u65 Z30 65)⟩,⟨Z1259,Z4829,Z1259,Z1259⟩,⟨(R u40 Z2049 40),Z5657,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3056 127),(R Z6816 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4276 u86 86),Z7835,(R u15 Z308 15)⟩,⟨Z1495,Z5103,Z1495,Z1495⟩,⟨(R Z2318 u47 47),(R Z5817 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3225,Z6944,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z646 79),Z4476,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5337 u86 86) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6190 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3454,(R Z7219 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4688,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1924,(R Z5514 u106 106),Z1924,Z1924⟩,⟨(R (R Z2803 u86 86) u120 120),Z6534,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,⟨Z3661,Z7412,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4012,Z7693,(R u1 Z92 1)⟩,⟨Z1292,Z4851,Z1292,Z1292⟩,⟨Z2142,Z5716,Z2142,Z2142⟩,⟨(R u116 Z3099 116),(R Z6835 u68 68),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u40 Z366 40),Z4320,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1512,Z5129,Z1512,Z1512⟩,⟨(R u48 Z2350 48),Z5855,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3253 127),Z6987,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u74 Z702 74),Z4514,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1761,(R (R Z5360 u86 86) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2573 113),(R Z6232 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3505,(R Z7244 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z1023,Z4757,Z1023,Z1023⟩,⟨(R u40 Z1940 40),(R Z5548 u120 120),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u49 Z2921 49),Z6588,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3756,Z7443,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4130,Z7740,(R u65 Z226 65)⟩,⟨Z1349,Z4874,Z1349,Z1349⟩,⟨(R Z2214 u47 47),(R Z5754 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3162 127),(R Z6870 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4368,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1542,(R Z5154 u120 120),Z1542,Z1542⟩,⟨Z2368,(R Z5994 u68 68),Z2368,Z2368⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7023,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4578 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,(R (R Z5383 u86 86) u106 106),Z1817,Z1817⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z6292 u83 83),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3559,(R Z7282 u82 82),Z3559,Z3559⟩⟩,⟨⟨Z1083,(R (R Z4792 u86 86) u106 106),Z1083,Z1083⟩,⟨(R Z1972 u104 104),(R Z5570 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2978,Z6700,Z2978,Z2978⟩,⟨Z3827,(R Z7574 u92 92),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R Z7639 u92 92),(R u1 Z12 1)⟩,⟨(R u88 Z1159 88),Z4815,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5608,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R Z3014 u106 106),(R (R (R Z6767 u68 68) u83 83) u92 92),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z282,Z4186,Z7787,Z282⟩,⟨Z1468,(R Z5076 u86 86),Z1468,Z1468⟩,⟨(R u48 Z2254 48),Z5791,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3213,(R Z6921 u83 83),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z556 79),Z4440,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1628 u24 24),(R Z5191 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2515 49),Z6084,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,(R Z7192 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4650 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1899,(R Z5424 u106 106),Z1899,Z1899⟩,⟨Z2767,(R Z6474 u92 92),Z2767,Z2767⟩,⟨Z3618,(R Z7347 u83 83),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3980,(R Z7666 u92 92),Z35⟩,⟨Z1267,Z4836,Z1267,Z1267⟩,⟨Z2084,Z5662,Z2084,Z2084⟩,⟨(R u127 Z3063 127),(R (R Z6820 u68 68) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4288 u86 86) u106 106),Z7844,(R u15 Z320 15)⟩,⟨Z1500,(R Z5112 u120 120),Z1500,Z1500⟩,⟨Z2328,(R Z5822 u106 106),Z2328,Z2328⟩,⟨Z3229,Z6966,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z658 79),Z4484,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R Z5341 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2540 113),(R Z6200 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,(R Z7226 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4702,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1928 40),Z5522,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u63 Z2814 63),Z6546,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3691,(R Z7423 u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4020,Z7710,(R (R Z139 u68 68) u83 83)⟩,⟨Z1299,Z4857,Z1299,Z1299⟩,⟨Z2150,Z5723,Z2150,Z2150⟩,⟨Z3109,(R Z6842 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4336,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1516,Z5137,Z1516,Z1516⟩,⟨Z2355,(R Z5867 u120 120),Z2355,Z2355⟩,⟨(R u127 Z3257 127),Z6992,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4526 u106 106),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1788,(R Z5364 u86 86),Z1788,Z1788⟩,⟨(R u49 Z2609 49),(R Z6250 u83 83),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3521,(R Z7249 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z1048,(R Z4761 u106 106),Z1048,Z1048⟩,⟨Z1944,(R Z5552 u106 106),Z1944,Z1944⟩,⟨(R u113 Z2943 113),Z6612,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3762,Z7459,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4138,Z7747,(R u65 Z237 65)⟩,⟨Z1364,Z4882,Z1364,Z1364⟩,⟨Z2223,(R Z5761 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3166 127),(R Z6879 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4378,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1549,(R Z5162 u120 120),Z1549,Z1549⟩,⟨Z2394,(R Z6006 u68 68),Z2394,Z2394⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7030,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4590,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1822,(R Z5388 u86 86),Z1822,Z1822⟩,⟨(R u49 Z2705 49),Z6336,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3578,(R Z7288 u82 82),Z3578,Z3578⟩⟩,⟨⟨Z1093,(R Z4797 u86 86),Z1093,Z1093⟩,⟨(R Z1976 u104 104),Z5575,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2984,(R (R Z6719 u68 68) u92 92),Z2984,Z2984⟩,⟨Z3832,Z7584,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R Z7644 u92 92),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4819 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z2040 40),(R Z5633 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3018,(R Z6782 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z291,(R Z4259 u86 86),Z7796,Z291⟩,⟨Z1479,(R (R Z5081 u86 86) u106 106),Z1479,Z1479⟩,⟨(R u76 Z2277 76),(R Z5797 u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3217,Z6933,Z3217,Z3217⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z4452,(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R u88 Z1646 88),(R Z5316 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2527 113),(R (R Z6170 u82 82) u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3373,(R Z7197 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4662 u106 106) u120 120),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1906,(R Z5451 u120 120),Z1906,Z1906⟩,⟨Z2774,(R Z6490 u92 92),Z2774,Z2774⟩,⟨Z3633,(R Z7353 u83 83),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3994,(R Z7680 u92 92),(R u1 Z41 1)⟩,⟨Z1282,Z4840,Z1282,Z1282⟩,⟨(R Z2131 u106 106),(R (R Z5690 u106 106) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3084,(R (R Z6825 u68 68) u92 92),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z335 79),(R Z4296 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1504,Z5116,Z1504,Z1504⟩,⟨Z2341,(R Z5835 u120 120),Z2341,Z2341⟩,⟨(R u63 Z3237 63),(R Z6972 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,Z4492,Z671,Z671⟩,⟨Z1733,(R Z5346 u86 86),Z1733,Z1733⟩,⟨(R u49 Z2548 49),(R Z6212 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3488,(R (R Z7233 u82 82) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R Z888 u20 20),(R Z4724 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1932,(R Z5535 u106 106),Z1932,Z1932⟩,⟨(R u127 Z2847 127),Z6556,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3716,(R Z7432 u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4032,Z7725,(R (R Z165 u12 12) u20 20)⟩,⟨(R u74 Z1320 74),(R Z4861 u106 106),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R Z2159 u10 10),(R Z5736 u106 106),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3124,(R Z6847 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4344 u106 106),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1520,(R Z5141 u106 106),Z1520,Z1520⟩,⟨(R u48 Z2360 48),(R (R Z5964 u68 68) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3261 127),Z6997,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4544 u120 120),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1799,(R Z5371 u86 86),Z1799,Z1799⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6270 u83 83),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3531,(R Z7255 u82 82),Z3531,Z3531⟩⟩,⟨⟨Z1065,Z4767,Z1065,Z1065⟩,⟨Z1958,(R Z5559 u106 106),Z1958,Z1958⟩,⟨(R u113 Z2953 113),Z6656,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3771,Z7481,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z247,Z4150,Z7758,Z247⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z4887 u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2235,(R Z5768 u106 106),Z2235,Z2235⟩,⟨Z3196,(R Z6902 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z4400,(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨Z1553,Z5167,Z1553,Z1553⟩,⟨(R Z2399 u106 106),(R Z6024 u68 68),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z7173 u82 82) u83 83),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z747 79),Z4604,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1829 40),(R (R Z5394 u86 86) u120 120),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2727 113),Z6408,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3586,(R (R Z7295 u83 83) u92 92),Z3586,Z3586⟩⟩,⟨⟨(R Z1097 u24 24),Z4802,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2015,(R Z5585 u120 120),Z2015,Z2015⟩,⟨Z2989,(R Z6729 u68 68),Z2989,Z2989⟩,⟨Z3848,Z7596,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R Z7650 u92 92),(R u65 Z25 65)⟩,⟨Z1235,Z4824,Z1235,Z1235⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5650 u120 120),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z3045 127),(R Z6792 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4267 u86 86),Z7813,(R Z297 u86 86)⟩,⟨Z1483,Z5089,Z1483,Z1483⟩,⟨Z2295,(R Z5808 u120 120),Z2295,Z2295⟩,⟨Z3221,Z6937,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z630 15),Z4466,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5329 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6182 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R (R Z7215 u82 82) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4672 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1919,(R Z5506 u120 120),Z1919,Z1919⟩,⟨Z2796,Z6504,Z2796,Z2796⟩,⟨Z3641,(R Z7390 u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,Z7688,(R u65 Z68 65)⟩,⟨Z1287,Z4847,Z1287,Z1287⟩,⟨Z2137,Z5708,Z2137,Z2137⟩,⟨Z3094,(R Z6830 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z344 79),(R Z4308 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1508,(R Z5124 u120 120),Z1508,Z1508⟩,⟨Z2345,(R (R Z5844 u106 106) u120 120),Z2345,Z2345⟩,⟨(R u127 Z3249 127),(R Z6980 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4504 u120 120),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1737,(R Z5353 u86 86),Z1737,Z1737⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6220 u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3495,(R Z7238 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z936,(R Z4752 u86 86),Z936,Z936⟩,⟨(R u40 Z1936 40),Z5540,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2855 u120 120),Z6568,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3724,Z7438,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4044,Z7732,(R u1 Z201 1)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4867,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2193,(R Z5744 u120 120),Z2193,Z2193⟩,⟨(R u127 Z3151 127),(R Z6855 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4358 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1533,Z5147,Z1533,Z1533⟩,⟨(R u48 Z2364 48),(R Z5986 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3266 63),Z7012,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4560,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1812,(R (R Z5379 u86 86) u120 120),Z1812,Z1812⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6280 u83 83),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3542,(R Z7271 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R Z1074 u86 86),(R Z4788 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1968,Z5564,Z1968,Z1968⟩,⟨Z2961,Z6676,Z2961,Z2961⟩,⟨Z3813,(R Z7567 u92 92),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z262,(R Z4162 u106 106),Z7764,Z262⟩,⟨Z1407,Z4893,Z1407,Z1407⟩,⟨Z2240,(R Z5773 u106 106),Z2240,Z2240⟩,⟨Z3200,(R Z6907 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),Z4414,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5175 u106 106) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R (R Z7178 u82 82) u83 83),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),Z4620,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1846,(R (R Z5401 u86 86) u106 106),Z1846,Z1846⟩,⟨(R u113 Z2738 113),Z6448,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3594,(R (R Z7320 u83 83) u92 92),Z3594,Z3594⟩⟩,⟨⟨Z1129,(R Z4806 u106 106),Z1129,Z1129⟩,⟨(R Z2024 u104 104),(R Z5591 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2995,(R (R (R Z6752 u68 68) u82 82) u92 92),Z2995,Z2995⟩,⟨Z3859,Z7623,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R Z7633 u92 92),(R u1 Z6 1)⟩,⟨(R Z1153 u24 24),Z4812,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5601 u106 106),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z3009,(R (R Z6759 u68 68) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z272,Z4172,Z7783,Z272⟩,⟨Z1456,Z4903,Z1456,Z1456⟩,⟨(R u48 Z2247 48),(R Z5787 u120 120),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3210,(R Z6915 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z550 79),Z4426,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,(R Z5184 u120 120),Z1606,Z1606⟩,⟨(R u49 Z2510 49),Z6064,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R Z7189 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z757 79),(R Z4640 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R (R Z5415 u86 86) u120 120),Z1871,Z1871⟩,⟨Z2750,(R Z6464 u92 92),Z2750,Z2750⟩,⟨Z3615,(R (R Z7339 u83 83) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3938,(R Z7662 u92 92),(R u65 Z31 65)⟩,⟨Z1260,(R Z4831 u106 106),Z1260,Z1260⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5658,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z3057 127),(R Z6817 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4278 u86 86),Z7836,(R u15 Z309 15)⟩,⟨Z1496,Z5104,Z1496,Z1496⟩,⟨(R Z2319 u47 47),(R Z5818 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3226,Z6945,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z647 79),Z4478,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5338 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6192 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,(R Z7222 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4692,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1925 40),Z5515,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2804 u86 86),Z6536,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3663,Z7413,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4014,Z7695,(R u1 Z104 1)⟩,⟨Z1293,(R Z4852 u106 106),Z1293,Z1293⟩,⟨Z2144,Z5717,Z2144,Z2144⟩,⟨Z3100,(R Z6837 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R Z374 u24 24),Z4322,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1513,(R Z5131 u106 106),Z1513,Z1513⟩,⟨(R u48 Z2351 48),(R Z5860 u120 120),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3254 127),Z6988,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u74 Z703 74),Z4518,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1762 u106 106),(R Z5361 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2575 113),(R Z6234 u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3506,(R Z7246 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z1025,Z4758,Z1025,Z1025⟩,⟨Z1941,Z5549,Z1941,Z1941⟩,⟨(R u49 Z2927 49),Z6597,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3758,Z7448,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4132,Z7742,(R u65 Z227 65)⟩,⟨Z1350,(R Z4876 u106 106),Z1350,Z1350⟩,⟨Z2217,Z5755,Z2217,Z2217⟩,⟨(R u127 Z3163 127),(R Z6872 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4370,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1545,Z5156,Z1545,Z1545⟩,⟨Z2382,(R Z5996 u68 68),Z2382,Z2382⟩,⟨(R u63 Z3271 63),Z7026,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4580 u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1818,(R Z5384 u86 86),Z1818,Z1818⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z6304 u92 92),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3560,(R Z7283 u82 82),Z3560,Z3560⟩⟩,⟨⟨Z1084,(R Z4793 u86 86),Z1084,Z1084⟩,⟨(R Z1973 u104 104),(R Z5571 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2980,Z6712,Z2980,Z2980⟩,⟨Z3828,(R Z7576 u92 92),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R Z7641 u92 92),(R u1 Z18 1)⟩,⟨(R u88 Z1165 88),Z4816,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z2036 40),(R Z5610 u106 106),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z3015 u106 106),(R (R Z6768 u68 68) u83 83),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z284,Z4188,Z7789,Z284⟩,⟨Z1470,(R Z5077 u86 86),Z1470,Z1470⟩,⟨Z2256,(R Z5793 u120 120),Z2256,Z2256⟩,⟨Z3214,(R Z6922 u83 83),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z557 79),(R Z4442 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1629,(R Z5313 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2524 49),Z6088,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3355,(R Z7193 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z766 15),(R Z4652 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1900,(R Z5428 u120 120),Z1900,Z1900⟩,⟨Z2768,(R Z6476 u92 92),Z2768,Z2768⟩,⟨Z3619,(R Z7349 u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3986 u86 86),(R Z7673 u92 92),(R u1 Z36 1)⟩,⟨Z1268,Z4837,Z1268,Z1268⟩,⟨Z2087,(R Z5669 u120 120),Z2087,Z2087⟩,⟨Z3068,(R (R Z6821 u68 68) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z328 79),(R Z4290 u86 86),Z7845,(R u79 Z328 79)⟩,⟨Z1501,Z5113,Z1501,Z1501⟩,⟨Z2329,Z5826,Z2329,Z2329⟩,⟨(R u63 Z3232 63),Z6969,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4486 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1723,(R Z5342 u86 86),Z1723,Z1723⟩,⟨Z2541,(R Z6202 u82 82),Z2541,Z2541⟩,⟨Z3462,(R (R Z7227 u82 82) u92 92),Z3462,Z3462⟩⟩,⟨⟨(R Z885 u20 20),Z4706,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1929,(R Z5525 u106 106),Z1929,Z1929⟩,⟨(R u63 Z2815 63),Z6548,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3701,(R Z7424 u92 92),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4024 u106 106),Z7721,(R (R Z162 u12 12) u20 20)⟩,⟨Z1301,Z4858,Z1301,Z1301⟩,⟨Z2153,(R Z5729 u120 120),Z2153,Z2153⟩,⟨(R u116 Z3111 116),(R Z6843 u68 68),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z406,Z4338,Z406,Z406⟩,⟨Z1517,Z5138,Z1517,Z1517⟩,⟨Z2356,(R Z5872 u120 120),Z2356,Z2356⟩,⟨(R u127 Z3258 127),Z6993,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u74 Z710 74),Z4530,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1796,(R (R Z5366 u86 86) u106 106),Z1796,Z1796⟩,⟨(R u49 Z2610 49),(R Z6254 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,(R Z7251 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z1049,Z4762,Z1049,Z1049⟩,⟨Z1955,(R Z5556 u120 120),Z1955,Z1955⟩,⟨(R u113 Z2946 113),Z6616,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3763,Z7475,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4142,Z7754,(R u65 Z238 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z4883 u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2224,Z5763,Z2224,Z2224⟩,⟨Z3177,(R Z6880 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4386,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R Z1550 u86 86),Z5163,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6008 u68 68),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3291 127),Z7032,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4592,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1823 40),(R (R Z5390 u86 86) u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2706 49),Z6348,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3579,(R Z7289 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z1094,(R Z4798 u86 86),Z1094,Z1094⟩,⟨Z1977,(R Z5578 u120 120),Z1977,Z1977⟩,⟨Z2986,(R Z6720 u68 68),Z2986,Z2986⟩,⟨Z3842,Z7586,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R Z7646 u92 92),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4820,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R (R Z5635 u106 106) u120 120),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u63 Z3024 63),(R Z6783 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4262 u86 86),Z7804,(R Z294 u86 86)⟩,⟨Z1480,(R (R Z5085 u86 86) u120 120),Z1480,Z1480⟩,⟨(R u76 Z2278 76),(R (R Z5799 u106 106) u120 120),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3218,(R Z6934 u92 92),Z3218,Z3218⟩⟩,⟨⟨Z618,(R Z4458 u120 120),Z618,Z618⟩,⟨(R u88 Z1647 88),(R (R Z5324 u86 86) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2528 113),(R (R Z6172 u82 82) u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R Z7198 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4664 u106 106) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,(R Z5470 u120 120),Z1911,Z1911⟩,⟨Z2776,(R Z6492 u92 92),Z2776,Z2776⟩,⟨Z3635,(R Z7360 u83 83),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3998,(R Z7681 u92 92),(R u1 Z42 1)⟩,⟨Z1283,Z4841,Z1283,Z1283⟩,⟨(R Z2133 u106 106),(R Z5692 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,(R (R Z6827 u68 68) u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4302 u86 86) u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1505,Z5118,Z1505,Z1505⟩,⟨Z2342,(R Z5836 u120 120),Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R Z6974 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z691,Z4494,Z691,Z691⟩,⟨Z1734,(R (R Z5349 u86 86) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2549 49),(R Z6214 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,(R (R Z7234 u82 82) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z889,(R Z4726 u120 120),Z889,Z889⟩,⟨Z1933,Z5536,Z1933,Z1933⟩,⟨(R u127 Z2849 127),Z6562,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3718,(R Z7433 u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z4038 u120 120),Z7726,(R (R Z167 u12 12) u20 20)⟩,⟨Z1321,Z4863,Z1321,Z1321⟩,⟨(R Z2161 u10 10),(R Z5737 u106 106),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u63 Z3127 63),(R Z6850 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4348,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1527,Z5142,Z1527,Z1527⟩,⟨(R u48 Z2361 48),(R (R Z5966 u68 68) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3263 127),Z6999,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z717,Z4546,Z717,Z717⟩,⟨Z1800,(R Z5372 u86 86),Z1800,Z1800⟩,⟨(R u113 Z2632 113),(R Z6272 u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R Z7256 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R Z1070 u86 86),(R Z4784 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1959,Z5560,Z1959,Z1959⟩,⟨(R u113 Z2955 113),Z6660,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3773,Z7484,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z249,Z4154,Z7759,Z249⟩,⟨Z1395,(R Z4888 u106 106),Z1395,Z1395⟩,⟨Z2236,(R Z5769 u106 106),Z2236,Z2236⟩,⟨Z3197,(R Z6904 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z512,Z4402,Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5169 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6026 u68 68),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3317,(R (R Z7175 u82 82) u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z748 79),(R Z4610 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1831 40),(R (R Z5397 u86 86) u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2731 113),Z6410,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3587,(R Z7296 u83 83),Z3587,Z3587⟩⟩,⟨⟨(R Z1098 u24 24),Z4803,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2016,Z5586,Z2016,Z2016⟩,⟨Z2990,(R Z6730 u68 68),Z2990,Z2990⟩,⟨Z3849,Z7603,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R Z7651 u92 92),(R u65 Z26 65)⟩,⟨Z1236,Z4825,Z1236,Z1236⟩,⟨(R u40 Z2046 40),(R Z5651 u120 120),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3049 127),(R (R Z6806 u68 68) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4268 u86 86),Z7814,(R Z298 u86 86)⟩,⟨Z1490,Z5091,Z1490,Z1490⟩,⟨Z2300,Z5810,Z2300,Z2300⟩,⟨Z3222,Z6940,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z632 15),Z4468,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5330 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6184 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R Z7216 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z792 79),Z4676,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1920,(R Z5507 u120 120),Z1920,Z1920⟩,⟨(R Z2800 u120 120),Z6518,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3642,(R Z7393 u83 83),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4006,Z7689,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1288,Z4848,Z1288,Z1288⟩,⟨Z2138,Z5709,Z2138,Z2138⟩,⟨(R Z3095 u52 52),(R Z6831 u68 68),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4310 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1509,Z5125,Z1509,Z1509⟩,⟨Z2347,(R Z5846 u106 106),Z2347,Z2347⟩,⟨(R u127 Z3250 127),(R Z6981 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,Z4506,Z695,Z695⟩,⟨Z1750,(R Z5354 u86 86),Z1750,Z1750⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6226 u82 82),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3496,(R Z7239 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R Z938 u20 20),Z4753,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z1937 40),Z5542,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6572,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3733,Z7439,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4046,Z7736,(R u1 Z213 1)⟩,⟨Z1341,Z4868,Z1341,Z1341⟩,⟨(R Z2210 u47 47),(R Z5750 u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3152 127),(R Z6858 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4360 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1536,Z5149,Z1536,Z1536⟩,⟨Z2365,(R Z5988 u68 68),Z2365,Z2365⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7014,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4564 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1813,(R Z5380 u86 86),Z1813,Z1813⟩,⟨(R u116 (R u84 Z2683 84) 116),(R Z6286 u83 83),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3543,(R Z7278 u82 82),Z3543,Z3543⟩⟩,⟨⟨Z1075,(R Z4789 u86 86),Z1075,Z1075⟩,⟨Z1969,(R Z5566 u106 106),Z1969,Z1969⟩,⟨Z2965,Z6684,Z2965,Z2965⟩,⟨Z3816,(R Z7568 u92 92),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z263,(R Z4164 u106 106),Z7765,Z263⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z4895 u120 120),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2241,(R Z5776 u120 120),Z2241,Z2241⟩,⟨Z3201,(R Z6908 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4416,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5176 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6038 u83 83),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3321,(R (R Z7179 u82 82) u83 83),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z752 79),(R Z4624 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u116 Z1847 116),(R (R Z5402 u86 86) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2739 113),(R Z6452 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3595,(R Z7331 u83 83),Z3595,Z3595⟩⟩,⟨⟨Z1141,Z4807,Z1141,Z1141⟩,⟨(R Z2025 u104 104),Z5593,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2998,(R (R Z6753 u68 68) u82 82),Z2998,Z2998⟩,⟨Z3860,Z7625,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R Z7637 u92 92),(R u1 Z8 1)⟩,⟨(R Z1154 u24 24),Z4813,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2033 40),(R Z5605 u120 120),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z3012 u106 106),(R (R Z6762 u68 68) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z275,(R Z4178 u120 120),Z7785,Z275⟩,⟨Z1464,(R Z5074 u86 86),Z1464,Z1464⟩,⟨(R u48 Z2248 48),Z5788,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R Z6916 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z551 79),Z4434,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1625,Z5186,Z1625,Z1625⟩,⟨(R u49 Z2511 49),Z6072,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R (R Z7190 u82 82) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z760 15),Z4644,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1894,(R (R Z5416 u86 86) u120 120),Z1894,Z1894⟩,⟨Z2753,(R Z6470 u92 92),Z2753,Z2753⟩,⟨Z3616,(R (R Z7342 u83 83) u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3971,(R Z7663 u92 92),(R u65 Z32 65)⟩,⟨Z1262,Z4832,Z1262,Z1262⟩,⟨(R u40 Z2053 40),(R Z5660 u120 120),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3061 127),(R (R Z6818 u68 68) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4280 u86 86),Z7839,(R u15 Z314 15)⟩,⟨Z1497,Z5105,Z1497,Z1497⟩,⟨Z2326,(R (R Z5820 u106 106) u120 120),Z2326,Z2326⟩,⟨Z3227,(R Z6959 u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z648 79),Z4480,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5339 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6194 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,(R Z7223 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4698 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1926 40),(R Z5518 u120 120),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6538,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3665,Z7421,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,Z7696,(R u65 Z127 65)⟩,⟨Z1295,Z4854,Z1295,Z1295⟩,⟨Z2147,Z5719,Z2147,Z2147⟩,⟨(R u116 Z3105 116),(R Z6838 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u88 Z382 88),Z4326,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1514,(R Z5135 u120 120),Z1514,Z1514⟩,⟨(R u48 Z2352 48),(R Z5861 u120 120),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3255 127),Z6990,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u74 Z704 74),Z4522,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1763 u106 106),(R Z5362 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2594,(R Z6242 u83 83),Z2594,Z2594⟩,⟨Z3517,(R Z7247 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z1038,Z4759,Z1038,Z1038⟩,⟨Z1942,Z5550,Z1942,Z1942⟩,⟨(R u49 Z2932 49),Z6600,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3759,Z7451,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4134,Z7744,(R u65 Z232 65)⟩,⟨Z1355,(R Z4880 u120 120),Z1355,Z1355⟩,⟨Z2218,(R Z5758 u120 120),Z2218,Z2218⟩,⟨(R u127 Z3164 127),(R Z6873 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4374,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨(R Z1547 u86 86),(R Z5158 u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2383,(R Z5998 u68 68),Z2383,Z2383⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7027,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4586,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1819 40),(R Z5385 u86 86),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R u116 Z2694 116) u120 120),Z6310,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,⟨Z3572,(R Z7285 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z1085,(R Z4794 u86 86),Z1085,Z1085⟩,⟨(R Z1974 u104 104),Z5572,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2981,(R (R Z6714 u68 68) u82 82),Z2981,Z2981⟩,⟨Z3830,(R Z7577 u92 92),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R Z7642 u92 92),(R u65 Z19 65)⟩,⟨Z1171,Z4817,Z1171,Z1171⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5614 u120 120),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R Z3016 u106 106),(R (R Z6769 u68 68) u83 83),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z286,(R Z4254 u86 86),Z7792,Z286⟩,⟨Z1471,(R Z5078 u86 86),Z1471,Z1471⟩,⟨(R u48 Z2259 48),Z5794,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3215,(R Z6927 u83 83),Z3215,Z3215⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),(R Z4444 u106 106),(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R Z1630 u24 24),(R Z5314 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2525 113),Z6096,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R Z7194 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4654 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1901,Z5431,Z1901,Z1901⟩,⟨Z2769,(R Z6480 u92 92),Z2769,Z2769⟩,⟨Z3620,(R Z7351 u83 83),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3988 u86 86),(R Z7674 u92 92),(R u1 Z38 1)⟩,⟨Z1271,Z4838,Z1271,Z1271⟩,⟨Z2108,Z5671,Z2108,Z2108⟩,⟨Z3071,(R (R Z6823 u68 68) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z331 79),(R Z4292 u86 86),Z7848,(R u79 Z331 79)⟩,⟨Z1502,Z5114,Z1502,Z1502⟩,⟨Z2330,(R Z5829 u120 120),Z2330,Z2330⟩,⟨(R u63 Z3233 63),Z6970,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4488 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1729,(R Z5343 u86 86),Z1729,Z1729⟩,⟨(R u49 Z2546 49),(R Z6204 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,(R (R Z7228 u82 82) u92 92),Z3465,Z3465⟩⟩,⟨⟨(R Z886 u20 20),Z4708,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1930,(R Z5529 u120 120),Z1930,Z1930⟩,⟨(R u63 Z2826 63),Z6552,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3704,(R Z7429 u92 92),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4028,Z7722,(R Z163 u12 12)⟩,⟨Z1303,Z4859,Z1303,Z1303⟩,⟨Z2157,Z5730,Z2157,Z2157⟩,⟨(R u116 Z3114 116),(R Z6844 u68 68),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u1 Z420 1),Z4340,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1518,Z5139,Z1518,Z1518⟩,⟨Z2358,(R Z5956 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3259 127),Z6995,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u74 Z714 74),Z4534,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1797,(R Z5367 u86 86),Z1797,Z1797⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6258 u83 83),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3527,(R Z7252 u82 82),Z3527,Z3527⟩⟩,⟨⟨Z1063,(R Z4765 u120 120),Z1063,Z1063⟩,⟨Z1956,Z5557,Z1956,Z1956⟩,⟨(R u113 Z2947 113),Z6624,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3764,Z7477,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4144,Z7755,(R u65 Z239 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z4884 u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2229,(R Z5765 u120 120),Z2229,Z2229⟩,⟨Z3194,(R Z6883 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4388,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨(R Z1551 u86 86),Z5164,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6012 u68 68),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3294 127),Z7033,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4596 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1825 40),(R Z5391 u86 86),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2707 49),(R Z6402 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3581,(R Z7292 u82 82),Z3581,Z3581⟩⟩,⟨⟨Z1095,Z4799,Z1095,Z1095⟩,⟨(R u40 Z1978 40),Z5579,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2987,(R Z6721 u68 68),Z2987,Z2987⟩,⟨Z3845,Z7587,Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R Z7647 u92 92),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4821,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u40 Z2042 40),(R Z5636 u106 106),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u63 Z3025 63),(R Z6788 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z295,(R Z4263 u86 86),Z7807,Z295⟩,⟨Z1481,(R Z5086 u86 86),Z1481,Z1481⟩,⟨(R u76 Z2288 76),(R Z5800 u106 106),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3219,Z6935,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z621 15),(R Z4460 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1655 u92 92),(R Z5327 u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2529 113),(R Z6174 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R Z7200 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z787 79),(R Z4666 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1913,(R (R Z5491 u106 106) u120 120),Z1913,Z1913⟩,⟨Z2778,Z6494,Z2778,Z2778⟩,⟨Z3637,(R Z7368 u83 83),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4000,(R Z7684 u92 92),(R u1 Z45 1)⟩,⟨Z1285,(R Z4842 u106 106),Z1285,Z1285⟩,⟨(R Z2134 u106 106),(R Z5705 u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3092 u52 52),(R (R Z6828 u68 68) u92 92),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4304 u86 86) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1506,(R Z5120 u106 106),Z1506,Z1506⟩,⟨Z2343,(R (R Z5840 u106 106) u120 120),Z2343,Z2343⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6977 u92 92),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z692 u10 10),Z4496,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1735,(R Z5350 u86 86),Z1735,Z1735⟩,⟨(R u49 Z2550 49),(R Z6216 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3491,(R (R Z7236 u82 82) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z934,(R Z4728 u120 120),Z934,Z934⟩,⟨Z1934,Z5537,Z1934,Z1934⟩,⟨(R u127 Z2850 127),Z6564,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3719,Z7434,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z194,(R Z4040 u120 120),Z7728,Z194⟩,⟨(R u74 Z1324 74),(R Z4865 u120 120),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R Z2162 u10 10),(R Z5740 u120 120),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u63 Z3128 63),(R Z6851 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4350,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1529,(R Z5145 u120 120),Z1529,Z1529⟩,⟨(R u48 Z2362 48),(R Z5970 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3264,Z7000,Z3264,Z3264⟩⟩,⟨⟨Z721,Z4550,Z721,Z721⟩,⟨Z1808,(R Z5373 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2634 113),(R Z6274 u83 83),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3538,(R Z7263 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R Z1071 u86 86),(R Z4785 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1960,Z5561,Z1960,Z1960⟩,⟨(R u113 Z2956 113),Z6668,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3774,Z7485,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z258,Z4156,Z7761,Z258⟩,⟨Z1398,(R Z4891 u120 120),Z1398,Z1398⟩,⟨Z2237,(R (R Z5771 u106 106) u120 120),Z2237,Z2237⟩,⟨Z3198,(R (R Z6905 u82 82) u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z525 15),Z4404,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5172 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6028 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z749 79),(R Z4612 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1833,(R (R Z5398 u86 86) u106 106),Z1833,Z1833⟩,⟨(R u113 Z2732 113),Z6412,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3589,(R Z7297 u83 83),Z3589,Z3589⟩⟩,⟨⟨(R Z1100 u24 24),Z4804,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2019,Z5587,Z2019,Z2019⟩,⟨Z2991,(R (R Z6749 u68 68) u82 82),Z2991,Z2991⟩,⟨Z3854,Z7604,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R Z7655 u92 92),(R u65 Z28 65)⟩,⟨Z1247,Z4827,Z1247,Z1247⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5654,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u127 Z3050 127),(R Z6807 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4270 u86 86),Z7817,(R Z299 u86 86)⟩,⟨Z1492,(R Z5099 u120 120),Z1492,Z1492⟩,⟨Z2312,(R Z5814 u120 120),Z2312,Z2312⟩,⟨Z3223,Z6941,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z634 15),Z4470,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5331 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R Z7217 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z811,(R Z4684 u120 120),Z811,Z811⟩,⟨Z1922,Z5509,Z1922,Z1922⟩,⟨(R (R Z2801 u86 86) u120 120),Z6520,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3644,(R Z7394 u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z4008,Z7691,Z88⟩,⟨Z1289,Z4849,Z1289,Z1289⟩,⟨Z2139,(R Z5710 u106 106),Z2139,Z2139⟩,⟨(R Z3096 u52 52),(R Z6833 u68 68),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z349,Z4314,Z349,Z349⟩,⟨Z1510,Z5127,Z1510,Z1510⟩,⟨Z2348,(R (R Z5850 u106 106) u120 120),Z2348,Z2348⟩,⟨(R u127 Z3251 127),Z6982,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z696 u10 10),Z4510,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1751,(R (R Z5356 u86 86) u106 106),Z1751,Z1751⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6228 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3498,(R Z7240 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R Z940 u20 20),Z4754,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1938 40),Z5543,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2912,Z6580,Z2912,Z2912⟩,⟨Z3735,Z7440,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4126 u86 86),Z7737,(R u65 Z221 65)⟩,⟨Z1343,(R Z4869 u106 106),Z1343,Z1343⟩,⟨(R Z2211 u47 47),(R Z5751 u120 120),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3153 127),(R Z6861 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4362,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1538,(R Z5150 u106 106),Z1538,Z1538⟩,⟨Z2366,(R Z5990 u68 68),Z2366,Z2366⟩,⟨(R u63 Z3268 63),Z7015,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4568,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1814,(R Z5381 u86 86),Z1814,Z1814⟩,⟨(R u116 Z2687 116),(R Z6288 u83 83),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3553,(R Z7279 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z1081,(R Z4790 u86 86),Z1081,Z1081⟩,⟨Z1970,(R Z5567 u106 106),Z1970,Z1970⟩,⟨Z2972,Z6688,Z2972,Z2972⟩,⟨Z3823,(R Z7569 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z267,Z4166,Z7768,Z267⟩,⟨(R (R Z1418 u12 12) u20 20),Z4897,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2242,Z5777,Z2242,Z2242⟩,⟨Z3203,(R Z6911 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4418,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5177 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z6040 u83 83),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3324,(R (R Z7183 u82 82) u83 83),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z753 79),Z4628,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u116 Z1852 116),(R (R Z5405 u86 86) u120 120),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2743 113),(R Z6454 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3596,(R (R Z7332 u83 83) u92 92),Z3596,Z3596⟩⟩,⟨⟨Z1142,Z4808,Z1142,Z1142⟩,⟨(R Z2027 u104 104),Z5596,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3002,(R (R Z6754 u68 68) u82 82),Z3002,Z3002⟩,⟨Z3861,Z7626,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30479 ok30479)
