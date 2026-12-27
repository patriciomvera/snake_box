import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s37925 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 7231871355800711905300) (lf 57349)) (node (lf 1315106069256880132) (lf 9298023783451228373008) (lf 9002956961756329164850) (lf 1315106069256880132)) (node (lf 13222035588) (lf 1135026961187029064) (lf 13222035588) (lf 13222035588)) (node (lf 7584194667) (lf 945864786217418822) (lf 7584194667) (lf 7584194667))) (node (node (lf 9731907717) (lf 3449251) (lf 990873289130475540) (lf 9731907717)) (node (lf 11745452171) (lf 927827290380369948) (lf 8560181070686570725444) (lf 11745452171)) (node (lf 12249124497688330010636) (lf 945830694914506760) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 13724936103172250681428) (lf 6789068426640514777096) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 114908697043081) (lf 837765199141748782) (lf 1098989367538040868) (lf 114908697043081)) (node (lf 16443138197) (lf 92367030501416) (lf 9003056057440805912656) (lf 16443138197)) (node (lf 103367511432038389123694614) (lf 101161445556260) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153060609204125884) (lf 7305757404690416893960) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14698127515) (lf 119859854393430) (lf 909828284765110320) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 1080963973643829302) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1597603) (lf 120959097602096) (lf 1597603) (lf 1597603)) (node (lf 3408159) (lf 891789696731316236) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1204363) (lf 3211601) (lf 7748434233061047418900) (lf 1204363)) (node (lf 127005875314855) (lf 1134986279256752144) (lf 7674737348549831868472) (lf 127005875314855)) (node (lf 126457193447558) (lf 1135039055815114836) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175194287) (lf 111063493083210) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 3441023) (lf 990885382684229668) (lf 11476885643)) (node (lf 61026184060967) (lf 6715398561528040243240) (lf 945863681135755332) (lf 61026184060967)) (node (lf 936862535504150670) (lf 860288693293219852) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 66528306077753) (lf 891787497707962376) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 1135014320159031342) (lf 882796790993518630) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 837765193034842158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 990912328639266970) (lf 127550328922148) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2056431) (lf 7674755336560062316552) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 702640712344371216) (lf 936856480001851440) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 1080966172667084858) (lf 12685107357) (lf 12685107357)) (node (lf 134155989721284) (lf 990889780932476978) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162411) (lf 7674692288364302270476) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 846758101054357524) (lf 9463472261)) (node (lf 57727649128487) (lf 8043537106642709839900) (lf 9003002001051137835064) (lf 57727649128487)) (node (lf 6107521035) (lf 105015977697340) (lf 6107521035) (lf 6107521035)) (node (lf 111225344864161882050265136) (lf 115461539594322) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3154255887) (lf 107212048089104) (lf 945853783786012708) (lf 3154255887)) (node (lf 35737416622097) (lf 819747499211669544) (lf 936857581392625734) (lf 35737416622097)) (node (lf 16174948559) (lf 105013292859412) (lf 16174948559) (lf 16174948559)) (node (lf 16980598971) (lf 9002758780282980319240) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 107215269199936) (lf 8117450189224807006246) (lf 10537312403)) (node (lf 66524279136297) (lf 1080959575597318190) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 945860936248999974) (lf 16980353243) (lf 16980353243)) (node (lf 2105537) (lf 9003001974662858768392) (lf 2105537) (lf 2105537))) (node (node (lf 990895282651824268) (lf 9297915697060171284496) (lf 990906273405468720) (lf 990895282651824268)) (node (lf 516155) (lf 105561169920064) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 1098983324787834936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 8117477196528920117260) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3309933) (lf 7674755343157132083220) (lf 11208351879)) (node (lf 128105521160359) (lf 819740898920677404) (lf 8117477222917199183932) (lf 128105521160359)) (node (lf 7315480645) (lf 860280996443275272) (lf 7315480645) (lf 7315480645)) (node (lf 8255332403) (lf 5460866824533992112136) (lf 8255332403) (lf 8255332403))) (node (node (lf 44531361898509) (lf 1135014318951071772) (lf 936856480001851428) (lf 44531361898509)) (node (lf 11289920813158002606098) (lf 927833887450136616) (lf 8117513259410799607882) (lf 11289920813158002606098)) (node (lf 133055068520594) (lf 936853735786283028) (lf 133055068520594) (lf 133055068520594)) (node (lf 114852675792889672658419772) (lf 7453286321284087955464) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237129) (lf 131954482479176) (lf 8117450191423830261802) (lf 1237129)) (node (lf 32439015923739) (lf 1135002771931463726) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 990896932791222314) (lf 942187) (lf 942187)) (node (lf 3440913) (lf 9002677717688710758412) (lf 3440913) (lf 3440913))) (node (node (lf 104463940632718) (lf 819734302790434832) (lf 7674728338052042227762) (lf 104463940632718)) (node (lf 1153027620231151800) (lf 1135012667536113728) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1080992019110461608) (lf 936856487451033668) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440961) (lf 1044912086612508684) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 8117333085738890510356) (lf 155655)) (node (lf 56628540153895) (lf 981863889644355600) (lf 9003056040948131495986) (lf 56628540153895)) (node (lf 47834058006599) (lf 113255469711438) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788193594314408036) (lf 1044943978019749958) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1138699) (lf 3187075) (lf 1098959680724369428) (lf 1138699)) (node (lf 15771984011) (lf 1080949679992668188) (lf 7748542345840383574084) (lf 15771984011)) (node (lf 100948774286038799349235726) (lf 1044909887320743944) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980549875) (lf 7453151213295266594824) (lf 16980549875) (lf 16980549875))) (node (node (lf 114358941237384) (lf 107214061240366) (lf 114356457701412) (lf 114358941237384)) (node (lf 16443220117) (lf 9298239969427482083368) (lf 9003002015344788996178) (lf 16443220117)) (node (lf 104576584825608357357961242) (lf 108864469516324) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 7674728314962298044424) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 1080983770423492698) (lf 1044936275599491120) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 1080963973643927606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 7248535600) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 990868890009862156) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 7674674278363839266836) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 981863891657768976) (lf 9002902921859335503928) (lf 6715398561535624495238)) (node (lf 40136939708425) (lf 1135026961187029078) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 945870283775557712) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946263563) (lf 95668450910254) (lf 107756703318052) (lf 1946263563)) (node (lf 91277957943850287122169870) (lf 7600842277067709333544) (lf 9003002007648207601732) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 891789698409218060) (lf 1712209) (lf 1712209)) (node (lf 13872496543863466164280) (lf 1044909887320260616) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161240211) (lf 107214598209590) (lf 1044926379994775590) (lf 14161240211)) (node (lf 135802102669491) (lf 9297996778346138517550) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 134148203995172) (lf 1810525) (lf 1810525)) (node (lf 1153058960071049406) (lf 9002920909869565952008) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 85837127663781805736230924) (lf 9297861653864642740240) (lf 107759387836464) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 1080966172667183162) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449927719) (lf 882810542673657912) (lf 7449927719) (lf 7449927719)) (node (lf 3359023) (lf 7674728317161321299980) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 7674728321559367811092) (lf 13221601413)) (node (lf 31339370061861) (lf 6715398554930970476572) (lf 7305793462074738245692) (lf 31339370061861)) (node (lf 120410416439435) (lf 115461539487826) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507192074449) (lf 1044956072647655516) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731956875) (lf 1135014318145765392) (lf 882806686598234148) (lf 9731956875)) (node (lf 62126769446953) (lf 837761895305265192) (lf 945864780647383110) (lf 62126769446953)) (node (lf 131955422773392) (lf 860280997248581652) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846250171) (lf 8560054936911655288840) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312389) (lf 981891934036115520) (lf 8560181054193896308774) (lf 10537312389)) (node (lf 1405189058262908968) (lf 927837188803641390) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 138553297944732) (lf 1044926379995160614) (lf 138553297944732) (lf 138553297944732)) (node (lf 3219847) (lf 666609713080860684) (lf 3219847) (lf 3219847))) (node (node (lf 778273) (lf 783705504831881232) (lf 990907372917112880) (lf 778273)) (node (lf 1564859) (lf 8855365002464456196160) (lf 1564859) (lf 1564859)) (node (lf 66527500738633) (lf 909832140706365500) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277113) (lf 7748569336651822268428) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 909808495837659156) (lf 13356032135)) (node (lf 127555698237606) (lf 837755297430192156) (lf 8117513251714218213436) (lf 127555698237606)) (node (lf 7315480589) (lf 860288693024784392) (lf 7315480589) (lf 7315480589)) (node (lf 16443662547) (lf 7231754255613330292744) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398541) (lf 864783498371137576) (lf 107759387836452) (lf 44533509398541)) (node (lf 16308953267) (lf 1080956277062434856) (lf 990902975944425546) (lf 16308953267)) (node (lf 51132995624981) (lf 990896931314827284) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792886373586534460) (lf 801715507710803976) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1515669) (lf 113262784577614) (lf 8560181056392919564330) (lf 1515669)) (node (lf 94905178124558541550665754) (lf 837769594302578742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 105015306240048) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 936825693676011532) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 7084387473004291375120) (lf 7748524321546269409330) (lf 1335331)) (node (lf 565315) (lf 113257751363656) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 990899682979577924) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 81367081975828) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 909808493555744788) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 927820693713305616) (lf 7305793459875714990136) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 1080977167783477326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584210991) (lf 1098987173548294214) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 3416479) (lf 882796790993436708) (lf 5033517067)) (node (lf 1540266) (lf 1080949679992766492) (lf 9002920942854914785348) (lf 1540266)) (node (lf 131405666967755) (lf 1098953083654496264) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147479) (lf 8559955857719852957704) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 107214061338670) (lf 1098993765584617508) (lf 1812111379)) (node (lf 134153036513428) (lf 819750794525327406) (lf 9003056064037875679324) (lf 134153036513428)) (node (lf 121510733439131) (lf 114362027737124) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 882780301003620360) (lf 974959) (lf 974959))) (node (node (lf 33537051025429) (lf 1135039060579942512) (lf 936852081955274800) (lf 33537051025429)) (node (lf 68723570860061) (lf 1135007169977696310) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 882810542271004722) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 7674647252368028483596) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 828743702544842772) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 6420223628153316507676) (lf 7748569360841078079544) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 105012488036360) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856946225) (lf 1044949469739343952) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10537246859) (lf 878297594512916496) (lf 115454224236580) (lf 10537246859)) (node (lf 855780147877691534) (lf 783718702192640040) (lf 7674755370644922777670) (lf 855780147877691534)) (node (lf 62127843434569) (lf 990896930777956364) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389615731) (lf 6789149491433807593480) (lf 8389615731) (lf 8389615731))) (node (node (lf 46731190509587) (lf 107214866546746) (lf 7231952430489609371686) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 864786791738638382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369947) (lf 860288695038050342) (lf 8389369947) (lf 8389369947)) (node (lf 8658034801) (lf 936823496532164616) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730843) (lf 7084306408210998558736) (lf 1044943972181000240) (lf 121508719730843)) (node (lf 16980123837) (lf 1080966173204283450) (lf 16980123837) (lf 16980123837)) (node (lf 16577798375) (lf 936853738202202168) (lf 16577798375) (lf 16577798375)) (node (lf 3309873) (lf 882782500026875916) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 882786898073387028) (lf 2617319431)) (node (lf 57728185999397) (lf 7600842270470639566876) (lf 8117450201319434911804) (lf 57728185999397)) (node (lf 1053955576127045770) (lf 860264503768612872) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507124957392) (lf 1098999268176199772) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 11745222795) (lf 878307490923020316) (lf 1044936275599491108) (lf 11745222795)) (node (lf 11216124835161333678120) (lf 864783492264230952) (lf 1044943972449714246) (lf 11216124835161333678120)) (node (lf 63228026200147) (lf 860288693830090772) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727732084845) (lf 891787497708060680) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237127) (lf 1135012667535679552) (lf 936839989206581286) (lf 1237127)) (node (lf 12416639145) (lf 1080959575597416494) (lf 12416639145) (lf 12416639145)) (node (lf 1810641) (lf 105014769352746) (lf 1810641) (lf 1810641)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529))) (node (node (lf 188431) (lf 8855220860888101011472) (lf 1044956066809086000) (lf 188431)) (node (lf 35738222010417) (lf 1080969471202066496) (lf 35738222010417) (lf 35738222010417)) (node (lf 66527500509225) (lf 105015977803836) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506491) (lf 9002947933666353479692) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061023700435124228) (lf 3178869) (lf 8560226080294565445652) (lf 9740061023700435124228)) (node (lf 127555698237576) (lf 837755300651417628) (lf 8560280145480326545468) (lf 127555698237576)) (node (lf 7315628113) (lf 882780300131205128) (lf 7315628113) (lf 7315628113)) (node (lf 16846315731) (lf 7748263089678137262088) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907356971112272592904) (lf 107213658685480) (lf 990900775847247908) (lf 82209907356971112272592904)) (node (lf 133602945163411) (lf 927833890268758056) (lf 1098989367538319434) (lf 133602945163411)) (node (lf 64327672045637) (lf 105013293449236) (lf 64327672045637) (lf 64327672045637)) (node (lf 141304224719069) (lf 7453313342881852227592) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946378259) (lf 113262784872526) (lf 882803388063301680) (lf 1946378259)) (node (lf 103916399648923) (lf 864791189650931766) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 107764957872176) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 1098955282677268492) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 837748703581650960) (lf 7674755359649806499890) (lf 417827)) (node (lf 1614019) (lf 131948912214088) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 107759387836479) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 909808493555646484) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 1044916484390125588) (lf 1138823)) (node (lf 100617059377319) (lf 9298086833846011674640) (lf 8117450199120411656248) (lf 100617059377319)) (node (lf 127007486173319) (lf 131948912230484) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449731119) (lf 945866978798223434) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 3539325) (lf 91266713174052) (lf 11476770955)) (node (lf 1540236) (lf 1134992876326535196) (lf 936856481880997956) (lf 1540236)) (node (lf 131405666967695) (lf 860278797688422412) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577781943) (lf 74770012209160) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422773267) (lf 1080959579020197934) (lf 127550597431332) (lf 3422773267)) (node (lf 65424767508531) (lf 8855256906177794457646) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003407855819) (lf 120959097602084) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 8117459179931387346952) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 6715317483540607893520) (lf 103361341259824) (lf 33537050976269)) (node (lf 1423205656265465884) (lf 8855301948771138011194) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 6778560549) (lf 936853737799548978) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 7674674273965792755724) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3539287) (lf 7453331363877431509012) (lf 4630618117)) (node (lf 22542605918217) (lf 756690504137375772) (lf 8560235107285029503032) (lf 22542605918217)) (node (lf 12101532530700077006856) (lf 105014501302310) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129722499121) (lf 990907379560972370) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 702640716170477700) (lf 878307490117713936) (lf 134148203610148) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 819747495990444072) (lf 9002920943954426413126) (lf 8781505959233624260750)) (node (lf 5436416017) (lf 105012756578316) (lf 5436416017) (lf 5436416017)) (node (lf 8255135803) (lf 7674593206973476683784) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046450943836164) (lf 981891933633462330) (lf 9002839861568947552294) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 927837185985019950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 909832139229970470) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 945830695786921992) (lf 2105597) (lf 2105597))) (node (node (lf 846763051944411276) (lf 756683908007133200) (lf 990902974870536240) (lf 846763051944411276)) (node (lf 16980091037) (lf 105558754000960) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 1044940129259290680) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 8560181039900245147660) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 8117459186528457113620) (lf 9597689991)) (node (lf 57727649128457) (lf 783712105122873372) (lf 7674737350748855124028) (lf 57727649128457)) (node (lf 6241787979) (lf 105012487553032) (lf 6241787979) (lf 6241787979)) (node (lf 1990771) (lf 1099005865245966440) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 107212853395484) (lf 945859281344233508) (lf 13892968591)) (node (lf 32439284424723) (lf 8043645199630836695080) (lf 8117504252211544850506) (lf 32439284424723)) (node (lf 102158438020455122562727954) (lf 891817739512496148) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329366077) (lf 1044909887320358920) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10134659209) (lf 13086916680) (lf 882798990016774186) (lf 10134659209)) (node (lf 12953526441) (lf 1135002771931185198) (lf 12953526441) (lf 12953526441)) (node (lf 843877) (lf 882798991828877354) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 7748299120674179547148) (lf 3326217) (lf 3326217))) (node (node (lf 1564827) (lf 7084369458605781860368) (lf 1099005860212703280) (lf 1564827)) (node (lf 96718788228421268288241712) (lf 105561170034752) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108807751456828358694338600) (lf 891820484734795844) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326269) (lf 9002956940865608237068) (lf 3326269) (lf 3326269)))) (node (node (node (lf 9740205152083120300038) (lf 3252619) (lf 8560235087493820203028) (lf 9740205152083120300038)) (node (lf 10994736881380318601250) (lf 864776896133988380) (lf 7453376426261984362564) (lf 10994736881380318601250)) (node (lf 6241689613) (lf 909801897895477256) (lf 6241689613) (lf 6241689613)) (node (lf 66528306159701) (lf 9002641686692668473352) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 82209907429036952849055752) (lf 92369916461096) (lf 936859778536783908) (lf 82209907429036952849055752)) (node (lf 12416606357) (lf 1080956277062533160) (lf 8560280156475442823248) (lf 12416606357)) (node (lf 12544308438262509879364) (lf 105014769303588) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153060609606975676) (lf 8560117987306438590472) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6107389979) (lf 131952334995540) (lf 1098976173398310960) (lf 6107389979)) (node (lf 102816351084699) (lf 9298023804341949300790) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 114362027737136) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 747674511205515276) (lf 3473693) (lf 3473693))) (node (node (lf 1315073083908046852) (lf 864770299064221712) (lf 7748569357542543196210) (lf 1315073083908046852)) (node (lf 1613893) (lf 131948912230472) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 1098986069003329604) (lf 16846250155) (lf 16846250155)) (node (lf 3227975) (lf 1044916484390027284) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 7748380189865518874644) (lf 90117)) (node (lf 1368103) (lf 927820693310603280) (lf 990889781804892210) (lf 1368103)) (node (lf 125357547602052) (lf 131949449314376) (lf 125357547602052) (lf 125357547602052)) (node (lf 8389501035) (lf 945864779774967878) (lf 8389501035) (lf 8389501035))) (node (node (lf 11342520453) (lf 3473785) (lf 9003001981259928535060) (lf 11342520453)) (node (lf 15772016811) (lf 85767544700956) (lf 891820485607211076) (lf 15772016811)) (node (lf 1695823) (lf 990896930509520904) (lf 1695823) (lf 1695823)) (node (lf 13724918087124272316500) (lf 6936642379230459625480) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 79724123619464) (lf 878304193596047406) (lf 945870276460675108) (lf 79724123619464)) (node (lf 12685090965) (lf 8855419032465845207080) (lf 1098992666073202768) (lf 12685090965)) (node (lf 1794139) (lf 105015977410596) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 8560136001704948105224) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 131954482479190) (lf 936849882931986480) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 100063611781174) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 127556167467056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 909804095509233676) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335435) (lf 3244369) (lf 8117369114535909539860) (lf 1335435)) (node (lf 100617059360903) (lf 981863889644470288) (lf 8117459206319666413624) (lf 100617059360903)) (node (lf 1035941177349128326) (lf 138546787582036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943823) (lf 111057922941002) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 3473791) (lf 97859890708516) (lf 13624369291)) (node (lf 25841409253391) (lf 6862972514117985091624) (lf 9002956971651933814852) (lf 25841409253391)) (node (lf 1071971074416656526) (lf 882810539720867852) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13872528070710259515496) (lf 909801896485879816) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013723795) (lf 878307492667850806) (lf 891803990382477350) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 837765193840148526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020867820241050) (lf 12818677796) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2056383) (lf 8117477194329896861704) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280084) (lf 702640712478588944) (lf 945863679390810160) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 102262635036730) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 1044940128856637490) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 8560136003903971360780) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 9002857866071852417044) (lf 10000343173)) (node (lf 31338833174537) (lf 8855193845887406506012) (lf 1044936275868319800) (lf 31338833174537)) (node (lf 7181262859) (lf 107764958093380) (lf 7181262859) (lf 7181262859)) (node (lf 111225898279995991998988336) (lf 115455969452114) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301739535) (lf 1080971122617221136) (lf 1044932977064558628) (lf 5301739535)) (node (lf 62126769446959) (lf 9297978760649094119464) (lf 9002947965552190685254) (lf 62126769446959)) (node (lf 14027448465) (lf 81370236092436) (lf 14027448465) (lf 14027448465)) (node (lf 16846315739) (lf 7231889363602151653384) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312389) (lf 927848738507571264) (lf 8560172046994641551398) (lf 10537312389)) (node (lf 66524816023593) (lf 95665565270062) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853149) (lf 990896932522786854) (lf 14832853149) (lf 14832853149)) (node (lf 3162371) (lf 1044909887589253128) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 6715398548333900709904) (lf 1044949469739221040) (lf 270363)) (node (lf 516151) (lf 1135012667535720512) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 882810542942093372) (lf 1908841) (lf 1908841)) (node (lf 3506487) (lf 8560199054298754662412) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 7748542319452104507412) (lf 13355835527)) (node (lf 128104447402121) (lf 819740899725983772) (lf 909830486070214716) (lf 128104447402121)) (node (lf 5033730061) (lf 105012487651336) (lf 5033730061) (lf 5033730061)) (node (lf 7718199347) (lf 630578717038575624) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175854089) (lf 783718705078321192) (lf 945863679390810148) (lf 26939175854089)) (node (lf 11289920815357025861650) (lf 92364614467624) (lf 8560235117180634153034) (lf 11289920815357025861650)) (node (lf 1089990970752647314) (lf 936830092729516052) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852675792889672658288700) (lf 7674647250169005228040) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1515671) (lf 13087211592) (lf 8560172049193664806954) (lf 1515671)) (node (lf 67623924949035) (lf 7084387493895012302902) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 1044940128319766570) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 76969035464716) (lf 3457297) (lf 3457297))) (node (node (lf 2214830097) (lf 8043600150440423374864) (lf 8117450195821876772914) (lf 2214830097)) (node (lf 140750441922748) (lf 113255469662280) (lf 140750441922748) (lf 140750441922748)) (node (lf 128108541542568) (lf 936856481008582724) (lf 128108541542568) (lf 128108541542568)) (node (lf 3473729) (lf 9003056020057410568204) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 828743699055116308) (lf 155659)) (node (lf 30239724199943) (lf 1080943082922901520) (lf 1098976173398786098) (lf 30239724199943)) (node (lf 56630151028807) (lf 1080977167783460942) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 1044943972181205062) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 3219847) (lf 91262686642212) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 85769960620060) (lf 8117477227315245695044) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 105012488142856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549861) (lf 7674512142180183867400) (lf 16980549861) (lf 16980549861))) (node (node (lf 114358941221000) (lf 927837191689322542) (lf 1098992666072973348) (lf 114358941221000)) (node (lf 103366442500244) (lf 1134999473396580392) (lf 9003056058540317540434) (lf 103366442500244)) (node (lf 104576584825608357357895706) (lf 108858027065380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 7748515291257270468616) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 119859854639194) (lf 101162317971504) (lf 14698373275)) (node (lf 1548349) (lf 100063611879478) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 134153237332016) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 1044912086343614476) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3293523) (lf 7748461254658811691028) (lf 1089541)) (node (lf 8486322024707362447522) (lf 1080943083460100112) (lf 7674755362948341383224) (lf 8486322024707362447522)) (node (lf 57729796874311) (lf 131949449314390) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040714415) (lf 945870277333106768) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946296333) (lf 107215269134371) (lf 108856349163556) (lf 1946296333)) (node (lf 91277957943850287122137102) (lf 783718699776720936) (lf 1044942872938086468) (lf 91277957943850287122137102)) (node (lf 5436465225) (lf 909832137485139980) (lf 5436465225) (lf 5436465225)) (node (lf 13872528070710259417144) (lf 74774038741000) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161436819) (lf 107214598225974) (lf 91266713255974) (lf 14161436819)) (node (lf 135802102669479) (lf 864786790799114286) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869909) (lf 860280998456541222) (lf 6241869909) (lf 6241869909)) (node (lf 8658067577) (lf 7748569334452799012872) (lf 8658067577) (lf 8658067577))) (node (node (lf 86322065875085) (lf 6420223621556246741008) (lf 1098986069003108400) (lf 86322065875085)) (node (lf 1581245) (lf 102262635135034) (lf 1581245) (lf 1581245)) (node (lf 7986798631) (lf 882806688410271800) (lf 7986798631) (lf 7986798631)) (node (lf 3522863) (lf 7748515293456293724172) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 7748515297854340235284) (lf 13221666949)) (node (lf 26940786647049) (lf 6862972507520915324956) (lf 7453367414664683094076) (lf 26940786647049)) (node (lf 129207314768011) (lf 120959097626716) (lf 129207314768011) (lf 129207314768011)) (node (lf 141303419314385) (lf 1044956066809110620) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9731956871) (lf 783715955829489692) (lf 891813885987192868) (lf 9731956871)) (node (lf 62125695639569) (lf 8855274917277769089064) (lf 8560280150977884684358) (lf 62125695639569)) (node (lf 1728595) (lf 105013292957716) (lf 1728595) (lf 1728595)) (node (lf 16846119099) (lf 828737101985349640) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 1080969474624847936) (lf 7674755353052736733222) (lf 1237015)) (node (lf 12953526455) (lf 9298086850338686091310) (lf 12953526455) (lf 12953526455)) (node (lf 778331) (lf 105014501408806) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 666609713886167052) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 783705505637187600) (lf 1044950569250865200) (lf 221207)) (node (lf 1564855) (lf 927847084408291392) (lf 1564855) (lf 1564855)) (node (lf 66528037642313) (lf 945860937725395004) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 8117504218126684389388) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 9002920916466635718676) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 837755298235498524) (lf 8560235109484052758588) (lf 127554691580040)) (node (lf 6241787973) (lf 828737104602660872) (lf 6241787973) (lf 6241787973)) (node (lf 16443662515) (lf 7305541231908302716936) (lf 16443662515) (lf 16443662515))) (node (node (lf 26940249612297) (lf 878307491728326696) (lf 1098986069003108388) (lf 26940249612297)) (node (lf 12550824083) (lf 92367030386728) (lf 9003002010946742485066) (lf 12550824083)) (node (lf 64327135158341) (lf 990873288258060308) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067245789) (lf 9002812823478508863496) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1515657) (lf 113262784593998) (lf 8117504234619358806058) (lf 1515657)) (node (lf 94905178124558541550600218) (lf 9297996782744185028662) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 105015708942384) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 990868890009763852) (lf 3195157) (lf 3195157))) (node (node (lf 303139) (lf 837748700360425488) (lf 8117459203021131530290) (lf 303139)) (node (lf 581699) (lf 1135020364117164104) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 990899676537126980) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 846758097832935444) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 936830091722620948) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 927820693847523344) (lf 7453367412465659838520) (lf 88859811120685952419553314)) (node (lf 98531217785703672605851654) (lf 113257751429198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960527) (lf 1098987168514957382) (lf 7449960527) (lf 7449960527))) (node (node (lf 80396297311661228071944203) (lf 3441021) (lf 936839987327189028) (lf 80396297311661228071944203)) (node (lf 1392780) (lf 85769960718364) (lf 7748569367438147846212) (lf 1392780)) (node (lf 114912858300559) (lf 860268902083624972) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147447) (lf 666607518889443336) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 107214061355054) (lf 1044956066809085988) (lf 3422724115)) (node (lf 134153036562580) (lf 7600878309163263246382) (lf 1098999263142969436) (lf 134153036562580)) (node (lf 138003542139083) (lf 114355585286180) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 9002893888271801679880) (lf 974943) (lf 974943))) (node (node (lf 51129237069845) (lf 138551552344184) (lf 945859281344233520) (lf 51129237069845)) (node (lf 68723839311901) (lf 1080963974181027894) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 882803389875388466) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 9002812825677532119052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 9002839851673342902292) (lf 4630585349)) (node (lf 1384489) (lf 6715371533333206204444) (lf 8560226100085774745656) (lf 1384489)) (node (lf 44535120437257) (lf 105012756471820) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856913457) (lf 114362027966544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731940485) (lf 819744752043212816) (lf 120952453464100) (lf 9731940485)) (node (lf 1071961176664260774) (lf 9297942731852075089960) (lf 7748542346939895201862) (lf 1071961176664260774)) (node (lf 44535523123217) (lf 990868890211549196) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389615707) (lf 6936723444023752441864) (lf 8389615707) (lf 8389615707))) (node (node (lf 1243008891726479364) (lf 927848738104918074) (lf 7674674288259443916838) (lf 1243008891726479364)) (node (lf 9076653869361651925158) (lf 8855301942174068244526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 860290894061338662) (lf 6241869853) (lf 6241869853)) (node (lf 8658034753) (lf 9002947931467330224136) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386137229) (lf 756683907067609104) (lf 108858899480624) (lf 103914386137229)) (node (lf 139101174472861) (lf 9298239979323086733370) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638257863) (lf 936849883938816056) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 9002893890470824935436) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 9002893894868871446548) (lf 4764803079)) (node (lf 57727112224777) (lf 783712102706954268) (lf 8560172059089269456956) (lf 57727112224777)) (node (lf 1053962173196812426) (lf 630578720997998600) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541456) (lf 1098999263142862940) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892706443) (lf 107212853280796) (lf 101162317971492) (lf 13892706443)) (node (lf 11216124826914795094032) (lf 7600923341861002149928) (lf 9003056051943247773766) (lf 11216124826914795094032)) (node (lf 50033483997203) (lf 860290892853379092) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727731888189) (lf 909801896485978120) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1499287) (lf 1135014321366990912) (lf 9002956955159259398182) (lf 1499287)) (node (lf 12953526441) (lf 95665565368366) (lf 12953526441) (lf 12953526441)) (node (lf 2105565) (lf 860285396771553322) (lf 2105565) (lf 2105565)) (node (lf 3227913) (lf 7305577262904345001996) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572614215221262) (lf 783705508053106704) (lf 120953527566384) (lf 86441664369572614215221262)) (node (lf 70922862567473) (lf 105561170018368) (lf 70922862567473) (lf 70922862567473)) (node (lf 108807751488355205487820872) (lf 103361341546556) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522875) (lf 8117513225325939146764) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205138888510980100) (lf 3277173) (lf 936830093601931284) (lf 9740205138888510980100)) (node (lf 1400875) (lf 864776895194464284) (lf 990895279363031100) (lf 1400875)) (node (lf 6241787917) (lf 891817738707189768) (lf 6241787917) (lf 6241787917)) (node (lf 16846315699) (lf 8117197971152999383048) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429028706310520840) (lf 981891932425502760) (lf 1044943972181000228) (lf 82209907429028706310520840)) (node (lf 133603213598867) (lf 9298086847040151207976) (lf 8560235120479169036368) (lf 133603213598867)) (node (lf 51132995510293) (lf 81371108990996) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304224719037) (lf 7674674271766769500168) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3959660571) (lf 1135020368882270286) (lf 936846584397054000) (lf 3959660571)) (node (lf 103916399583387) (lf 864791189785149494) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 107758515421232) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 6789149493632830849036) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 864770298124697616) (lf 7748542335944778924082) (lf 1368227)) (node (lf 1630403) (lf 8053751880) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 107764958199876) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 936830091722522644) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 81371108605972) (lf 1204359)) (node (lf 96218610196615) (lf 79170609250320) (lf 8560172056890246201400) (lf 96218610196615)) (node (lf 126457663250626) (lf 1080983764853276756) (lf 126457663250626) (lf 126457663250626)) (node (lf 16175194347) (lf 990902975072010314) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 3359103) (lf 1098969576328445988) (lf 13624254603)) (node (lf 1433647) (lf 1080949680529866780) (lf 9002947964452679057476) (lf 1433647)) (node (lf 131405532717255) (lf 860280996711710732) (lf 131405532717255) (lf 131405532717255)) (node (lf 135805928259766) (lf 828737101985251336) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5570453523) (lf 1080971124630487086) (lf 1099005860212703268) (lf 5570453523)) (node (lf 31339772698647) (lf 819750797746552878) (lf 31339772698647) (lf 31339772698647)) (node (lf 120410684874907) (lf 120952655151140) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105583) (lf 8560181037701221892104) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 7084252365015470014480) (lf 1098981670956531760) (lf 51129237020685)) (node (lf 12953559227) (lf 864793391090106426) (lf 12953559227) (lf 12953559227)) (node (lf 16443580645) (lf 936846585403932722) (lf 16443580645) (lf 16443580645)) (node (lf 3260711) (lf 8117396131735627300876) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 7674692292762348781588) (lf 2483200005)) (node (lf 57727112241189) (lf 7600815248872875294748) (lf 9002956965054864048184) (lf 57727112241189)) (node (lf 1663051) (lf 105014769737770) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 990907373118521426) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 107212047974416) (lf 891810587452260388) (lf 1171471)) (node (lf 35737416622121) (lf 819747496795750440) (lf 7748569368537659473990) (lf 35737416622121)) (node (lf 7583965201) (lf 76973062479884) (lf 7583965201) (lf 7583965201)) (node (lf 16980599027) (lf 8117315064743311228936) (lf 16980599027) (lf 16980599027))) (node (node (lf 1243039678521843716) (lf 1080971125435793466) (lf 8560136018197622521894) (lf 1243039678521843716)) (node (lf 1515577) (lf 95663149350958) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 909818390569893926) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050817) (lf 9002956938666584981512) (lf 17249050817) (lf 17249050817))) (node (node (lf 990878240020267148) (lf 8043537100045640073232) (lf 111057922768944) (lf 990878240020267148)) (node (lf 16980091037) (lf 105558888218688) (lf 16980091037) (lf 16980091037)) (node (lf 16577781959) (lf 1044936275599810616) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 9002902897670079692812) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 8560181044298291658772) (lf 10134560903)) (node (lf 57728185999369) (lf 9297942725255005323292) (lf 8117459208518689669180) (lf 57728185999369)) (node (lf 7315529803) (lf 74773166325768) (lf 7315529803) (lf 7315529803)) (node (lf 7852679251) (lf 1099005860212703327) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 981891931620196380) (lf 1044938474622779428) (lf 7600842263877932630150)) (node (lf 63225878470707) (lf 8855301938875533361192) (lf 8560226109981379395658) (lf 63225878470707)) (node (lf 102158438020456222074355730) (lf 891794096455729172) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329235005) (lf 74774038839304) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416376981) (lf 13086933064) (lf 9002812842170206535722) (lf 12416376981)) (node (lf 1531963) (lf 8855419035764380090414) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 891817740988891178) (lf 942181) (lf 942181)) (node (lf 3457291) (lf 8117234002149041668108) (lf 3457291) (lf 3457291))) (node (node (lf 1237135) (lf 819734301850910736) (lf 134148204101680) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 1135012667535835200) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789404841) (lf 909834889686761540) (lf 132506789404841) (lf 132506789404841)) (node (lf 3350935) (lf 8560280119092047478796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152083120300036) (lf 3375481) (lf 945837292856688660) (lf 9740205152083120300036)) (node (lf 10994736874783047434250) (lf 8855301932278463594524) (lf 7674737355146901635140) (lf 10994736874783047434250)) (node (lf 7315431437) (lf 936853734980976648) (lf 7315431437) (lf 7315431437)) (node (lf 68727597867109) (lf 666607514057605128) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 79724190736521) (lf 92367030345768) (lf 990902974870536228) (lf 79724190736521)) (node (lf 16443187379) (lf 92367030485032) (lf 990906274479308880) (lf 16443187379)) (node (lf 12618104422856248672326) (lf 12818186276) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445872513900345000124) (lf 828737105475076104) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537361555) (lf 131954482479188) (lf 846777889042399280) (lf 10537361555)) (node (lf 138001260109995) (lf 927841584031531062) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 114355585286192) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 7674611223571009454092) (lf 3490077) (lf 3490077))) (node (node (lf 1315106069458231330) (lf 8043645186436697161744) (lf 936846586276347954) (lf 1315106069458231330)) (node (lf 5704851525) (lf 8053768264) (lf 5704851525) (lf 5704851525)) (node (lf 15772246187) (lf 909835989198389318) (lf 15772246187) (lf 15772246187)) (node (lf 3260743) (lf 81371108507668) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 8560036929110215540756) (lf 155653)) (node (lf 30239724216359) (lf 79170474934288) (lf 9003001997752602951730) (lf 30239724216359)) (node (lf 125357547602052) (lf 1135039055815114824) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584194661) (lf 990900782491205702) (lf 7584194661) (lf 7584194661))) (node (node (lf 11342585993) (lf 3506553) (lf 1044916484659019796) (lf 11342585993)) (node (lf 12550758539) (lf 85767678918684) (lf 9002902928456405270596) (lf 12550758539)) (node (lf 44535523139655) (lf 990866691188293640) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936101522781798484) (lf 7231790284410349322248) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 936828446616682632) (lf 864786796906020910) (lf 990906273405468708) (lf 936828446616682632)) (node (lf 16443220153) (lf 981877085797302312) (lf 8560280157574954451026) (lf 16443220153)) (node (lf 51133398278219) (lf 107764957872164) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 7305793433487435923464) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 13087211606) (lf 945857082320945200) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 1135007169977581622) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 127550328922160) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 936825693676109836) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597579) (lf 3162451) (lf 9002812830075578630164) (lf 1597579)) (node (lf 127005875364007) (lf 79172890968080) (lf 8560181064089500958776) (lf 127005875364007)) (node (lf 44535120453701) (lf 1080983764853276758) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943791) (lf 1098989372571549770) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 3506559) (lf 101158828245028) (lf 13624500363)) (node (lf 61026049810471) (lf 7084333443002902364200) (lf 8560280149878373056580) (lf 61026049810471)) (node (lf 1071971074416623758) (lf 882782499154460684) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 113643749955258445950943288) (lf 936823494652755976) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 100060390408227) (lf 936839987327270950) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 8855274920576303972398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126020867820175514) (lf 7248535588) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2023663) (lf 8560199052099731406856) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 8855139796094808195088) (lf 990899676335603760) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 1135009369000837178) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 105015306715186) (lf 7047274567) (lf 7047274567)) (node (lf 3309867) (lf 7305793435686459179020) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3178845) (lf 7305793440084505690132) (lf 13221568645)) (node (lf 57728185999399) (lf 756690507358601244) (lf 9003056044246666379320) (lf 57728185999399)) (node (lf 99740291233317385788735498) (lf 111063492976714) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111225898279995991730552880) (lf 1098993770618060882) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3154239499) (lf 89619862323216) (lf 97863783039012) (lf 3154239499)) (node (lf 62125695688721) (lf 7084387486198430908456) (lf 8117513257211776352326) (lf 62125695688721)) (node (lf 132505178595473) (lf 860278798225293332) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846315707) (lf 7305676339897124077576) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286293) (lf 107215269298240) (lf 882796793678037030) (lf 1286293)) (node (lf 1405158271937331240) (lf 1135002771931070510) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 139103053766813) (lf 990883183862710310) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 9003056017858387312648) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 6862972500923845558288) (lf 114356457701424) (lf 270359)) (node (lf 516143) (lf 927847081992372288) (lf 516143) (lf 516143)) (node (lf 66527500755017) (lf 882808887433527356) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522871) (lf 909804097791148044) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208417415) (lf 3375473) (lf 8117477200926966628372) (lf 11208417415)) (node (lf 128105521160329) (lf 819740899860201500) (lf 8560226102284798001212) (lf 128105521160329)) (node (lf 7315628107) (lf 860285394489851912) (lf 7315628107) (lf 7315628107)) (node (lf 16577896691) (lf 630578717843881992) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175837705) (lf 878297596123529256) (lf 990899676335603748) (lf 26939175837705)) (node (lf 12550856883) (lf 92364748685352) (lf 9002956974950468698186) (lf 12550856883)) (node (lf 51132995625029) (lf 945860935041040404) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672121417788) (lf 7748434226463977652232) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416360585) (lf 138546787188803) (lf 882798992701292586) (lf 12416360585)) (node (lf 94902964506261946789871642) (lf 837769591081353270) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892581) (lf 105014769844266) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 882782497342259212) (lf 3490065) (lf 3490065))) (node (node (lf 4362346525) (lf 819734305072136208) (lf 882803390747803698) (lf 4362346525)) (node (lf 140750441922744) (lf 981897974504865864) (lf 140750441922744) (lf 140750441922744)) (node (lf 131957033582760) (lf 945863686705791044) (lf 131957033582760) (lf 131957033582760)) (node (lf 3506497) (lf 1098955282677858316) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 846758097833033748) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 79172890853392) (lf 7305757431078695960632) (lf 56628540203047)) (node (lf 43435608825863) (lf 1135020364117213262) (lf 43435608825863) (lf 43435608825863)) (node (lf 7584211047) (lf 108864469827654) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033271307) (lf 3375485) (lf 828753594659684388) (lf 5033271307)) (node (lf 12684976269) (lf 1134992876326420508) (lf 8560199085085080240196) (lf 12684976269)) (node (lf 100949364644900102929432590) (lf 74774039224328) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554908754148) (lf 7748299118475156291592) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1204243) (lf 927848737299611694) (lf 990907372917112868) (lf 1204243)) (node (lf 134153036562610) (lf 6863008546213539004462) (lf 1098993765584830546) (lf 134153036562610)) (node (lf 121510733439179) (lf 111063492804644) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 8117450172732132589576) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 1135026965952036954) (lf 882808885621522480) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 1135007169977679926) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 860288695843356722) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 76973062094860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3342675) (lf 8117396136133673811988) (lf 872488965)) (node (lf 8486285992611741450374) (lf 9298239956233342550032) (lf 8117477220718175928376) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 1135039055815114838) (lf 44535120453641) (lf 44535120453641)) (node (lf 8855513644349823500462) (lf 990906273606893648) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1946263557) (lf 878287698908119056) (lf 111055640854564) (lf 1946263557)) (node (lf 96218744414351) (lf 8043564134837543878696) (lf 9003056050843736145988) (lf 96218744414351)) (node (lf 7583965263) (lf 936825694683004940) (lf 7583965263) (lf 7583965263)) (node (lf 13872528070710125199416) (lf 1098953083654012936) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 7748434236364146507923) (lf 981891933365026870) (lf 1098969576328527910) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 7600923345159537033262) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605909) (lf 105014500917286) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067569) (lf 8117504215927661133832) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386186381) (lf 6715371526736136437776) (lf 936857579513495600) (lf 103914386186381)) (node (lf 12953559197) (lf 1135009369000935482) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 891817741928415288) (lf 6912794663) (lf 6912794663)) (node (lf 3244337) (lf 8117450174931155845132) (lf 3244337) (lf 3244337)))) (node (node (node (lf 882786900221427845) (lf 3162467) (lf 8117450179329202356244) (lf 882786900221427845)) (node (lf 57727649128485) (lf 7084333436405832597532) (lf 7674728343549600366652) (lf 57727649128485)) (node (lf 1053962173398212802) (lf 127556167467103) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1153054011731804368) (lf 120959097733212) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11745239183) (lf 878297595318222876) (lf 936849882931986468) (lf 11745239183)) (node (lf 62126769446929) (lf 837761897721184296) (lf 990900776921169990) (lf 62126769446929)) (node (lf 50033618231379) (lf 860285395295158292) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298289549712696230074) (lf 846751500763267080) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 1080971125838446656) (lf 8117504232420335550502) (lf 5838921751)) (node (lf 12416639145) (lf 95663283666990) (lf 12416639145) (lf 12416639145)) (node (lf 778327) (lf 91266713640998) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 6789068428839538032652) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 783705505771405328) (lf 115455969345584) (lf 221199)) (node (lf 1564847) (lf 9298086860234290741312) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 990896933999181884) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 8560226075896518934540) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3506545) (lf 7748569341049868779540) (lf 1122313)) (node (lf 1044936279962468488) (lf 837755298369716252) (lf 945859283089244220) (lf 1044936279962468488)) (node (lf 7315529797) (lf 860290892048072712) (lf 7315529797) (lf 7315529797)) (node (lf 16577880275) (lf 7453115184498247565320) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398537) (lf 92369916067880) (lf 909835981346619428) (lf 44533509398537)) (node (lf 16308986035) (lf 1134999473396187176) (lf 1044946171472969802) (lf 16308986035)) (node (lf 46734814781461) (lf 1044940126843371540) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067245757) (lf 7231952413996934955016) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101165137297544) (lf 981897981551394894) (lf 936842188229836842) (lf 101165137297544)) (node (lf 94905178124557991190806554) (lf 864791188845625398) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876131) (lf 105015977410608) (lf 1876131) (lf 1876131)) (node (lf 3227925) (lf 1044912086343516172) (lf 3227925) (lf 3227925))) (node (node (lf 319523) (lf 837748701165731856) (lf 891810590002561074) (lf 319523)) (node (lf 614467) (lf 5772050504) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 1044942878508122180) (lf 7315742763) (lf 7315742763)) (node (lf 3195205) (lf 882786895388770324) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 945837291111579668) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 8855364976076177129488) (lf 7674728341350577111096) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1135020364117229646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927759) (lf 936859779543466058) (lf 7449927759) (lf 7449927759))) (node (node (lf 9597722763) (lf 3473789) (lf 990883183660941348) (lf 9597722763)) (node (lf 12617859212) (lf 1134992876326518812) (lf 8117504248913009967172) (lf 12617859212)) (node (lf 131405666967751) (lf 105012755988492) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986667575) (lf 9002677715489687502856) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 981880387217866798) (lf 120953527566372) (lf 5570207763)) (node (lf 1499191) (lf 819750795330633774) (lf 1099005860212736104) (lf 1499191)) (node (lf 121510733373595) (lf 115461539381284) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138689183988937637950) (lf 7674737322161552801800) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537319477269) (lf 6198808649475800924176) (lf 990895278289027120) (lf 33537319477269)) (node (lf 1423205656265465914) (lf 864793387868880954) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7852564549) (lf 891817741525762098) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 7231952416195958210572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 7231970434992514236436) (lf 1409392645)) (node (lf 26940786663461) (lf 6862945485923151052828) (lf 936849884811231288) (lf 26940786663461)) (node (lf 57729259970569) (lf 105013293342740) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722695761) (lf 114356457824336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537279629) (lf 878301992559493136) (lf 127550328537124) (lf 10537279629)) (node (lf 1071961176664260750) (lf 6863008542915004121128) (lf 8117477228414757322822) (lf 1071961176664260750)) (node (lf 62127843434513) (lf 1044940126306500620) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389615675) (lf 7231871349203642138632) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243039678521843730) (lf 107214866645050) (lf 8560118003799113007142) (lf 1243039678521843730)) (node (lf 9076653869361651925142) (lf 864786794020339758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 882810541465698342) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 8117513223126915891208) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572181645) (lf 7600815242275805528080) (lf 1098987168514752560) (lf 121506572181645)) (node (lf 1548445) (lf 1135009369001230394) (lf 1548445) (lf 1548445)) (node (lf 15638257831) (lf 945860937456959544) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 7674737324360576057356) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617434119) (lf 3342691) (lf 7453376399873705295892) (lf 2617434119)) (node (lf 31339370061833) (lf 783712102841171996) (lf 882808888305942588) (lf 31339370061833)) (node (lf 8634058124478159274122) (lf 860268901815189512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011731804368) (lf 127556167499880) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11745222791) (lf 927848736091652124) (lf 1098979471933243428) (lf 11745222791)) (node (lf 11216124835161333628944) (lf 864783493069537320) (lf 1098987168515063878) (lf 11216124835161333628944)) (node (lf 102158438020456222141603906) (lf 882810540257738772) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926889558125) (lf 936823494652854280) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159251) (lf 113262784528456) (lf 9003056034351061729318) (lf 12282159251)) (node (lf 1581241) (lf 1135002771931168814) (lf 1581241) (lf 1581241)) (node (lf 2105553) (lf 860288695306485802) (lf 2105553) (lf 2105553)) (node (lf 3260681) (lf 7453151215494289850380) (lf 3260681) (lf 3260681))) (node (node (lf 1269911) (lf 9297942718657935556624) (lf 1098999263142838320) (lf 1269911)) (node (lf 35737953509409) (lf 1135012667535818816) (lf 35737953509409) (lf 35737953509409)) (node (lf 108807751488355205487820840) (lf 1098983325056270396) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244349) (lf 8560235083095773691916) (lf 3244349) (lf 3244349)))) (node (node (node (lf 79791760605864921497911300) (lf 3309941) (lf 9002947938064399990804) (lf 79791760605864921497911300)) (node (lf 32438747488267) (lf 7600923335263932383260) (lf 1044938474891575356) (lf 32438747488267)) (node (lf 7315529741) (lf 891787499385962504) (lf 7315529741) (lf 7315529741)) (node (lf 16309182643) (lf 8559919828922833928200) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072140) (lf 1080956280485314600) (lf 108858899480612) (lf 82209907429036952849072140)) (node (lf 8929061901273685835922) (lf 92364748783656) (lf 945870278205522000) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 1098983322371915796) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664395965) (lf 7748461248061741924360) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107144219) (lf 13086933076) (lf 990889780730806320) (lf 6107144219)) (node (lf 138001394393259) (lf 8855301946572114755638) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 108864469516336) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 7231871351402665394188) (lf 3375389) (lf 3375389))) (node (node (lf 1400995) (lf 7600923328666862616592) (lf 909824988512075826) (lf 1400995)) (node (lf 1663171) (lf 138546787287112) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 107759388057668) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 945837291111481364) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 1098959680723877908) (lf 1335431)) (node (lf 127005338443943) (lf 1080943082922999824) (lf 882806689282687032) (lf 127005338443943)) (node (lf 113263053914246) (lf 1135026961187029076) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175194343) (lf 1044946177043005514) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 3383707) (lf 93461709930532) (lf 11476787339)) (node (lf 26941189349415) (lf 9298239962830412316700) (lf 8117513256112264724548) (lf 26941189349415)) (node (lf 113813078204559) (lf 105012756086796) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440393785) (lf 846751500763168776) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10134659219) (lf 95668451344430) (lf 134148204101668) (lf 10134659219)) (node (lf 30239992635415) (lf 9297978763947629002798) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407790235) (lf 127550328660004) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105535) (lf 891787500258377736) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569877) (lf 702640711539064848) (lf 891820483057057840) (lf 51131384569877)) (node (lf 106115557187741) (lf 9298023806540972556346) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638241477) (lf 945860937054306354) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 8560117989505461846028) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 8117414150532183326740) (lf 4630683653)) (node (lf 31339370061863) (lf 756690504942682140) (lf 8560280143281303289912) (lf 31339370061863)) (node (lf 6107553867) (lf 105015306608690) (lf 6107553867) (lf 6107553867)) (node (lf 111225898279995991999184976) (lf 1044950575089516626) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1140973579) (lf 927848735286345744) (lf 909824986230177828) (lf 1140973579)) (node (lf 26941189333009) (lf 819747496929968168) (lf 8117504250012521594950) (lf 26941189333009)) (node (lf 62127843385361) (lf 1098983321835044876) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980599019) (lf 8560036922513145774088) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312403) (lf 1135014320964337722) (lf 7674728331454972461094) (lf 10537312403)) (node (lf 35737953558569) (lf 95663283568686) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369885) (lf 936853736994242598) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 8560280116893024223240) (lf 2105585) (lf 2105585))) (node (node (lf 990895282651873428) (lf 8855193839290336739344) (lf 1098989367538040880) (lf 990895282651873428)) (node (lf 1564735) (lf 981890277923422272) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 105015709368376) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 7674755338759085572108) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 891794097328144404) (lf 11208302727)) (node (lf 89464347826477860678582308) (lf 6863008536317934354460) (lf 8560181066288524214332) (lf 89464347826477860678582308)) (node (lf 5436432397) (lf 860278797419986952) (lf 5436432397) (lf 5436432397)) (node (lf 7852679219) (lf 134153237332076) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 1080971123422527516) (lf 891820483057057828) (lf 1187857)) (node (lf 63225878437907) (lf 864783495485456424) (lf 936859780415881290) (lf 63225878437907)) (node (lf 133055538421954) (lf 909832138022010900) (lf 133055538421954) (lf 133055538421954)) (node (lf 68726792364093) (lf 1098953083654111240) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237141) (lf 119859854393416) (lf 7305793452179133595690) (lf 1237141)) (node (lf 33539064487979) (lf 1080959576134516782) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 909832139498405930) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 8559955859918876213260) (lf 3375377) (lf 3375377))) (node (node (lf 1564823) (lf 7600878292670588829712) (lf 9002839868166017318962) (lf 1564823)) (node (lf 96718788228421268288176160) (lf 1080969471739166784) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 132506789388457) (lf 909834883244310596) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375425) (lf 990868891083964428) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9731907719) (lf 3408249) (lf 9002956945263654748180) (lf 9731907719)) (node (lf 10994736881380117200906) (lf 864776898415689756) (lf 7748524331441874059332) (lf 10994736881380117200906)) (node (lf 7315628045) (lf 936823495659749384) (lf 7315628045) (lf 7315628045)) (node (lf 68727597867093) (lf 666607514862911496) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059469) (lf 819750800632234030) (lf 1044946171204288548) (lf 114908697059469)) (node (lf 12685041813) (lf 1134999473396285480) (lf 9003002014245277368400) (lf 12685041813)) (node (lf 12618104422856248672278) (lf 105015306240036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606779068) (lf 9002839845076273135624) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10537361547) (lf 13087211604) (lf 882806686598234160) (lf 10537361547)) (node (lf 138001260109979) (lf 100061195862070) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 115461539381296) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 828739301008605196) (lf 3522845) (lf 3522845))) (node (node (lf 10773348921001831055364) (lf 8855301925681393827856) (lf 9002947954557074407474) (lf 10773348921001831055364)) (node (lf 97926681115941660810297348) (lf 138546787303496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1126030764498567338) (lf 909835982755938374) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293511) (lf 1098959680723779604) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90119) (lf 3539273) (lf 9002758786880050085908) (lf 90119)) (node (lf 56628003282983) (lf 79170609152016) (lf 1044932977333436466) (lf 56628003282983)) (node (lf 1630279) (lf 138546787582024) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 990900776048754758) (lf 8389533805) (lf 8389533805))) (node (node (lf 756683911430455428) (lf 3539321) (lf 9003056024455457079316) (lf 756683911430455428)) (node (lf 15772115115) (lf 981870486714122268) (lf 7674755369545411149892) (lf 15772115115)) (node (lf 61028331806791) (lf 1044940126038065160) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724936103172250566740) (lf 7305577260705321746440) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 114358941237388) (lf 878307492130979886) (lf 1044949469739221028) (lf 114358941237388)) (node (lf 16443187349) (lf 1080956277599633448) (lf 990907373990936658) (lf 16443187349)) (node (lf 67626072694859) (lf 107758515421220) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056879) (lf 7453367386077380771848) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 138551552344150) (lf 990893079265738800) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 927841584568451126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 12818677808) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 945832893065068556) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3195219) (lf 7231952420594004721684) (lf 1597587)) (node (lf 127005875298439) (lf 1134986279256768528) (lf 891813888537444408) (lf 127005875298439)) (node (lf 57729259987013) (lf 119854821228630) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911055) (lf 1098989367538212938) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 3539327) (lf 103358119936036) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 783718698971414568) (lf 990899677409542212) (lf 91276186993368266130636814)) (node (lf 1071970524325265550) (lf 891817738975625228) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13872528070710259515448) (lf 990866690986508296) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013756563) (lf 100060390514742) (lf 990883183661023270) (lf 12013756563)) (node (lf 101717107957927) (lf 837765196256067630) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020317460381850) (lf 134153237332004) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1958079) (lf 909801898767892488) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 702640714760290320) (lf 1044942872669356080) (lf 85837127663780156267462668)) (node (lf 16980091067) (lf 981886979388637242) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 1098983324385181746) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 7453367388276404027404) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3342685) (lf 7453367392674450538516) (lf 10000375941)) (node (lf 57727112241161) (lf 9297915703657241051164) (lf 1098979471933669432) (lf 57727112241161)) (node (lf 129207314800843) (lf 114362027860048) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279994892218925104) (lf 1098993765584724050) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5301985295) (lf 107212048367632) (lf 1098976173398310948) (lf 5301985295)) (node (lf 35737416572945) (lf 837761894499958824) (lf 8560235114981610897478) (lf 35737416572945)) (node (lf 16174948497) (lf 747678908379611156) (lf 16174948497) (lf 16174948497)) (node (lf 16846250203) (lf 8117333079141820743688) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220741) (lf 107215269314624) (lf 9002893904764476096550) (lf 1220741)) (node (lf 11511308769138242404392) (lf 927837186387722286) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16980353181) (lf 1044940128051331110) (lf 16980353181) (lf 16980353181)) (node (lf 3195139) (lf 1098953083654602760) (lf 3195139) (lf 3195139))) (node (node (lf 270351) (lf 7084333429808762830864) (lf 1098992666072973360) (lf 270351)) (node (lf 1581247) (lf 927847082126590016) (lf 1581247) (lf 1581247)) (node (lf 66527500754985) (lf 891817742196850748) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211577) (lf 9002920912068589207564) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355901063) (lf 3441009) (lf 8560199058696801173524) (lf 13355901063)) (node (lf 101166412513416) (lf 819740902141902876) (lf 936852083834486844) (lf 101166412513416)) (node (lf 6241738765) (lf 801715506838388744) (lf 6241738765) (lf 6241738765)) (node (lf 16846332147) (lf 6789032397843495747592) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 819747502097350696) (lf 1044942872669356068) (lf 44531361882121)) (node (lf 12282388627) (lf 981877083783888936) (lf 8560280153176907939914) (lf 12282388627)) (node (lf 64327672045651) (lf 945837291984273428) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852565098911132447113276) (lf 8117369107938839773192) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1220745) (lf 138551552344136) (lf 8117459198623085019178) (lf 1220745)) (node (lf 94905178124558541550665770) (lf 837769591886659638) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925349) (lf 1098983323848310826) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 891789696731217932) (lf 3522833) (lf 3522833))) (node (node (lf 4362346513) (lf 9297978747454954586128) (lf 9002893911361545863218) (lf 4362346513)) (node (lf 1597507) (lf 1080977167783411784) (lf 1597507) (lf 1597507)) (node (lf 131957033566376) (lf 945863680263340100) (lf 131957033566376) (lf 131957033566376)) (node (lf 3522881) (lf 747678904554389524) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 882786895388868628) (lf 1106053)) (node (lf 56628003266567) (lf 1134986279256653840) (lf 8117414170323392626744) (lf 56628003266567)) (node (lf 98531217821735768226848834) (lf 981897974504931406) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584211023) (lf 108858899685446) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 3391869) (lf 846767993437601828) (lf 2885902347)) (node (lf 12617859212) (lf 927827290917290012) (lf 909834884116725828) (lf 12617859212)) (node (lf 114912858300615) (lf 1098983321566609416) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023543) (lf 8117233999950018412552) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 95663149309998) (lf 115455969345572) (lf 1543675923)) (node (lf 134152768077972) (lf 7084369475098456277038) (lf 1044956067077619804) (lf 134152768077972)) (node (lf 138003542139091) (lf 111057050353700) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 8560172030501967134728) (lf 1007711) (lf 1007711))) (node (node (lf 1286173) (lf 131954482544752) (lf 909830483788398640) (lf 1286173)) (node (lf 68723839311931) (lf 1080963973643943990) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 860290894866645042) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 1098955282677366796) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 8560117993903508357140) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 1134986279257047056) (lf 909828287046959160) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 1135039055815180400) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 1044949475577888848) (lf 1974385) (lf 1974385))) (node (node (lf 9731940491) (lf 783715955024183312) (lf 114354578391076) (lf 9731940491)) (node (lf 131403384971431) (lf 8855220874082240544808) (lf 1098986069003436100) (lf 131403384971431)) (node (lf 5436465169) (lf 945860934504169484) (lf 5436465169) (lf 5436465169)) (node (lf 2056315) (lf 747672308155727880) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 878307492936286266) (lf 9002812839971183280166) (lf 1220629)) (node (lf 135801968418983) (lf 864786791604420654) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294557) (lf 860285396503117862) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 8560226073697495678984) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572230797) (lf 6862945479326081286160) (lf 990900775847247920) (lf 121506572230797)) (node (lf 16980123837) (lf 1135009369000951866) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 891813887665029176) (lf 16040927463) (lf 16040927463)) (node (lf 3260721) (lf 8560172032700990390284) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1105927) (lf 3195235) (lf 8560172037099036901396) (lf 1105927)) (node (lf 31338833158153) (lf 783712101901647900) (lf 7748515319844572790844) (lf 31338833158153)) (node (lf 981897982089117834) (lf 12818677855) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753663541480) (lf 120953527591004) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892722831) (lf 878301993364799516) (lf 990893079265738788) (lf 13892722831)) (node (lf 11215908654132681310224) (lf 9297996775047603634216) (lf 9003002008747719229510) (lf 11215908654132681310224)) (node (lf 63227757764691) (lf 801722103908155412) (lf 63227757764691) (lf 63227757764691)) (node (lf 2072701) (lf 882780298319101960) (lf 2072701) (lf 2072701))) (node (node (lf 1237139) (lf 107215269593152) (lf 8560226090190170095654) (lf 1237139)) (node (lf 1515703) (lf 981880382318870574) (lf 1515703) (lf 1515703)) (node (lf 778319) (lf 1098983323579875366) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 6936642381429482881036) (lf 3326211) (lf 3326211))) (node (node (lf 778267) (lf 8043564121643404345360) (lf 1098993765584617520) (lf 778267)) (node (lf 1581121) (lf 105558888316992) (lf 1581121) (lf 1581121)) (node (lf 62129453998121) (lf 1044940129527726140) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440955) (lf 936825695555420172) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 8117504222524730900500) (lf 40134926016521)) (node (lf 1044936279962468488) (lf 8855274910680699322396) (lf 9002956967253887303740) (lf 1044936279962468488)) (node (lf 5436383245) (lf 882810539452432392) (lf 5436383245) (lf 5436383245)) (node (lf 16577880243) (lf 7674476113383164837896) (lf 16577880243) (lf 16577880243))) (node (node (lf 82208726765350394861289480) (lf 107213658587176) (lf 936857579513495588) (lf 82208726765350394861289480)) (node (lf 16308920467) (lf 927833887852838952) (lf 9003056054142271029322) (lf 16308920467)) (node (lf 64327135158293) (lf 1044916484390510612) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067049149) (lf 7305739390291907379208) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269787) (lf 1080977173353726030) (lf 9002947950159027896362) (lf 1269787)) (node (lf 103916399648939) (lf 7600923349557583544374) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 107756703440944) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 76973061996556) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 8855274904083629555728) (lf 9002902918560800620594) (lf 352291)) (node (lf 680003) (lf 119852807913544) (lf 680003) (lf 680003)) (node (lf 7449960491) (lf 1044942872669577284) (lf 7449960491) (lf 7449960491)) (node (lf 3260741) (lf 891794094777729044) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 990873288056373268) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 927820696129224720) (lf 7748515317645549535288) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 1080977168320561230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927727) (lf 945866985240674378) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403029131) (lf 3506557) (lf 1044926379994693668) (lf 10403029131)) (node (lf 12617859212) (lf 1080949679992782876) (lf 8560226106682844512324) (lf 12617859212)) (node (lf 114912858267791) (lf 76972189581324) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880247) (lf 747672307484622856) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422740499) (lf 981891932828155950) (lf 1098999263142838308) (lf 3422740499)) (node (lf 31339772796967) (lf 819750795464851502) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139035) (lf 115455096930340) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105595) (lf 7748524298456525225992) (lf 2105595) (lf 2105595))) (node (node (lf 51129505521685) (lf 6420169578360718196752) (lf 1044938474622779440) (lf 51129505521685)) (node (lf 1423205656064114716) (lf 864793388674187322) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7852564517) (lf 909832140035276850) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 7453313345080875483148) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 7305757411287486660628) (lf 2483134469)) (node (lf 31338833174565) (lf 7084306414808068325404) (lf 9002947957855609290808) (lf 31338833174565)) (node (lf 57729796874249) (lf 12818571300) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722695729) (lf 1098992666073096272) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10537246853) (lf 864780748316999696) (lf 7248150564) (lf 10537246853)) (node (lf 1071961176664227982) (lf 7084369471799921393704) (lf 909835983628353606) (lf 1071961176664227982)) (node (lf 7583965257) (lf 1044912086343999500) (lf 7583965257) (lf 7583965257)) (node (lf 8255332411) (lf 7305658325498614562824) (lf 8255332411) (lf 8255332411))) (node (node (lf 1243039678052057092) (lf 107214866661434) (lf 828753598149492774) (lf 1243039678052057092)) (node (lf 9076653869361651826838) (lf 9298023799943902789678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 882796792805621798) (lf 8389369941) (lf 8389369941)) (node (lf 17249050865) (lf 8560235080896750436360) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730829) (lf 756683907872915472) (lf 936859778536783920) (lf 121508719730829)) (node (lf 2072765) (lf 927847081589669952) (lf 2072765) (lf 2072765)) (node (lf 16040911047) (lf 990896933730746424) (lf 16040911047) (lf 16040911047)) (node (lf 3227955) (lf 8117459182130410602508) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 7674737328758622568468) (lf 4765048839)) (node (lf 57728186064937) (lf 8855220867485170778140) (lf 9002893916859104002108) (lf 57728186064937)) (node (lf 5436432453) (lf 666607518017028104) (lf 5436432453) (lf 5436432453)) (node (lf 140753663492304) (lf 127550597431391) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 13892706439) (lf 107212853379100) (lf 882808885621522468) (lf 13892706439)) (node (lf 1466419) (lf 864783493203755048) (lf 7748569370736682729546) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 882786897200971796) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329366109) (lf 990866690986606600) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 5637734435) (lf 1098969576329019430) (lf 12282159239)) (node (lf 1515689) (lf 95665565384750) (lf 1515689) (lf 1515689)) (node (lf 17181671632) (lf 882810541734133802) (lf 17181671632) (lf 17181671632)) (node (lf 3293449) (lf 7674512144379207122956) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 6863008529720864587792) (lf 127550597431344) (lf 1269903)) (node (lf 70922862534705) (lf 1080969471202082880) (lf 70922862534705) (lf 70922862534705)) (node (lf 108807456308923179341512744) (lf 891820491177246788) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277117) (lf 945832894810177548) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9740205152082650513412) (lf 3342709) (lf 8117513229723985657876) (lf 9740205152082650513412)) (node (lf 10994520702000933650442) (lf 864776895999770652) (lf 9003056046445689634876) (lf 10994520702000933650442)) (node (lf 7315628101) (lf 909832137216704520) (lf 7315628101) (lf 7315628101)) (node (lf 2007157) (lf 630578721870413832) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072136) (lf 1080971124227833896) (lf 1098987168514752548) (lf 82209907429036952849072136)) (node (lf 12685090995) (lf 981877083783987240) (lf 9002956978249003581520) (lf 12685090995)) (node (lf 64327135043605) (lf 105014500835364) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153060609606975708) (lf 8117396129536604045320) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3959644179) (lf 119859854393428) (lf 97863783039024) (lf 3959644179)) (node (lf 138001394393243) (lf 864791192066850870) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990891) (lf 111063492804656) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 7674593209172499939340) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 864770298930003984) (lf 9002920932959310135346) (lf 1466531)) (node (lf 1728707) (lf 119852807929928) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 1098986074036666436) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 990873288056274964) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 7674647256766074994708) (lf 1597575)) (node (lf 100616656707719) (lf 79172890951696) (lf 9002893914660080746552) (lf 100616656707719)) (node (lf 1035941177349128326) (lf 131949449314388) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 1044946171204460618) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 3408255) (lf 936842186350477348) (lf 13624270987)) (node (lf 61026184060971) (lf 1134992876326813724) (lf 8560235113882099269700) (lf 61026184060971)) (node (lf 1071971074416656582) (lf 860285394758287372) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 70926621122617) (lf 882780298319003656) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12013707411) (lf 1135002774548742190) (lf 828753594659766310) (lf 12013707411)) (node (lf 65424633258023) (lf 7084387489496965791790) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126020867820241098) (lf 127556167467044) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2056439) (lf 9002902895471056437256) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 7600761199080276983824) (lf 909834881834975280) (lf 85835946946058649289785356)) (node (lf 1548475) (lf 102260219117626) (lf 1548475) (lf 1548475)) (node (lf 16443547845) (lf 990896933328093234) (lf 16443547845) (lf 16443547845)) (node (lf 3506473) (lf 828739304498331660) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 8560136008302017871892) (lf 4630814725)) (node (lf 26940786663433) (lf 756690505076899868) (lf 990893080339775544) (lf 26940786663433)) (node (lf 7181295691) (lf 105015709261880) (lf 7181295691) (lf 7181295691)) (node (lf 111225898279995991999184944) (lf 1044950569250971730) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1140973575) (lf 107212048072720) (lf 936846584397053988) (lf 1140973575)) (node (lf 62125695688745) (lf 8855256902879259574312) (lf 8560226107782356140102) (lf 62125695688745)) (node (lf 12396716465226540187664) (lf 1098955282677751820) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980599003) (lf 747672312182259720) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220755) (lf 105564055601216) (lf 7748515307749944885286) (lf 1220755)) (node (lf 66524816023607) (lf 981880382318772270) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492372788973043740) (lf 936839988334166054) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17248952513) (lf 990866692060708872) (lf 17248952513) (lf 17248952513))) (node (node (lf 990895282651873420) (lf 756683910288834576) (lf 945870276460675120) (lf 990895282651873420)) (node (lf 532543) (lf 1080969471201968192) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 101162318291000) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 7748542315054057996300) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 9002902902068126203924) (lf 13355786375)) (node (lf 101716168335497) (lf 7084369465202851627036) (lf 7674755365147364638780) (lf 101716168335497)) (node (lf 6241738821) (lf 747672311309844488) (lf 6241738821) (lf 6241738821)) (node (lf 7986896947) (lf 134148204101727) (lf 7986896947) (lf 7986896947))) (node (node (lf 26939175854093) (lf 107212853674012) (lf 909834881834975268) (lf 26939175854093)) (node (lf 11289668611578869858322) (lf 9298023796645367906344) (lf 9002947967751213940810) (lf 11289668611578869858322)) (node (lf 119860928987282) (lf 909808494965243924) (lf 119860928987282) (lf 119860928987282)) (node (lf 114852675792889672658419804) (lf 7231925392399170682888) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416376969) (lf 131952334995528) (lf 7674728333653995716650) (lf 12416376969)) (node (lf 33539064487963) (lf 9298239972726016966702) (lf 33539064487963) (lf 33539064487963)) (node (lf 942183) (lf 945860936517435434) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 666609717912698892) (lf 3408145) (lf 3408145))) (node (node (lf 1564815) (lf 819734302656217104) (lf 9002857882564526833714) (lf 1564815)) (node (lf 96718788228421268019740704) (lf 9298239982621621616704) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131957033582820) (lf 936856480001851455) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408193) (lf 9003001976861882023948) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11342520455) (lf 3424633) (lf 8560280123490093989908) (lf 11342520455)) (node (lf 12550791339) (lf 9298023790048298139676) (lf 8117459212916736180292) (lf 12550791339)) (node (lf 12249052440094292082700) (lf 945860934235734024) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 13724936103172250681444) (lf 6567707497755597504520) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 114908697059465) (lf 878301994572759086) (lf 111057922768932) (lf 114908697059465)) (node (lf 16443220147) (lf 1080956277062549544) (lf 1044949470007853136) (lf 16443220147)) (node (lf 12618104422856248573974) (lf 105015708942372) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1139548161054572732) (lf 7231970428395444469768) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12550643867) (lf 138551552344148) (lf 891813885987192880) (lf 12550643867)) (node (lf 138001260044443) (lf 100061330079798) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 115455096930352) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 882782497342357516) (lf 3359007) (lf 3359007))) (node (node (lf 10773348921001831055364) (lf 864770301345923088) (lf 8560235103986494619698) (lf 10773348921001831055364)) (node (lf 15302435010) (lf 1080983764853276744) (lf 15302435010) (lf 15302435010)) (node (lf 68727060930667) (lf 936857580520210502) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342663) (lf 747678905225494548) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p37925 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfd4228445387ea114a271c3f709c50f861e383e0a6470fd4991442387e6108a2c0c5812851515e024933aa8ab012c99e54538c421952a28c109289f018411642b5845208bc2dc82b48f031e040e9544d807a0ff241bc84b106d1f0644087c0a89701840f054498c42193a803c11324ad40068009006a88f1dc443a544580c244fc116534f83124d3a211c0690b7e108aa21c1f70d821aec17a513f81aa034401443fd87d20ff2801c573003e08b2270c3f709c14006800900309ee44fa800c4ef09d64002a20c1e5071a05cc0d1543f89de4a7294fc4f709de4a7aa1ec18901920782a1dc1730a9a50e4266883b107a227444887751066068c0e284fc8efb1fa43be543982f21ae42668508a86f1b041c15413a826438c7f684e921c910160228404a86b16d42f154338c3a186c2c154318796054c198487f910221faa17c0b503814fbe230847b1f8d49be84192a909da4c2292bc3e9007a04dc9f783fc89c319d4270515382fa02c40dc51478e6e1be2803d00722a613b48a35043a08649bc2769256a85b46ac80e84ed239d138609584e0a8570fd42fd8582a85315cc00f822e870b0f241c2542783aa05b2a12c5ed0116158c13d88550f4f1f6c3d3542382da07540de54218242138aa0fc5bd0b721ca2a0ec27f07050b860f882e0a8370b1459a541995262eac1c68bd2a82f0fdc09084e0a4d313b493454158d820e12a09d4131fea13947fb541389e613b4886541187ee138242dc85b0eaf21243ab540f82a60cdaa06c3f30b66107aa05d2852522121494d540983e616d41155407878e0ebc1f0540581820aaa1c3c3c9070d500e1e486c1070d06fe0bf81be856f0f3415b53ff8b161762314c2b30c4b18a4312858287cb1d041f253fda7fa4ffc7d684611fb94ffe9fe93ff08be3ec2a00c4350b160ff29ffc46527fb3f147e084771f4d4fee5a18bc1058228329fcd3f91d96039c7be53f981d203b473353f788ce118c95353f583de024413e47f190921fc29f9c115007613bc9ae93f1a6ae04da3b8c8490ee14fbe3f987738fb61dca9f6cf351e8213ac78653eb88ee11e473b53e9a7d213d42748f3aa7d33cd42778f40a7cf15bc2b886cca7cb159c2b486cca65716fc99553e389864f8606784a2a7bf0f1c3a083e0a7bb1cec37e53db8e820f8a9ecc611078a0b1406082a8a7af033408343b387664f5639d83e2a7a71cbc1ed411d816a02c408e806100514f462c793cf80624d929e6c5930bda07bc045936704f64f2e3d08788a7931ecc3b453c7812209ea3d9c8890f654f1615f82c9138d04160678104a7874f0c2cb8593255d4f0e874858f21d54f06125823f21214efe854823922414ef69de92990b2a4c0a9dec58f0b224a6a191c3c306454eee3a887eca7730c9c99553b780524cc41788334a76b026c22753b3830205f422747a9913a1ea27ffcfe904723ffa3bbc8910eed4ec635e86bb0b054ebe0668108a75b42bc89282391da908b60f9822ca757026c228532b83e64caa9d4d1c508c246da9d3d3a525324e6494353a5a74a118c2308fcea74b4b7423d8fbca74717dc228844d00461b0c2c153a184724422790cf091e621184790539f878e0f929cec1cd01e9151635f85450df94e6e0ba850aa73311a42308fa8a69b03649a653978136114a9cac3bb0dfd4e4e7848f3108f639ba9c8d391253211e47e7539188ee11f47d4538f9f964bec23d9294a71b1ae40bc8368a7170f24364861b0e514e261e486cb0e51100e0258402a70f13dc089813883ff16340ff53858b5a015c20a538383fa4e0603a937f8f161d464458750a6fb1884329537b820202e29bcc05300ed4dde0f5878903fd4dd63608728a6e71cdc37b537190be1e329b7c7450fd54db612681fca6d715ac2b2841ea6d31b5c27a8684a6cf07ac01b8200a6cb07ac100485f90f2217a9b1c6d90d091d2e3a588730d094d860ac81e0a6bf13bc08a8138a6bb165c100535b87de196c08a84d8a6b304e49abc78f0edf218c3b753558c3e194a9a9c621056d4d4635587bf113a21ea9a7c6bf0a45195e1fa934e8ca3194438d8656a69f17ec0528450a68f160c31686670e514d163d9888910e11e569a28794a683038c9a39340a69b18ac251531b879a0ad2380c62b094d04760d580b103c2047498d46ff8dfe1c5c380531b83e602e401481ab26354d2e0a9834f02d94d263ce87fd90921ff29a3c02b0801202638a86451136227443247f5911220223a2c7450fe94d164448856902721ac409533d87e24cf23d0c8890f414d0e23291a490531d2c41448598b4a104a3a4c74910b11ee63a587b88fef1d243fb440187e210023cbc79711161ed29a0c033006242a299fc88b0f2d4cf62cf8404a6770fc42ce840285630f3415853399eca16747b6533791121e5299ac3f108054cce3db87a390f21e8a3b1c86b0ec54cc60ab815500514cbe0a8814f00510f8e1e383e2a65b0604291532b80d208ba994c39d07c50f761df83dca64f11dc7965325a64a4864231922ca64b119c23c9212a64705f40c08452a6434c84917847b24254c86234846324394c7e0f9801f0ae608c20fec1eb03f922c6458894d11720b1448348b19162246c16088c291630b0c16688b0a63b018498dc06503c14c6616182cd13a54c5e98b9319005a00c47a45319a62e39ec01b8e60a62f00bc01a803b1cc5) (ReplayFast.packedGroup 6 0x422a91c045080154860648106aa3f062c1c2551da75246829c7c10904e2032c2ed82310b061a5c9c754c5a0e64c0c27b94c4aa370f74a8cc1a52a2f1dec3f25515818603d2a5fd4bf07f9544e3039400a9171ce4a4555118e6e4df2a87c721293954362a886fcaa1709cca69c17329a554260bd817d0051534e1c894d2aa0f1d8c3bf5505907a205aa81c8650c85540638c871f0df953fe39c86c10df953f6397838f294953ee7c48f7f08be3e0aa7cc463235153de21e94f58c32122aa79c6c5070a19be3378728a9e31cfc1f154ef8e921e2aa76c65d0f0d53ae99184a6a9d353a423c8467233d53a68d284632371539e2fc828aa9cb1b241c354e38d7e150437e54e18e861e249b2540181821844a0054df84fe52740eb9402a9bb05cc1c681a4a9b70e4c39783dca9b3030416080f4a9af09fc38b871b070e075ca4e54d582e6534e35a836aa9a31cf42ab54cf8dca050e43987de827b050c09e8028a99b098c73754cb906a13faa64c741273d531e05d81cd0c8d531694c94c380921002a60c1cd294952fe3c987f2a97b076c0b654bb8d7210f428554b9a6620cdaa5bc0c7091952d63658526a73f0d649cf54b3816602bc01454b1881252be34a814d09fd52b60428102a957054c19a547d8c1e51f2a54c2c101825292a53c047017152961ee947f01e9528636294a0a947032c08454a183060bcc1c4549f819a527613f931a8e0f181c396853d02ea1acc21e86e50e0e142aa4dc83b0ee9526637294978efa2262a4ac1a528b603d2a49c1790a1552461398292a91f0174116539da73a0692a46c5b50459522e2a38556a9130604292548789de4a4aa42c5bf08411c1e3ed88968c8f0dac139931a8c83191c3838640a9070794a40c73507b951fe3b287e4a8fb030c245547b8b36178aa3cc8690c8951de2368f7ea8eb1afc292486f8fce21baa39c16103c151c60ae81e0a8df5074043546d82ea1acc2668508a8d74fdc07b54698c424c6aa33c62b2635519630c82aaa8c7029c14954619d9e3b7427b8e7ca8bf16741ff545d81ee4fdc322545b8ec61de2a22c8290fdd50ee3598508a873091c85a43e5878e0f92a12c7f10f05507602c805b03c1503e3a68782a80b074c429540181ea190c9fbc76710dd4fce30f84a4a7a71acc43c53c7818603da9e2c61f0ca94f06275900ea77f39ec2778eaca76f188415953a38f960da208ec04702394e6e2ca9376a73314bca1d539183de50929c7c3cb276d0ad60f982b4a70f0f2ca074629879a18a29b6c1f328894da69e093bea6bb163c9b448a78b2e4d8a452d391271d228e2a59438914311a49fb489f8066500244ec3c5280922461e6941c911f0b2c9e2488b877e4f4a444c1eb27e522062f893c690f3152c9cd485987d62162435c03b26b907fe0f581fe9097116c9cc484987ea4e8a420c03d270d1fa62c6936c85bf07c416f41f983d607e21efc3bf07bd0aa61e282a884f307bc13c427d83de09f213dc1ef04f511161f68444881f0fac207441587d61052192c3c30649085e0f68216842707b4109421583da0852108c1ed04210aae1e282aa854f0f14153432187860c821b3c3c106cd07ee0f581fa84ef07bc13b42e383e20b8a1edc3bf07b50f661df83d888230fac208441387d6104a20bc3eb082d13561f784d489b70fbc26d44d787de135a285c54b0a15122e2a7848a8fcf1fa43f347d38fd21f4a3e2c7e90f891eae3f487aa8ecf1fa43b341d39096074a3bdc84b0ef52076425881c8fb7212c420476590961d92006c7db00191f663ed87d88f271f6c3c947598fb61d623dec7db0f791d36424874c90572124415409390d6024a434c86b10d1206e435881a900b21ac402482f910220ba41ac8811069200e440880290e72244447483d912220f2408c89110211f3644887cc909f2274427474f913a1d3a41dc89d107520c644e8830902b227440a47cb913a1f2a3dfc89d0f7d218e43188728faf218c3eb47c990c61f22411c8791045202e43c880a8fab21e43ea47ad90f21eb2410c88b10411f1e44587c68f0f22243c3474391121d0a412c88910491c5645187149137229c38a4855913e1c52429c8a50e2921464508714909f226c38a456390a2158a426c84f0ac51e1e42685628f0b21542b1478390a6158a0e9c78703a51dfe3c281d28eb71e0c0e9474f8efe074a049c75b012500363a7800c8e9b1d3400647478e8e00323a1c743001908060f5858f04010db61e0836c86cb0f041b2436987820da21b5c3c106d514262a5850889f7153427d44fd8a9a13f2280c54d0a0113fe2a684fe8913153c244448d8a9e123226cc3ef09b150de1e49436880b0fc4202542b83ea50aaa0ac3c9282950861fb9420a77316fc9dc53f58be24fd29d9c3f527654ed61fa93b4a72f0fd49cb53678b264d9a9c6c3c127194eae1fa93aaa70b0fac9c2440387e2100a9a9c3cd26a551660249334a853012c20042b3879a0aca15cc3cd05710ffe1f883fe88ab0fd422a444f87ea113a226c3f508990cce1e58332866f0f2c19b433987960ce226ec3f709b90e261e4838887070f241c1438187920e02117c1f3045d08ae0f9822a846307cc11844df87ee137a114c1f3045110861f9842086630f2c198433587960cd2994c3c926510bd60fb82f4851707d4145441f87e6107a20dc3f3083510761f9841c88a3)) (q (ReplayFast.packedGroup 6 0x1634ae8803b26ca1e443b895cd09ee04da33fc67f1a66185c6a38cf70e4e1c741e383051a6209446a5864f1a5a09a431b8ada9a5734ac69a867f1a6633dc30b8d470b1a574401d93650f221dc4ae69583027234f46a184f51a72353a69ecd4b1a7a3262ac1cd4b193257440cd8d431a7b11d469e4d39860a167c20295be9a57326423d8d4a8cff0e2c14c95831a5e19fc6a783c9079a574c1ae8d2b01320a2c6a585fb1a721184af255d3aba204bc1c59583061633dc30b8d4707920f1c1ab816b2ba62b12ac1c9511a82560c67b86171a8e1634ae8803b26ca1e443b895cd1932066409955838cfe353c67b86171a8e1634ae8803b26ca1e44ac184ed2bcb568469a467f871633dc30b8d470b1a574401d93650f1e218c09786770cfe0c444a88d4109de229c6a555d1998a05a4ae855d384a63172ae8ccf70c2e351c2c683c9078e34c412881fb0f1a217cae983091a6657945628145146e0e446968d4b0c6e574430455e58c2e09a2ae9ccf70c2e351c6988251078e353c350826915b956fe0978b9d83ba05b230bccf70c2e164c6a5461799ee185c01d93650f221e3c3eb8b9d1a9e166cae995832b7e576c1cc83b71a65576eaed8d330332067464c8d4328b2578e6a58d3508da34f62a88d3cabb71bd429c8d42ab071dc4ac155d38d9e574cadfc617173a56fc6a755d98cd21a32adfc59b0d1a19a46a084ed2b7d574e67b861700764d943c887712b9a04da33fc65d0cfe34baac1d5832b9b04540898d4112a234ba5ceccf70c2e00ec9b287910ee22e7469781132b0613dca2f8d34ab0733dc61cc03b026d2e7667b861712a222246a0495187920f2c34fc12b0cea0bd233fc3c90796196432d82f50256350230bccf718720f241de83cb079a0f1c66295cd07160c0c18482fd1a62353c69785970cba352cae883b7076a1a7c64c828d1a5a34ac12481fb0f1e218cac18951173a2de459b8a7f0cfe1a141b083630632185c29c95cf8eea069aac1ccf7198a57341848d4f0b2e0c0c698869f193234b412481fb0f1a1eb402383b51a96181c16a80dd0172026c69c84612bb11a7e66295cd0606029c0b395ce8c2f165c0f5869f0682213c0fd86172b05573e6968d3104ce574a99dc04b26755736ae68d2f07920f2c08f82f50cea350432c8cf70602353c2cb82f91a66352c36c95db0f1e218c34284eb2b9d576e6a58cf71a9e4f440b38c5caba317b4ae88d2aab9b576c0b295ccabc3217c30455cd9a960b5c1e483cd061a0a641488099051617ec69c84612b994cce001800504fa4ccc17155dbabb634b2aeec50d0a91576e67b8c5d03be0f1c12595dd1932040c07295db13615776aee8290abbf131408455dd9a6633dc62e8031049607e43c6885f07920f341e380991a960a2c2c995d10ade159caed95df2bba2b12aefc6090c5e1782aeec3c707221b7451b81b51a85576e1ab8266abb3515c69a55d5867e5752aebc771026d575609b94470d05574e64c81df078e317408180e504aa26c2ae8c3c9079a17a42f5828b014a34e2ae7d5b71a695736a2a8d34a6af04dc9ab81fe882b10bc2d280530829572e01d95c9826e4d5c0fe55b78b3a0774adb53ff884e16949ff55c782ce099aae2c5b30841570e2cf8404ab8313dcadfc3ff1a6956f6431878eab77197434155b9849634b2adbd3352b6a012c0b655b58b3a1012ad9c3cb079a56c602e8228aaa71844aa953f3898a4fcaad7c3c10d6a213aad6c73503ce0b34a5255ab83ea07cc15955a98e7e4e7a337c6730cdd569e35a86e4aa6b00a489f9534ab4b00ec0fc55a38156078c0d255a18b3e5162acfc73d098e155aaced31b056e0a0c10e8582ab371a4435154f5818e53d2accc7190e4a193aacbc031049e165cacac07726fe07f2ac9c18b0d96148aac8c0c9019600a2ac7c08100fa00a2ac6d47f07bd562e0b995898d6a0da2ac3c695029a0c92a4cc53d293156161aa83e4ab071e4c3c25581a36210a48d3557fa3ae3d0c1259118aafb093c85a557b8b320ff2a4cc391293155e6abc957b21a2092c8c4557b84b2094c85255799d963be41268e9aaaef0eaca785575a66200a41738334aae70bac1c2555d82e60e4435a955caae3172c585556f8d221a9aab6d3fd11424a2c23d92e8824b04a409281e0aad72b2c58494d514854f561d583e2875f0ebc9ea556982fe0e840dc5567879205fc0f055658a86155a60bd565182e300c25a8be8982f12cc25e8c16aacb28ac50b84b11419558e31580d90949550e0a69542aac30dacaafc7cd0fbd55763e5836aaab71ae4a4941bf8a8e06faa89c1e727b21cd43d487dd07bd540e0f1872d0156544a2f3c84f2a0517962f285650bcd4e760f187650ef64e72aacc0d504460adaa83d50701e9551e3159546aaaf076c19c55558d661b92aa9c2c50c8555460aa8330aa9f1f1444d554d818603045a4554ba27e0adaaa4c3f707ea1482aa3c0d9056d55160bf81bcaa871a5419154cba9962062aa0c18503c154fe03680f6aa7b1d042ab553b8e2e1c6c29281d7094554e6a4b81a4aa6f1dec3e8549982e61ad4a4c81a4aa6b0a0498d553387821f2c3a7836902960b5c19a553182ea1422a96c21905660ac4392952caa5f0adca96c1db066d05de0bb8368aa5709fca33c0d928cd54a610185c304dd4e3e9c78266a9e70f24a79552780865074014552583ae) (q (ReplayFast.packedGroup 6 0x32d462c80531b2a08cc114822b003215bc1458cf90bda11843c18d0d0ffa58242284d958b4a07c41f484611a1a57f467c85ed2bd61e0a65ac7270e3a56cc12f864f19f633fc31b86a11805318632e83c907960f34708823304a608a411595b32c2e00642b785ed05163182643c4cf1a9e36547048d1f1caa368c01f8951273638f4119865b09d607f43c8878f0fe2218c1fe847b114e10a4212847708c232d46e78c871c5e392470e80410202026c0db80b89b2b0fa46a794251a12365470681eb007e25449cd8e010466196c27581fd0f121e443c787f110c6227c34296152bcb180c3c35425884e57cc4a8939b046650946918e41007e13acae6d4bf03f950969cd823312a2109c2d283e907920f2c1e68e111a2a196c27595cd046215bc2b882f50042047c1458cc119f200f40f785ed284a0ff2ae6c42707d20f241e583cd009e006400d805d05ea31642bb889f05161fac67c81ef2bc94e6e1e483cb079a08a4115801b2b99384601f81eb084e16941f481fd27361e443c587f10e920ff49ff85d70cf237ee3008786899f353c1e483cb079a37ecb0e96212be6133c00d805d05ea15c4335822b1bee38446478d27046657d2267d5f307960f3411482310466168c2678d051be607ecb01c78b0e92175c3f6c6371ae1133e1e483cb079a08c42b882f5023e08a411989511a9e580c2678d091c021fb466c56039a46390467887ed807e07fc27694be899f0f241e583cd046215c417a811f0042168c2b78229046625442678d15198213b401e83fd0fda1d242eb863719f5133e1f481eb007e07fc3c487910f16580c3a287f10e9211841fe85d718ee180422896070f0e120c267840eabe7353c1e583cd1b22365467e8da5007e57cc114823303fe08cc2d2878b0e92175c31b8d68abe700fc02e8c6504a657cab10c3c907960f34b108df71b2219ac17a82ff0042006c118856f2c470a2c14856219a9e109c21a8d091b2a3844706846105fe31dcb0fd5fd052158761e483cb1bda347c72c8da3007e254433582f5060238f40868ced09da19fa6fdcdfb2bc637b2b0dc0990515583e0db8290ac13120c20955e39caa11dc2368e490aa238ba6fdc3cb079a583cb048dfb1bee31bc6f995b300ba08cc6b882310c6e15942b7857103f61e3442f95e2abf300ec9ab55e39be61a3436795f90c1217b46ab4dfb87960f346fd8c8b1cba017411885650ade15c434695f92bc6586637a8290abf30f241e6828b076e026414c55e38e461c741db86fc9bf700fcb0a8d4f08c231dcafe8dfb0bda3184ad98d510c6e356c21382332bc64d926fdc46118ee585c32c86632c3131de01f96151a9e31dc6fd95b3084e08ccafc561987960f34b038233045208acad980190ade31fc229850d08ee320ab03c3cb079a586463f847708f6320cb038c50ac3300fcb0a8d4f07960f3402e82310aca15bc0fe878d0f16217c3a496190c6e35f423b847b1b02326464e56198bae182421386cf0d1a3842b0bc461007e0fa4b0a81f1109a1e143fb87932c2e08cc0ff56179a9e0f2c1e68229045656cc02780190ade31cc63b8451084e120c42c56159a9e0f2c1e685a30b4a08c402e8c72ac13583c6a783cb079a341462c8d091a46109cad9805d0b4a08cc67d82310c6e15c42eb88572c12584e2308d0cac130fa40f895fd19f217b4b048786ac1f07c46a783c907960f34b07823304a608a41158d051a12348c02780190ade15c42d183e9086a0a2c67c85ed08c23434228848310b21fdcb04884cac1f353cb078dd71a123834b08c435007e353c0fe87910f161d5c3a496110c6e35d2b08c3cb079a175c2d18231009e01dab07d5ed1a0a348c2308d0d0b4a0fac0f895fd19f217b4af587830cb2582633196091a2958363f9960b8eb201dab04c3cb079a11dc23d8d19192a581e286809b09c6114c00d96058ade08c2af5c033085e014caf55603806656faaf6c42f006257b2b00c0312be156fe21780532b7d57fe018878903fd57f61e483cd2bf717ec052828aabf307f43c58d770e9257de31b85d6abeb00fcaf9c4352bd957c63f995ef8f2607faaf6c0532b2957ae3ab8076abd300c40ff55e58b4a0facaf255e78c2e0ffc1e683cb0aca08c40078400abcb1d143c388590be217b424184511c41578ea7785d6abb71dc409c55d38ade1142ae8c83709fd57362b882f4ab8317a49d555bfa6fe01da9abc11326ad56e60548138ab0720ac3c84d4f87960f346a5c5bf00d208c269ac03b26ad33161e583cd089a113c2b780190461185e66286171a69350e00c80b8998b33146a184771a95351e3c99364998b578c30bc617285233126a0d517034534e6247841a9a67123c32b4d2f8a1a137a696c5a5081d31762b494168c2f34b430b8d4f09ee13bc69a8d4118ba34ae2b48cf78802004ca084c998a1a4e5a62ecd2d0c2e57046a746179a5a573467b803b0c2e350c2798d350b3e101462e87910ee204cc0cd94591931185e69695cd19ee00ec30b8d2b0f121e443d987710266351c69c830505f634cc697838d05c61964aed868c9a8f167caf14d3d80be108269ccd2d025e0ffc69a84ed1a8219a44a8830b0dea1a32698c59f07fd34b6ae68cf700764fc4695ccf700764d942c285991a6a101462ecc5d19ee56e4ad2467fa7e24d9230bcd2b0c2e530c69a46178cfe353c67b86171a8e) (ReplayFast.packedGroup 6 0x8ec3f6803f19c20c04803865905f207fc3c8878f0eae218c0b38d5b00a210d403b4d5b98fe323c6ad84eb0d053836350868299c31fb401f84cf0476170c4a8820307920f2c7068ce519264ffc27584e519ea33a433582f50026006c17d81ff0f161d24af38c55284a133c2d385d70aa2338431d8ccaabcf0774036816ca7ff00fc1f484cf04764ffc62a95f1113d4ffe01f84cf0476170c10183c9079601049ff8cf50cd60bd400d82fb03fe1e443f883fd284b10c4a128ce0a7ff2544672865b007e133c11d81ff0f1e218c34186a102d63342706c7ed007e0fa4267823b12a20f241e581ff0f221e3c3b887f110c6383427b889f273631fc0b581371b6a043435082f50cb21a0a706c03f099e08ec0ff87910ee225447068d4f9a9e32ba706c03f099e08ec0ff87910ee2254470695f51c8a004c00d82fb1b6a4ffc2798e392bce31fc02884351969579e3c58749099e169caf385d70aa238a431d8d7cabcf170c2678203086238a4a12c10104d2021a9ffc10d026d38363c887711a9f045427681368fdb133c11d81fb0f1e1e2c43187491be61fb46f984cf0b4e08ec2e182030e4e1c741e385d51a9e37dc17f82fb1b8636a43278d7104d20f4456d4e059aae371e14e8d709a9f25446f286a10cb636a417b82f91b86335427788a6993710dc2d280530bae01d425a8412990f10bc9bc4c838b4a18d421585d698f701d442d85d698e718ec2eb4c6d993657f465547d98b4a175a3a9c6692821185e2cd9334899f185c1e583cd2bce133ca048263190e1f64a128c830ea600fc0198c588ea70f2c1e685b504620064007940904c6353c6368d0919f6316469384290612340c1e88c730ea6037405c81b518f51d4e1e583cd2812098c2da823118b2353c6848429009e08cc03a87530f5a0f2c1e694090b3633ec2da823305aa18bc2ef4c7b9a3211dc6914c7399f60f4462c81df078e040cb0189f298db16641e583cd0b6a08c402794090466098c6a781fd0f221d5c6368d7527fe318a636c59907960f34a04823303fa1e3c3eb87910eae0f2c1e685b504620064027800f281208cc6a78c6d18f631cc03b81b5031e06cc2148e051b8e0f441cc86dd1c1931b63c687ad07960f342da82310032003ca04823304c6323c2cd830918da0f440a285df0c5e0b5406e80b90531320ea128c8707960f342da82310032013c00794090466098c6828c6f1ae200c40fc87910f1e1d5c3eb8c82ac0315dc1454c8380e2037464180e51be637a465180b9031e06cc6e183d10dba0e62affc1152beb0f241e5895105ea19ac72253bb86160c3c2cd86f52bb131ce63d807101ba02e2628c113022a33f44a88d148fb30f2c1e685b504620064027800f281208cc1318d4f0fb231cc2ca8c511a1231646608429006613dc645d37927760ff2628c595007e07f43c887570ee2314406e807118aa13dc09b8113022a31944a88c7e98a3165401f81fd0f221d5c3b88c8b18aa13dc09d8c511baf063c05c4c8b80ee31ec21480b919b2063c27b813a98e734146378d7119aa165c01881fd0f221dc43ab807101ba039465180b9031e22240998de5022625446c847d9990e0f2c1e685b504620064027800f281208cc13187d91a0a31bc6b88597006207f43c8875718e601c4641c0dd01ca328c0da80b898e7165c637803103fa1e3c3eb87910eae35c400c804f001e37a4639807101ba02e40c781b32bfe370a639c59718de00c40fe87910eae35c40278ca301ca01c23ecc3cb079a16d41188019009e003ca04823304c6353c63987d909e234646418dd71c091f662ca8c8b006657d41fe95eb0fe603743c987d92c0207f4b01ccfb01ca3252b00c0b9031e06cc0fe8d0319f63464affc3d10db60e62afac4291c0a11dc7064c8b990611dc6454c7387960f342da82310032013c00794090466098c6a78c72abe707f43c8875700e157ae01983fd277601d2639d5eb18e531eeaf9807698e731cc64a847b1a4531ce2ca803f03fa1e443ab8c732b2e3146628847b191531ceaf98c73084a154463d55f380e210a46ba80e5194d57ae0ef81b50172578e2a88108990f0f2c1e685b504620064027800f281208cc13082631a9e33fc6d48c691b5a166401f842903fa1e443ab8075190e037405c83cb079a5024130826318d233fc01f82331a9e36b4214859903fa1e443ab8c87284a06d46db84771b7950961e583cd281209841318b9c990f36b46b58ca100a6321a267d5e7099e50942c6858b1a0950966f685991a3d133eaf384cf0c2d4ffe2148076a737045409b500787920f2c72ac11f05e938be0b48cfe9c230b341628b2e97170cf45c54e098612349a700c50d09b9375e21495969b2b13dc8034cc5807e33140fe4d5b991e1a846344cb58076093caca4c8781ca01d2630c669282d133e2678d4f18c2375c6f68d051be616946438c6f085e094c018960303f9321e6a78dd70b4a56cc12f82331ae236a431b86a103f631dea7785d498c3133c6a78c870cba578c6308d091c1a31dc129961098ef353c70684612c2e31dc2f695fd1ab53186af18c611a4600fc65a8c8b2b66097c1198dbd03fa1a84662c78b0e924ffa65ac03f084e169432e81f107d2014c12995ff2c021d143c383fd082613c42758483087e39347208e210a1a3312630d5e3084e169432e81f107d20f241e583cd18c2)))) (q (q (ReplayFast.packedGroup 6 0xc5c1e483cb079a0f1c1a48d270cba0b843d988710d0a2c544ef8b7116ce030416081e729f90d261e483cb078e2dc45b38309028a340c1c68a6285df33f464a82ef0226356c1a48d1124ae10c42128d1f1a120f562d98d3c8693133c18b8cfb047a00f408983cb095204dc3b4876b266e1ecc3e382e106920d142af873307a20f5410994a913bd356e0978c5186762e72177c12f06760774177810102d92186109855f05c10bbe68882d588da348a108c95105aa341468a82111a4e0c0417d82ff198233fc68184ed05de33e426783cd078e33ec14e83d1165d084616a8d0504221fb667c82efabfa0bba108c2d50422348a3d8c50309b21e9641682cf8ee604da108c2d512a2345432d87ed192a34142758211200e33041e483cb05ea004c086802100360b3c342803d099e4d8c9ae8d031a320bdc0db8cff017233ec11e80dd053a1e943d7c76f026d1e963d795ea85df34342308d22859f13ac32d83e9099e07b443888630f42209426c8503059e4e5c6868d5b11010b3e26781ed0bd215bc2b184210b5a3422108cd230aee373c67c89511a2a13ac32d84cf0bda08440058c5119820bf468186d90d0a21c43d08d5b04f508462bb8dcf19f217b42b4857112a23454275865b0422330417e8d030db236b443042118aee254468a84eb0cb60b3c43a82110d090b3e32d8dc0842304bc2bb8dcf19f20bbc2be89511a2a07dc26781dd0db21b5c6818d1905ee06dc67f8cfb053a0b3c108804102d90b3e6e78cf90bda196c044827b1b821e92108c4cf1b9e33e414e823d007a13ac32d8029009e02e46e080dd0f3a1ec410895d5059d21861f484cf03da21843c186090b4e18bc2ef8d1e9b8313b46d6c82b09b2140c23093971a19356e14e8cfa98ff4cdc10a47ed85aa34141ccc5911a450b5616a85990b2637ca16ac951099e1fb46ad95e7007e0b541cc8caf192604542768c7f197a0becb038ca098ff579c6ad87ed05aa0e646498951195e00fcb0484cf046a32721ccc951099e0e6463f8e3d1b5a370411a8d829b8300fcb044dad92a238f42768115007e133c72c82fb2c0e36e263fc95118fe13b427984f71c8a38e42cd866b0d1a1bd472084612c3e385a63fcc7f1b5a19dc6e095f1876a0c4a6e0c951099e080c1e483cb284a0bd42b885690bc6099c02080b90136222470b84611c8136b66e0803f1b5a5722a12c013004202e26e0d425099d31fe01f8c7f1b5a19fa676c76f0f1e4d9263fc03f12a20f241e58ced0cb2196c17a8013021a006c63f82332b9131fe01f84cf026e1dbc043878f18fe36c611c81fc99db00fc4a884cf19da0bdc6d88235111235f26d8c3c9078e07f4b0487910f1e372c3b8886302761a141c88393158933b601f8951046607f4b04878f10c6390445382f71b950e664a88ced0732334417d8cf505ee334c672865b09d600fc267816b18aa08e40fe878f10c6229c6784399867636c418984cf046e00fc0fe878f0fae0f241e5866b05ea004c0108cd319960f442cd83989b63254417f84cf046e339401f8cf509d6196c0fe87890f1e1e343d0933710c61eb434186851996133c11b84cf051a3324678829d0bda181c168827b067e31a6003821085ab579c01f8d5b12a2133c06e8c69046e0b546728c931b6233d4275865b03fa1e3c3c68ccb10c61eb43428dc1051a3324678829d2bd7181c1694dc186760c4a6d8c4cf046e037401f82ff03fa334c3c687ad199657c46a7ccc919c357f466e846119e10b562678c69046e0374af3803f0fda25440fe87910f1a1dc43ab87ad2bea33846a78db109da391463f81011afa38a417f8dcb1c820f4416a4db19b5a133c01f96069b5b0434aff4d4f92a213dc6a7939b18fd353e27b89511a9e4e6c71e4d4f82021c9c38e80850ca61792670c4cf007e08dc0fe87910ee225446a74c69abce00fc6ad87ed12a258546348caf19263284b0482fb197931a606e803f12a2133cb0b8db118d2338427b81fd0f121e3c99b88632c1231fc028960305ee39046e588a708c2157c70b82152bfa0a746af4ce185f639742308e2505ee587a634c03f099e080c6dc8db518d213b4b0480512bd63704214859b1b5a16cc6704db1820205ac6d8846d1b795826b0481fcac2f33444a88ce505f633d432d84eb007e33c40fe878f10c6229c17b8cd2ac2b133c11a8ccb099e08d4b0a8d8b05f635aab0ac4cf046a00fc4a893652c0758246be55e79ab625442678ca31bca335401d95e72c0658240fe9611846a35c2b04c4ef022a4fc2b03c2372b91580e06e803b099e37dc17d82ff1b52370c11b81fd0f221e343ab87ad2bea31bc0808d711bc20f446f982d58c720b52afac05100e1579e01d89511bca133c1e483cb1ae208d40fe878f10c61f5caf38d57051a02646e78dc31be6159c2bb82f500264d8c6fb82fb1b520f441ccc3991baf1b3c34643999bae0e629b1c4ef0cb64d8aaf3c9511bca09cc4448df705fe0a426adc7ed200e15dc17e8d5b2bce328aaf8c29d07a20b3aaf3cdcf0521356e17c84cf007e356c43b879303fa509611a82371ad5356e0b38d5aa7ff0a741684dcf87920f34b0d4d5b85f2356c2678237047231a26adc2fd05f2401c2b486590ae20c044a893ff099e080c1e48e3d1cb2373c13684eb0d0a356c1c78ac8a7ff133c1018ce09ab70f1c56a4ce184ce178a3f6c951099e) (q (ReplayFast.packedGroup 6 0x30d467a865d26ca33c4665878f0f2617b414e88630f0a2c8c1da86850b5616a41b0836314a611dc36a884f2b9d0836106846104f908361068599007e365c66e81130cfd0836106827d9b4a133c1e583cd1b0e0a7458a8305062e36f2106c20d199a09dc3c4882508ee33a40db86f50a92140c2868ce50127046c04942778b3200fc9b2420d8b3200fc18293650f1220942368477032a133c1e583cd1b3e36dc18b8b1504170a746c04195836e1bd42a485030a1a065408a80930aa236620cac5511c51024e33184d8811f045c108808f1b1e370c669803f0b32044c04987910ee204dc66984f71baa13b46e5866909e637346e884611c023722049c4cf03fa08d46b6408f822e08440498ca3193e324c01f859926ca1e243c8878f0f1a1dc442f830b19721ecc3d08c33011e1184636419198da03162308cb88127045c108809319aa00ec6c88c4306160c440628df30b264d943c487910f1e1e343d087b30ee2217c0478dad1aad023e3eb8113099e0d742f6808f05be09e410282d4818b3354367868b1be600ec621859326ca1e243c7878d0f421ecc3eb885f011e355c6e785e90ade35c430486370c5e177c6f6408f8226133c1de835d0bda09e413e82e3072a0e5c16f8609054a0a8c047865f0cc21cd40ca831d2809024e1858311012603141398290818b354cafe8d9708c23692049c03f0b324d943c487b30f4219dc04980c51a9e0d740c8827904ee158400582e283230d1c26740c5807e16649b2878f0fae1e443b887890f661e8426783c9022613b427980c506ba0b7c9fa82e30ac2196413c827d040a0a74151808f0322082c10682d587920f1c099839306ae2b12106c357159d082e19d87230e3a1b3c37e839708da065416a8551188d064610581910d19082e2b38e4d1c423264720419186761b3c1cb8195189e0b52062c4f3007e16649b2878d10be0314afe8dcf0bd215bc2b3857703223934afe8e2108ae154471941919bae1824230862f1aee18dc2ef8e1c818b13cc2768d5f1ac219a46b284611c023572049c599007e0e643b6936502260fa426781ed077a0f2c1e683c70f121e443b88139032a06440ce8509071a2dc4597831d05b6083410587870e8617a422180c51b9e024c61d877e8a131ecc19d84cf03da0f241de83cb079a0f1c5b38b23172e0b8c18e831f04160e4c33186610e862eb40628bab0e661a9c44287db03a614246258541174d1db6089833b0b3200fc26783c907960f341e3835d26ca2d9c5918b970f220c7c14e8771027206541778baa8733133c1e483cd19c233241ae8b23068f0a7466542ef8e661a9c1ef82078fce221a08bc2111a0a325408b820705de38bc66042ef9a0633f40ec812f022600f418882ef031e06f4099876d068e1f543678d231ab633e41ae8396868f3704691859102260fa426781ed06ba17b41a3868d0ace166c68f85a70692198c68a8c992c250d2617187bd0f090d1e01e81130cb219a41718d150f7613b4aed42ef8cee340c3f68cff099e0f241e583cd06ba0bbc5258a5d040a0d5c51a42ef86ba33fc26783c907960f341e3819503220bbc5868b1f164e0c7c399835702d61a9c5518c59110e08fc3f383de85df33fc61b84cf07920f2c1e3829d05460b545b18b690e660d5c0b583df156a31643f0824710fe1ab216ac4cf077a0c7410281d30fca0d5c1e483c7158a2b34167c73307bd081e1088d05022e33fc1f48c9519fa133c0f6820705aa34543318303060a3304693803d0b2a0a346918cf90bda0b3c3c285a30b5a11b42308d091a2234e468642d5840e0c0c1828cc11a4e19742ca803d07d2325426781ed051a348c67c85ed05aa4d7468c82cf0f0a16b423684611a123444686848f0136143422742cf82260b3a16ac03d0226083eaeb8874840f0c0c1828cc109ee349a08bcc95022e081c1078d1509da13ac7048cc0841f081c67e84cf062e0cec10183cb079a083c66084f31a324eec68f828d05dd083e19d84cf04060f2c1e6828d19f233ec11e829d02ce099c5504207840e33f4267831706760f241e583c71a060c2c1078d1507ee04841a382d519f10d1e023833b099e080c1e583c703ea02640148cfb047a0f4455b807f04cd083e26783170cc6046c17087b50f8e33ec11e83d1068d081e1a48cfd099e0c5c19d82071a4e19f4186816718b2090c1db84cf04060f2c1338ac2840f348c1cc8d150cc6046c27282e11a321eec3dc81b50eae081c1848d03041e0d746e0ccf91b5b373c5b5c5670aee1a32107c3c907960f1c5b18b6b07262972103c59107d2133c0f683c907960f3437a8d031ab633e42f6835d0ac62c34999820f040e059c1fd807718b1356eafe96128733348c391871d03b2048433484e30732346429295fd19f2356c18486fc9ab70f241e583091a061b741ae8b6a873319a409084e31a461434b0943498676330427684f709e634546938d1906921bd418543498cd233f426783170676080c1e583cd0d1a4eec2b38d1f1b9e0bbe1228cf919f609a414e8aa085ab33ec1ae83d116c5045e1cc8cfd05de33042678317192a30dc16a80050012046408b83491a22356c1de83cb079a0f1c58a8b7113be030416081e72a0d0d26267816718b2090c219960d07f90b5616a8cc1099e0c5c64a8d110692356e19d84cf04060f2c0808cfb04ce08f455d4349899e) (ReplayFast.packedGroup 6 0x42fc2ec88270fee11a485e8451091e120c85d84138b4a10bc02984128bb31364281845308d242f22e3c8750b52196c1f786850d064e6c3b488250bb2171c2e889572bc916a608a85a90cfe21d4330467f822a575a2d4c259216d083e2c285650b52083c119825b048e19fc8698509213119fe123825b046616143b687990cfe1e5a3ccc565045e1e5e84682f7211d1db69b1819910ea1dc49af467f864e55e232fc4210cbd083e08a820f0aca16142d481150ace19863d285d98cb6045426c85030842114c09b876b0ea2176464390f48bb34d7423a85d9085e197e877855121e117669bc846921d916a608a83968a130c9c117431d863a09641298f62863b045409b876b0ede1d443c781ff0842321c7b3400d801a0c7473c44418b4a10bc2ec431d822a3dc41298d34801b04542c2802b001a44747a3825306390ef699f8746863b572488e400d8056003475681150639003623a81150ace1614015801107de0ef4885846922021144151848321ee169421780530826255c3ff87732b7200321dec11500560e5e12995c886c310bc42c434785ee09c218fc585063e0d1c98a911b1fc60454015831c868f159c2b2802b0022003c1a391191e863f840f583bd0cb604540158011001e1364281842108a64b449768053011a0d821a3c65b022a159c2b28347267239d41cb83610a121364281845308823f0a284c1eb077b20b43c9886a872f014c2108fb886c307ac08a83ef0e861da409b43479112196c08a846921fa1ec4229431fa10a421c7fc8f5d0cb64d9c3c788630d0a1b5c23a907f0aa241c218ed3f126cd0b7e38f871905ab1a2c37c42a38ace1594247841f04fb006422841bf875206fa106c285030e0e02105c11b05c608349b241958f5a1e620c8c23503f9045e39983db040e1a9a047c84f10f61aaa02ac1170422133c04780551b22328c66a828d0076044c6ab81910416371c0ca42758b2e19740fe821385c208363d98788841758442674195832a1e240fe855b0ab20b843cb8212832b4cdc3d988608323045c0c88ca30422364426783171b52065410583051bed082e267828d1aae07b427784f51bca37a443587890f4222042848dda832b133c651828d1c0906466518195042236442678ca303220c5c6d4828d1aae044c1c581ed07920f341e38b23165e0c1416d8df7076a0edc4358df314a62d543c481e50dae1ecc18e4195851a355c6e384ce83230a346ab84cf07960f346e38b1480ab023c08b8211032a324c1088c9f0322044c6198599007e0fa4105805519420c1416a8cbc80ab133c0f683c9077a0f2c1e683c7062e08dc5b38b1516e207f41b0829d054609d41da83b70f221d345318b8d00aa0794a6d874f0fb9082e0898599007e13b427984f7195e32c465e866904160c14650420b899e0c5c11b81fd0f124cdc3d987f505c20b7c2b0855f0426085c13a804f00ae329c20e84dd0906140c28684451955065626782030e4e1c741e6828d032a082c6668d5309da13cc27b8d9d1b3e369c1828d8d277636946b482371b46193c18f420b832a082c279847719e1082e0ca820d041609f427684f7068e39447248e390b3619a41db868c868f13dc2768113041a166401f83e9099e07b41a381fd0f121ecc1cb8e45061e05ac64780510e86024471285098a1a32641ccc57709b90e5e27684cf04060f2c1e686f5060a0e5c14e83991b7209a418b8aa0873313b408984cf0b364eec6da868d062e196417043979b064eec6be4347899e08d411b8d8b060a35aa13ec4cf19d209f467a8347046a332a1a3c4eb19ca166401f84cf03fa0e5c3c4855d0b4616b43fa8cd908361084241801b09be140c2868cdd0122111213ec599007e133c182936519a233c46658789062e08dc2f6829d0f424cdc634827a8417133c11d85a704160d1c67481b704fa33441cb830519e90e5e2cc803f07d2133c0f6865d09d607f467287890f0e17a42f88c9919b909f626785a70476166401f831703fa1e2499b87b3042e0024170865d04f90d1e26785a70476166401f84f119ea0c14668831703fa1e2499b83470425082e267823b0b3200fc08984f309ee07f43c4933704fa06dc7288305099e169c6db83170416084a13ec4cf0476166401f81fd0f121ecc99b87a10f260fa413e436383ca546a13ec4cf0b4e170c1c581ed0e4e1c74327827d06c60c1472e8d8b0bda0a743c2827905b6084a1b1c7270e3a170c32784cf04060f346de8d6b063f09a414e8637155d09f6267820307960f1c19d831704d20b7c1098ab714662afc1b0829d03ca1cd4a8d420d851a133c10187270e3a0f2c66484ed09e613dc6af8d611ace0c149dd8d551ac635946a8864f04d20c5c11b8637157d0656146803f099e08346a98cc906c60a346a981130b3200fc1c584cf26ca35943c487910f1e1ecc412877110c604e4230847708da35746b0827d032a359a13ec65d05c20b8c3428683062e0c7ca6a86d50d5621fc3e7420d84fa133c10683971b460e646328239079a35a414e8aab08870d5c18743999ad2133c1e68235053a2aac132830e872f166401f83e9099e08ec0fe87910fe2227c632816b061d0d8e11d935684fb083413e81130b3200fc33f431d85c20b8c18b8361034a545c44542d5807e133c0f6886b054b044c9f8427d8b3200fc1f4838b099e07b41e483bd079a))) (q (ReplayFast.packedGroup 6 0x162c01f8c929abb166ca1a4d5b8b5e16c43944d558d260c8a6a9c27f12ad353e2a194d09a8f026404a931a9a7315cc2b585de9a6b34d421b842b1e2d34d6963842d1e6d349e033841c9a4707540dd4d1f8b6e107a68cc06303c1345610f83369a07095412d957c99ff13c427b907e99fb345467e8d03085e33fa67ecd1519fa3c242158f0e9a2b34646818d1519fd346667e8f049a2b340c21b927a99ff33fc94b4d038866340a688c113198134362d382149a134a0c94286d724fd340e21a8429257d33fe21b842d250133f667e8f2f084e3c5267ec431084a3c6a67cc2392be533d62678239046a318a678c0cf03c133a6674847708c24982674d25108ca492a672c6230b053386335868c99bb028c28a845299b31c6c39086f699ab50f4aa0958e99a7131c083464782de075c3234cd183ca5372666c65d05c13326213944c998300ec9ac81fc90bb0454ae547afabde21723aac7af0ea932f60f5886b2796220265cc7fd0f2132d601793789963094c2c68d35001232d2657d365194f1e443b881329943010404c937a8d0713bc341475b8eb613fa64fc11509de04da64ad5bd03f9324e12881fc991f00fcae64c8383de0a744404c7380a25652636c58d049a31ca634c65b0d051fa601b87e898cb169c028824704290fbe1f784eb113d315612881fe90a31a8c43f8850986b196c61a935e8eb720d43ad4c4b8cba1a12623c01309bd30ee2bb84e2986f21fc3554b69859a2da261ad4470d0930ce37e83050ded2fd619a833705d208842c14baba8b2040a5d3c3bb0df92da639a860f03ce12d459383de96c71cd41ec4b27a8f21f8a586c29d04292ad602f841c94bb14f425d80ab03c61cb41c982cd2982546a4abc6cb03160e1a43ad4e929f521860f9826890b301a4a4247ed874650523eac73726e91f3e1a883368f8f044c32e813727920b8a3dac12528211ec612c95f68f33015c10a47979a8e20b23b6c5b50a111d36392864c8cff0c7c1ff465f8d7e147a2d4c56f045910fe2fd8452863f0124022804b0056004400783f9099615942c285670b3e1674006831f09de10fc0738f4727d24efc73c93670f161d242a88f3308b63ca422884211e3e558c6418233047608b476040e7801e0044015831f09d213bc21f85850aca039c7b88fdf04a607f43c487910f161d143ab87490b5210847dd45a9993615447e840e7801e0044015831f09d213bc073911d0b52445a2ecc259217116a62a884752215039e007801100560c7c277843f0ace16142b282530b5217649788451090607f43c487910e8a1d5c20992d5091e4c0c21b80e700f5176604684ef04a607ac08a802b001e0fbc0fe87890e86014c21092d48b53003c008802b063e13bc21f82530b0a07f43c4878d0e8a1eb427784e90ace17642288483082611d42d485670cbe471c31b82d3053619861498299073e0a2a32fc2a30aa24b3a2d4c0e50b520a8c8da45d98bb2154423492ea8bb3042c32885a908d246f496f8637086e282a2d4c0e501ce471a21fd31522363f8c7a293670f221d5c2d491d901ca176421f846925dd10fe01582a3087e4b4a2eccfe3262a11d498045a98496476218fc31f210a3fe47488f5d26ce1e443ab85a9049640622d4cf5d08d2419c23a90710546416c029807101ca406221fc05300e10c7e1f7831f1d2639ec74a8e6103d6196c2738e8f26ce1e243c587490bb210fc23485a91d1110fe2b384691d12114c2288515087d17661268e7c8b53161431a8e8b05463a1c2d28dfa887f31542c284751d160a8c2498e870b4a17543508e81072f058c0f0431f8ace16142b2831f072e10fc2d48ffd20d6094c22881fd09061e243a2841320be123c23a90748b53159c2c285650b523fc4228865f0906176232fc2591fd1176623a8ff305463fbc21780530826582c3ff45a98b52176423a90608bb3139c2a890648b8f060429345a984a607f43c4874509ce1144241841308ea108482c855120ad10fe7fd906906c211443c484830e8a104c21f439788d20e5c844443f884241721cbc4e7210211742a8907286c3094caf4431f8aca3d241298397084256fc7a9420f801201da006c5670b0a15940158011001e0fbc18f800d041e0d847af8f491ec207ac32d83970f121d142d48f550bd61e1c2d2843e8b5311442418413087f10847a9439784a607fa1b0c5670b0a15941f7836121123fec32d81eb04a6108482e93770b4a1d143c38413087e120c228906886c3159c2c2856508ea0d847fe8ff3072e3fbc15184691fe10e5e32d83ef0b4a10bc4ab846908fa3fc47fb845308a2120c20987f7109a180c2a08bf486c311d412981fd0f121d141b0907508d241ac228848f0906104c82f436184a607f43c587490f1207ac1f7865b06c211a41cb842120a90d8632d825303fa1e24412874508ea114c228850309061364004842106c2415c2a8847d20b10e5e2d2842f0f0e18042eb420f8ace16147498e7b1d2a398432d93670f121e3c41288630d06229c3508e831d020bdc73f80930a06114c2348e88801b159c0158011001e0454006865b041e22247558e63072e20944388eab0cb64d74753855108ea3a921cbc4d90a06114c18ec4691d45083e08a85850aca0c7410783970cb604542b385850aca0fbc2d484750bb207c42e3877126be066c32f805301521d322ecc4750ace) (q (ReplayFast.packedGroup 6 0x582aab9c721052255ccb16562f9a2a55d2b16c5f5051538f6390871b076e38f414882d50df207d4a7d86892bca007c672562b8b3653eab14c5b70835589e065815700d54cc600e8019001e087c998806a9c7b0edc71e96258bea0a425cccbdf14f60e445cc5621a0c241cc2309048ac3f0edc3449146ac3b25c42558962ac2f2504255894285e307dc2c182f1296558560fa82929c7b18b49c78e3cac271ccc39a8c029c7b16e41354e299c525294a7d8e3d271d584633e92a8abef1544952538f8e4e1c8438d8d5b29f6159c3164e299c520d5c057861f2c12186c05980b50e421c9413882670c9217740f98109271e075c0ed83f7263e05b429394ab0602567c17e91470a912f3e5dc8bcf16e24ccc5e2554f8d2656f2a56c15102c6553a714d4ad019657dc71494fb2bc915e62b98578ac1b2f045ec8bcb26662ddaaf2c7270e421c6caf2560b8e4e1c8438d95e6ac1317cc2285607a5524c4421392ceac07172caffcf3d2bfb4b2c21492a4abcb09c413583512bcd553eaf2954eabef042c32494a4abeb1c9caf7c097012a0782af5c00f0022036a8dac063083d13fe3488409236a13faaf4c5d115b5579ea0f8230ab9b4cbcae68028abcb16bc2dc826e96632cb43828b30a7974f2c99955e1828a0d5ca1181bd010601fc0bd817d005207dc18555db85ca1fb4aebc1d5066957562f993aaaba312b421e92dca9b7536c97f55cf874238361768e0c9d733ae41259092a88f1a4ca239300ab9b04fc0b655c983e6099aadfc34f297556f60f283931116081ca7455b981564b42acec5710aee18b2acac3ad27b553f62a78da30d7253f2a8fc2ed2a3d562e19a833302ae08b2abec1db021155560ed8106aa9f08c413745798af218b2a9ac17f0742546e1728384aa2f07cc0fb8332aa2756bc35a83912a0b223437155038a9a367435994fd907a2152a7dc5af0bbd33963138ce4a9ef0bb41c254e98e5619f435354dd89664ccaa6dc551261d2e9e2a38ba69c8b053472254d9843601aaa6ac5cb2601532e0fb83f70cea160aa03c353280d53061a794aaa9770ba4a5550f3a1e610a487347058966030c99946ad83ea07cc70246a98d5a1c1435454a98d221aaa6b3cd6704aa55e2a52c35704e1525e1c786b528f319f4371546d81b60782a28c71b27a9511e4428409029a5742a1ecda3280354146d253e9829a4fa29f9c0c72667053499953f1a92e068a9f4c4ab26654f2e5a484ab16854cce204869526654f2612682351d794efe9199221084e48529ddd48f28a14e6e12c823f0496425a87bc72b0cfa43da9c2c0210036036a9bdc2e5135d4dde1d694f0a6eb053427e5367843209a29acc2f5061d4d5e7e686a11fa14d467378fcd086a3ea23cec79d0f314cfe1e186952a9e561a99cc2e506214ccea65848ca6430d341895301867e3892977c3fb08714b461fd85391f594afe10c834d04d1499e873824b1e1d492e9258259049a3a923a3c7510e8d498616b8d54a497441c1258f2ea36b07442465101886a10bc86e50fd9d4a438421a910690b7014c42d87d8a0e341c479850f78a6e1ba2877c12703c143b60678097013633c474484a09e874c847cf8f9508c23e5a792cf431e4a11a473a50d38b5a105a85fc03106c210bc02993809acb1e846b250bd807e07f263fcc7f0f1142ee7a192ab08524b4284cd5e10f1941c694c842925811e662d68798a0cf4d44ac3505583ca401e1c9888a838705d4a9c9554835349cc2a89266834f069c0e181a885ab1c8438d82d49fe3107c06a82b09fdf3c5c034862b1a3d3f8e60f8bd1067e2e227b8c36f061d2afe56d833f157d3d9e12b823d212d3d96032822e9ebb3d7477c82411d613d7612c823f22693d5612a823d1d2d3d4e88c8eab086a43a27a4c5cb156137ee6fd90e908de3dba78dc18b0711387670e90ff21d2117c88a4f1780d208b278ace9704823aa23cac5a718ca1e542eb4e599d4a39648704f0586a61792760cf1f1e8a109c7894e8980ce1082740c637253138f62618e3c9cff413c67f90869ca343247288e9a9cc3446487a842721d11ff640e88848f3b1e743fe93849cbb11a42454e59885243ba728c429219538f62b38565275e38f23dfc02f1d3d071643d88870f7e1f9c19281c507b5393639981e71c930f6c61bcc370fc1391620484fe9c5338a4720c1db020538f608480cf0c5938e621784352505216e42d80749c67059c1894e2f84321f3a714c5670aca1c9c6f2810319e203343164e258d261aaa70ece1d21ca119486f4e1d88c211dc87d4e1780be5032706c17f0709023e349808e9c1321fc4334e05819a0ac26fdc46d08ea3d926f2c1d70205375e95792f108c63f926eac4912755374602f841e9b9b044c66645098ad21594193850900360bd208ec1f3023933e60188cf8986b13bc61a420b8cc6082a6e5d5ab2a693726312959c9b8f0b14a004dc183ce52926dec5891c191ec62c387b0998b162c6624db98976540a6dbc1e7295136d601d81fc9993162c66447d587921f526d6c2cd2a25369606394f69b4705e4a5d4d9f83ce53626cec52f28d935761318d5c9a2b055c68a47cf82a61f3a6ccc3912b15365e0f294da913f0fa444f488183de2202435c1eb10d5363e06793f29b1b075c0834d87802a005ca194d67aaf2092412b8ea89acb022c6b0c5ed04f5357e28684529927) (ReplayFast.packedGroup 6 0x334af14e3d810a38f2a25c68b0b4130ce390871b0dee30cca25545b88b611b48cf4efda8b63bf48d384252361516e8d091ad084e470aa25d62b04e130ce390871b18652c9e39a8b272905511e601833f17014ff60b98362a7e30794b2e53c19f3e1174917539fa77e10c42159210840f1ccc10383dea71f1c9c9b0c12509bd4d662e58644a0ef41dc275904ca5871cd41ef50ef822609d2321c7350c8540569e090149dfb10ac218919c9c8b10a47dc4e298e6a18fc706c86f29012fd61a6951717e913ee34884fa9a2b1ad40b98d149b0f09fc1d382909a2b4fc43724c1d84fe0e7c1484bb5876e2a7e390871b0df2596c344862494e32a7c1c7839314e12a7e54f838d17692f3e9ac831296f305ac1354b73810609c22a2c3bb0a892d6639385f5051658ec04e81e093c7072c1b4448d93c60b34b2f4065891a1c9c1ab829905260e7c2fa828b2c7602740f0815300ca058413348a1a7fa55b4450847d08f24a3a103c2070d512d2e21e8fbc966307d4147405780ae085a514d5fb052527d61a6966093471f2ca8548618c0e569a246ce290e4a218430d861f13ea02c4246835102a6345406d8a292ace06b449fd61b052112364fa8861091a38a449f8b31134524fe430848d13ea02c471489a3052224fc0bf962c966302c40d6893e93eb123471489f4962f150ca444b13808202e2587c53d0a6614e460e4a298e4e57d4a3649f593ea57d40a98161295927d66a189f50171285e94d8551255127d604195e493e34c0c2a8931293c338444f08bd093c7597c1608b5e93c30b045a849dd93ee287416189ca870f0e7c1c3493f86a2187c30e8727127e09ac03f815f28d92186714848d06ae218438d939f11621c94a5289a30082054cafa962e93af05fc1d28384934f383450049a384e209a402e960a933f43bc014499984e209a403f8230927f1c9c032944b0461244e390961f2cb650ca47fd45b01e123161618996918304ac27148b78a821bda45acefd0852487a459d29b258610a4799448d8e364e7c24647fd828a05b2246c3571c521c949b085dd0c361234a5d95172cc2361ca19961b004a0a441da80b8891b4d842ee8e290e421234b0f83b7174e361c382d6510521123630593610c3e22cc38d86492a9a17742ab85290e0a186c1ab85af0b8638a4390899f091a29ccb298b6d127e2f0c5db8bb917760f0c34994330e56153c33e95032a2622d2246c8b7091a2cc43fe960c891b1cac5878b6f16e22dcc060848c8ffb12e459880c10d26078c0c7872b014e2f3c33e86a3110a1d943fe80f0916f2de459b8bcd29ba2f6a45acb952c8e2ef23fec06d04ce350c118470591664d8430f85dd0e42182c16087052c3e0edc14881f52866594c47f890d018612cc99989128e0b4d842ee88b3116a1ccc0f382c10c3e186c1ab85c30e42182c38287fd0d264c04b2e888507160e4c41b82912c36230445b8a4e9183599cae7868c916f29447228a548ffb2c445898b17162a030c246c4b30d22102433e848d0ffa1a8a382cb1d16962d143828b58916b187c305954c91674d8430f85dd0b8638a439088b313fe27cc4ec88b7117227d434994332c3e280439589f91c8a20c44fb887b0cfa566a459d3610c3e17742d785c31c521c8446287331166587c1db9147052219dc0fa9433117a22d445d86930d46221441b8e45118122ce30f861b0c9217741ab85af0b8638a4390871b0aae14a44eb88b31332267e51496670afa1a324ccc733133a267c4cc9447134522ce39983bf0c3e1c8430581e50726595c19f88b3116a27744f089df2866153c348867d2a06544c4d349d78e66283c4f38a19288e289a4d3c9e32c8e275a462c3bf0c3e38a43908a0d118e274c50b88c513ca58942a780c72866269c0f289f1144a1d6e34a8409029a1d6a9b0c3570e4a4e3c31193610f9e054ca55966104c6586c14882fd02d94d861ab962b0b5e177c9c78e292cce15a43938d43284a08c413380410172034c04c809705224d849acc39f26b1599e1da81450625599642786d10d45598e1628a4cacc31c84392839f2baf0b94aeb8384acbf2f7c1628b36ac4b1c84b12565d8d260cfc72449f182ea05cc4f8565b876e0b52869c05721a558961da962514514f761d893dcac1b29d453c94dd818e5372aa6d54d2cb60b04b068bcb09662f02b2dd54d16362d0c5a494dd16ad595e3999637040e595ab29c909058225029a3c7270e421c6c39283b705221be40fa868919ca17d49a34a29876a28a41484e0d93aa0b0c5164a2983ea586c706858293e327c4b238a28ac9b594cb2656598ef6069ab2ac607166d506e4f98a0b0586272298cd65526322f741608b5ca6334c64a0d5655acaa28aab2bc6ab1c4a1a444f05655a63227fab29c2cd058a2caab28c0990171593e00a80230171350e0078d42ac9b2d041608bbe83870e4c0e1564b884e1f62b24c5dd0ca1591e1cf951eac8b0edc14c564388be11e47e1420d873e0b9410656418d120ba418650ef8e4e048e09190ee974f1c8438d8ba6ac7f0ed414c563d819e130c083555daaba1f72b1dc0a12c5938a60428e28ac7315d42bd862cac6f1ccc1ed457987e615e2534c38f14d115e61fa85792c6b033c2504e498e663922b19c691162d58c6065806aa7071c8414683852c591ec62d287b0a70300c49c141f980624e040fc406580ca))))) (q (q (q (ReplayFast.packedGroup 6 0x5b2656e89bf059a2c1a89ac235049244d2a6cc07f29b15b1e0f383dcad8b0ed4b61c14503814d663989358ad7b183c39885cb0c8a219c43688352d795636ac680f4ad83054c0b64ca78076329c0fe56bf83ce081ab5ec81d09fd5aeeb55849ead7319a426e56b7a34247042799012ad6b099c2da85dead6715c42ef52f3a5e64ab2b58c57123694aee95d91a523aa13dc80b56af86260c2c33582f4ad5b021c02c805f094956b625a95acad334624b4c90a4ad57108403184a2ad53017c04356a7a34a10d476b56a595f6172c57c4c37986e0f7ab51d1a5239213b480b56a18bee11324f1c7e10fba1f043e589e306455a7e39087170c9d5a7600c9622ad2b1c8438b865290bb176c2ee93b082771664276885c826b04ec0028134ad2709842f24c7b80a618dc2c382590b4a10bc63d565f887a183c39686070a621acc31e886d0fb6207428581cd0915596e5188a43058628da9dfc4f309da3f4a51ac38f14694d1e85a90af085642aa54fcac714720e345684a9d946e2b7c1c88ac493eb0e3c54e499f89ee52fa47bc5cf0c81009e01396448b034cbc66a402791ee040405789f5076e59ecb4a80fb2d26020403e8167004e15e44cf830a804f5a4c4fa88f7076e59ecb4a8161268e1c9c07d81e1015e02d438d87210df21a2437e965b0d5a2a7c2c0802704fe15040c65347acb61c949a393869c1318f470486a2a73f4efc9cf921b084a48928a7c23d04ae453a9b1cab105862b727fec58f26c536e61628db8850b0a147fe561f8b32597aa03c6bb2c3d1cee39d9406aa3f1b2ca8f54b78c3252daadfc6972b7d3c5e2df8f169bab17cc6ea434983e20d22b3dc7210e3616bcb3d86f8ad3746248be842722fd59ee34585e2a25344a411b90b49fdf59ec5c1cb8306820d0c5b645b98b723fba5c1cb83067a2f02b4cc23b223d4e9e23a845b1f2d3f169d38fc508da11d422d8fa6ad2f48cc899823b21995a36b46969708da11d47ca56979f3211ec90a568da46a48742378f9ea27318ac1fa968d2c11435689c823b21a95a56080865088b311ac22c919ead2705ac47b569193062624266897aad1f17cc2264fc59f8a1174237928e9f8b3ec422b8fc4ad1b008c312568b89da52fab44c05f1a3d5a1e85794bf2341573eae7968716820aec5df5687857e0b245955685884a10c492e54ad8b6e126c6e8543980ba594aa16c4ef1f554c2e5918b2f071a294a979d30b09da421a7fec187070d3fd67fa94391ff93fd627584f71fe94056a56901528594aee95d901d09e2403a95dc4f509e646aa795c2bb05922d4247bc8f72c8934d669a92f3257610bc7955683a7d22b5ab40c649021559fe390871b0df92aee19f8aba820b130c082567d819a040a54fc3b7153d44ee2dc822a9e2b3c5489d45819c0a1604312567b95a22bac19f8ab88c87190c961567985ca50da475c8eb15b559de7659189048e447ab3ac3fb0b9610f49465673aafe59c676d8253216d4e868a893a11e6159be73384351f2939d68c4917d086a3b2a735ce6b084e39d2969c43508524b4a437c5d10b9e307a321c86f0c853cee27884e51e7559b67b18fe9033642ca9e4c1f505214e6e997816c9e2b4e6c9e48f14acd72aac56a82c315f152fe13b8599007e52fab34c595223507e612581f8ac4b0afc1648904a057409c81984eb20553abe1278eaea4af04542769256a68f16e41db8291055e400c9a3509786260c9c1884073806201cc9bf93649d7b165c8ed4e97a12e3af47548e97048a3a6a75ed62504a208dc75e5625ac4a3be284bd66904b6090c1279096953f1ab454f5669acd2423412390d0acd3094c11c9134acc33c8422b846d1e4d597e2c8858b2231595e2c685930b324aaab29c5b90459591e884846121f158e68ed84f72035589611d8eb0a477589427b84ed2475589690f84ef242d3a36b128e851d1a13ac74a5625ac4a13dc2768f3aac4b3c4c2778f0aa87313b4888513ba8723b6489d8e98a8735894a1c908aac4b094c11c9128ac1b3b641288e98a95b50b427784f7234544ee129823b1d5d423e32d86849d67423c7818e9d04763aca847d13b21b6091c847513b8472094c89d519da1c63fb427790ea91ef27d447b85af2cb6178a768ced1234246747674ed1a95a46742128ed0a95b52b476a519d885a10cc8ce48f791ee55ce263865091ef23dc9d796252c1a58e42bc80af2cb60edcabe95250e4e1c8438d93472ae6507cb1894b2ac1b18ac31385792c1958961f985b72c4a347c00e965b176a4d1ab12c5b707e618acb06d65b268d5436a61958091ef1c8438d83b72a1923ae565838d1485239647288eb129a0afc48348eb85920aec48d48e591ee239416188eaabcb579476a91c3086a4682af2d5e5086210dc76755e59db210cc8d355e380a233e2ac0d5811db23b442138eceab03560421784352339573e5538ad105862ba2aa6cae9095a2b82a85c68b2a150b56390871b0df20b54a85c68928654ff61c693fc957f2afc5835503a42a3bcc21a9232933f07dc4cf512380a6014489148c18cea2302a6ec03b1d0952ee2c981fca63f0c2c37a830e986716449e149f59866188430d871b0e420edcb2280af05221be40fa828b122627d498f8085015e1884133826b05f61924a929382a95b10a48d65489a2fa45fc2148eca9c7b46a48d984291db530ce0428c331c7a) (ReplayFast.packedGroup 6 0x6160c2802890e3533c1ed477383ae149a361c18b2969126e39c86c283e3126c3b9854f0a9a30c42a98a230a820ffc4388c09109a07c49f14871944a5bd433e8870944b153c2a68c1317f607c425c93e3144921c6b7a854f0a9a2ff460a84b903e24f8c4384a238a9615345fb854d0a96153c60784b70972309467b8a229863152c2a68c3117ee12dc25c8c252b3e288a618c49b0952284ca9d85568d8715042ab44058d861b1c2c141f183e21dcc39087270c3e59342028e568937126c0f88c751c9630c42358dee986331d40f887731862126c0f88c7508e6392a63acc7508d611c42398cbb28ae37d267cc59709ce1b6c8474c758ee60ffc24d8c4d9bd611b47274c31a8b232da616c4a90aae2fec39e84b7185530465fe84b71859284e2a7854d17c615342a784b709723044acf8a128be3382c2128dee8937153c2a5854d093617c46078bf7096e12e46128d8f144517c6286849b0ee65bd42a7854d07fe17c46048be307f637646f3842d09de5c2c63845f1893614343b983ff0be25bd42a08c310c3e53ea622cbed096e3062618c54d09521294067884d10e212e45fe867d17f521c6513867d144921365f684b9143517c60f896f50a9a38fc7058def09d610945f6449b909a1454289850d03e21dccb7a855307fe21c424e849b188a3a2469e81e1188617c40198c30988b16cc2dd8c4d0e5121c620d96d30b663132426c54f0a9615342548c0f17ee126c2a984b70ca63092411c0a308a519e62198c888be316546248c31086651122e9c46f197510162368dee83e35bd425485c30be218d423681f1080a21c422d84751bba329404d83991bce174c6ee809b0732379c33c93ab272e126c2a685530a8631143268cd709de306233cc56f0be619e4223841f0a86350a33cc54b0a9a5c9461243998a1a0e646af45d388da16242e9882d0f264f3c68345d38cb6037404d83f30a961534b8884db09de0024086811b19ae364c02381f70052563c683806918e233e469b44bf821a572a202c5f10ee610142f8846d2e4107c62f8846d03e25c840f885f10ee610162388475266a012465941f18be211b43b981f1085610dc6ec840518e907c62f8846d0ee607c46ec84751b1107c62f8863508b65bd423685890ee6153c1f585a51a5a1fec3fc87450fee218c414882310ae12fc2e9847501ba07c46c48de71bba329404d8dc483e316246c48ddd194a143464c88c12e2e17a46c9867903e221326c4c40528b2314c6548c972e3a0d822f8c5f110e31dcc1ff45f19bea11bc4388df52dea170c25485f109d63624328863b17e117c62f884571c4517c6235843b1c86393cb89850d0aee5084b8c8cf28123153c2a580910be2111267bc61f27c521c63b9843107fe37d2410c65b2e2220944388dbc8ee71dcc41097050b3a15a467b91b51c7d5c1621b842b0aca1004a91800f084231d28dac31f080120863b988210b3a5c1425486510c6a46d2b82c59d09523624328863b236b15345fc4ffd893a46d2410c7730b3a208465b859d08ea395a410d4c30ee7159cb7a854f1ffa5c54b918df508ea116c6528ddd013632649d593971bce1454b86882d104e20943b9882110e25c3cb8284be9b8b3714b8880b909de5c7ab87c0dd0ace026c64c8de71b8a5c3c05c57258aa61932b91d7151bea5c862388deaae3f011c66b571d997234b2622c0470172026c04a8097188a51c2b8dc4f702695c6627b9716ae2b5bd47fe9714ae2f152c5f7571588da1614692803f288a11acb8a544589d65112b8ac46f08ae5c52a22c3fd288a5c42b8ac5672e27393c65d8e231932390ab88c54b0a9a196c26a5703a72e127428a81e09ffb5c0c6fa847508e2116c6528deb2e2237726e2c1b5036e335c7fe8dc4ae23026c2b393ab1932379c9cb85152e1a20b43c98d070b0a4f3e4358cd702ce4f3c638570f8056011c64f8cd6ae1b196c621856d0ad6152c2a684db021a045466b8047036a00a405c815119e15c2e0b38cd6ae13026c0145707813200a2b82c6391ae55c0e21984250ada15ac2b3856508de11b422b8cbb189e383c6468e2327561274020805f1d124e5c04d954100515bd6b8196f51bf15c0e72f84752e03530c65f4d2d8a9e153469656ff84a236d2b7ed4452df7152c2a6811509ad5be60908028adef014c20856f588da397ab79c66305c106462cc8190ade31ffcb77c79306c15bb636c858f0c114576afd84a2887f029421f5101a63a08c2761d15d22c610bc76150f3adda440487956ed9d523a7c2138ea0add315bc2b385e290f31acc21e81752dd221e2b75cda32dd3526cad1553782e6534ca9b95a2a0d34204828845f20d15b8e32b96e308a15b9e8e991b908d23e22336c6710cda1ca2871c4e721c55b96275910cadc7034498d56e18b6a08bab6fc6670cca1ca2b6ec26128695b6e2a8937ca8cb0ffc2ce9448829305040a4913e818f031ca3256d98e7a131c9be56d786ae1792961c2cd25855b5626096cf8c3e5a6639e865480f71a8c03cc7110c89000603d800100f12abeb678aaf137a0b0456d49dd93c22772894d69922520944122908aad4b5a9457156d3883658a4b68c5bb0e5159366ad85dea8375ad42f25229ac9a506a45ac8b524515b3eb6782cd058626aab67caa5058a26c2b66c859056e18acb1448efab023c5447756cbab5600a489f805d056d)) (q (ReplayFast.packedGroup 6 0x17dc28984529bef123c2114df3887e519c2274ded846617926f4c09f0926113a6f0c5710ad2177a6edc5132d41003623d800d08fa478c23a855123c136a6117940900c24c6a006c47d001a11d4a14901f0aa2408a512c2a3091e4cd400780112ba6107a073c48f083d00360068013080100365128da900da04bc23a846908f6029c073945f28220ffc6988401001a47e46ed91f281cf2894a088da9025e11d423480a728be039c1ff859f1bb647f427791f89bb7159c151840100220c7c22891ff0906376a073c06d23e60ffc69880e70801376e86091e91b8b5bc42094dc38e8a104a6d4c46908fa36a26dec50d09c536a61ff95230802159c7738ee100220c7c6af8ee49b23086415b4d8fa8fe03ca4d1c53d1ae21dd44d182909b130e34a414d7182e60e440d24d57819e4f8cb1a81090c4e34f26a9c253217d341668289c1059a2b7a682c2c90596280267bd5a10371328e2b885690bc50ec61d894f0994319bc17a436582e60d921b8c37105e9325604d93e30e4e189c87641c7873e354a07cc0432df103ce07981c701f101e639887e10fc621fc43480790d5531662678c59047e33ea63fc1d5070931ee39781750a6a0d8a63ac461268531be1c6948302e65582627c70b06d11cfe39f83e08d8b1b14a7b48618e5a2182626d13b28121952624c23704723b2a622ceaf223d143e28784dc988748ec8154c2b98563f947d9846d1fa131061f8835c88e711cc2388fb0987f046cb794c3d8b1a07ea615cc2b08de30b623d930298574abc23a929a985330a4237847b25fd30a69558475252d30963929439066d30563508fba9827494c926842b249130462ba856d0bbd2a3e2368a8e9813162cb344bfb88de11ec88445e18aea15b42f04bf78aca10825edc56f0ace177a5d7c41d08424f8c2b7845297230f3439e86210e512e1e173833096ff54240dc4a97a866193a1dec4c129a10d767e28551114108561de821480e335c4267835d16fe31bc11f8b8700e201541488303175d0d765c382111b2235c40388a971aae37cc26783c90e4e1c741e583cd1bda193c31b8b2516320d7418b8dc31b520c0c02a4b7f96fe2ebc1328b90975f37cc682859300e20a445c38055042236446ab85ed1ae22a5c2678da9062e07ec3c483090f421ecc6fb827b001633325c8c07105222e1c02a82111b2235c454b84cf07960f345508317060636a25c3c07128c52dfe6b884cf046a3412038c07119460f341e495fb1bb611a46f940719be60f341e495fb1bb635c426780a70132341402a82350b26011c0fd87910eae119422d8de91bc206d465080b918de0374028803100e12a660ef8107014e059c02a4a97899e0a746ab4a8f87f22294237846b1fb92a1630c93f28e8707bc045874294db039463d4a658b2e32548474a23822a13bc32d84d89437286c81284eb2041286e27b84ed2401284e02480b888831634129836129de1102426cc7f03f920ce39f864e8e273c5c06c84228e1f06042a181bc8a5b14b445147098a5e54c20e7c83d106507262a6854b0a9e073c0e48c0e8ba716cc20d41f18e72155a0e4c1c9039e284a0e4c5430a8207c42a687090392153c38781cf1a62154c54785d30d1a1c4c9ea8bc68ba7159c0e78a232756174a389cc15181219dc29d8393182656fc0a1833f170d174e38985d31be906160c481848f7b0104b84471388ea11b46524679aa721b8a0a1c6e3028658da0e7c1f1039e34c462641cf8aa6073a32cc14307b917c60558362854b569401d82a4839f073c2a68c45039e153425485f11436033c6c793c50b6634f408445f18a9a073c06e884c839f12a42ab81cf0a961534254854126aa309425b8bf6839f2fec0f8854b0a9a12a42f8868d0cce19940e78c292aca2a6432c872927120f1c1e58baf17b62e441c6833f16fd19662a681cf0c3e30420e7c1f117f617c434686650cce153425486792aca073c29b86590c3e2a5c25b8a848cb3559438987090a9a1ca49c483c7079629b453c8a6505c7525c19f82e1912621fca7441cf83e217c434686650cd2199c32c8ce10a9615340e78729099e312461e811b09b620b43de82e105c60c5c1c88b7f987e0c1462041cf8c3e17c429d81f117f61a3433b87130e1e073c0e487090a9a34c4adf8b7f171e30ac1aa93df07161b8c44b877b034a11d42378df4971f0cfcade4b7f96fe12dc5c74c2b977612dc5eb467983e234c40f885f10d1a199433385770cf2187c62787288cf3152c2a68c250c0e37d4237845719764e5c71145f183e2152c2a684a90ace167c2cd93c50be255946148c250c0e288c6fa93970ba517c661584a903e2166c9e28c750a9a30b460881f10b36167c2b3854d1446313c224850d0a2a310c23a860708da2fe465286790be20584b814c4383e2167c627856b1b7a33dc9978cf0985b07c42cd859f0aca152c2a68bf70cf234f42f84c2b8952155a613c18b0d960e125fdc1f10a9a12a46138d3117f630b41fd84b7188630ac30f93c52dbe166c2a0868c97f715345fd4c278a96153461346799b1219e46f74dbd99ee37d405c85d29b1310c421b8c7098eb15b42bf868c989b31d46264c4f988611b46274cf79c8637d4276846f19e6011c65d4c7588d611c46fa4c318b361a322f8c5f1086210ac6ec4a258ad20ffa511c1f10b3e288c71184571be9288e22d846d1bb9) (q (ReplayFast.packedGroup 6 0x518c4a743e787e20fcc99083e72b0a250c4a99505129a181c4a08945128e0fec204928287cf56147b288d12642250c3238739015a252421e853307ce2514205c3f107ea2504b0b94b487cf0fc41f983f507a6155c94592b502024bfc79140ad8a822d2a054c8ab07ce0fc41f983f507ee0f4c2a0894512920fec21e9279251e4a247d3840d0816180430284d109a602b4054940ea93f029c7e252b7804e527a7b2c6471eca02d42a383d29ecb5614a10894912a654144a6932112860fc41f983f50c0e10f47b292b7251e109c4a05505adb2191aa2ec731018612d430782cb0b9a5172965c32b045d191eac28646a58f0fd41fb89310d862572940c3f107e60fdc965928109ca4b1aa67c46125b13f061fa83f72a92147c0eb872126352d2e1fa83f70cbd191e32386211695191e99089430c8e24bc1fb83f50d86252421e83f1128a251c266928907f62502323cb4b299e191c4a98fc111a20eec8764fc1928222e401283f1002e063c05580b925a22512323d4cf11724c844a18025002e0fd435a94fb11a202e40f180ab0a7a0e446b88fc10eea10f43e586472a922522a7dc3f107ea50844a48941087a14c494594f787f62512a67d483169552d61fd8551250d52b645c802507e2005c1fa85470a82234405c8949128a2504055843d07f63e9aa41c73d2db535c60558d70a8db251c2048940a8c71a444a3544587e20fcc9668429254d50e6172830c96974c845a552ff885225025a5c8b91286253425a856b07e215cc1f984c912822d2c4a9860725824a6421385df25fd2d2e45c8025002e0fd4a45849b11a202e44a480ab169550862a1902ea7e721b43b280f2a64318ac1f983f501b2129a962c3f107ee4b1494e84ef20994b161f983f7260a109c96284ed20b14c1698284ed20fd48e630f849ea1db007c4b688d911a6567c39e802507e2005c1f983f50aae130405c88d507f610247d2927f08ce49e24c0c4cd253925b681783bd07e20fcc1fa90c107f643b44b692391302102493c8465250548e61f883f324fe10244c050ed87f60fc41fa83f70a564a7494584cd087a25aa860c3f507ee25544ae852b087a4b8485fc4cd12b540be0c09548a05714dc295898c92530fc41f988f1a54a3c343bfc42f24fd007e46b801f2d850f4e1f883f511410db605a88be803f02d481781ab014e06044bb854b02fe24d435c83c103ae05bc00f801707e60fd445f902b27b625140f3877f09520f4c4ba897d0d2205343998929069e4d2c0368959010e03c43b0875d26420c2c43f87cb102a213c33b82d70d46182c1b685cb094e09cc4bd896928d210f4a7a89108eff40ac1f983f529165344250897f12f625a41c795ac87a705bc0f3817f126a0f040eb902b030225dc2a5877f0ec6074c44287d1014e1ae4a838d9f059a0b1c488897b11e24d4c310873d0432191ca24892907a20f4c2e18e2512f940ae1f983f50182030c81547ed8fda1b0418086fa8e030364380502f828a06f2815c9690e0224426cec6b31b3a1cac33e883b2a093dc60bd814103793b86a6194290375373e7b883128e271c4c98d4d63a9a6557c82a402380462ad442c9546992b0c1414c4211a05e486c27692388047084401148f595a20b045534023ab0a008c55788f50e7a34f42d9865509822ad22c0c0412c7d13162dd8d3c8047008c108c3d5217d008e55a84c3156a033c262821101020f5402f83f3020e10842b785750b6e43b42518023029e1604ae783c719aa4e5a2c0c5750ade033c08384530b020f1c2678dcf154a4304770829d1ac5131664a84c5156932561ea8650975f4a6c83a84ed25ed08461ea821111ea131cb4c42118422130c55a421184220f3cae782c905762d742e883431e2e0f540b595232056486a108c3cf0102017c1f988e9156a033c261963d192a029ca59932f02ce355ca9194ad175e33540c2871d0422155c1cc812ca6c70e3cad350c1a6c62c1a2c0c0810b01388623d84631c410dd62fc8375051542fe78b816b1ecf42fc7b390c0a7c70e7c14c48f58c3e5a22474c8f511c60b0c47440238082008401190eca1ff57bca3642f186660cdc1789554976728b41638bde97330b244fb4a6f876a07024facb9913ea29bc1c98bb293eb0e344fa50dfa1be43a422b90fea1bf11b422d90dea693551cb049348a7ab26941608a56a79f0ed418853498cae0aca876c05f07e600a43de90eca68719a42715243813a027c2fe4e81acae587c874858721cd18e631c863b1d0118e694b8639255548eeb64923b05960b244ff523b94560b1c5ee5201943a2be41638bd0a3ff0b2c1668ad4a3f30f3406880a303c147ce0fa805f07e60104b8351e9853a17b4686800704f53dd623a8f74985330a47f08c2923d23f328f1c46d23c547a6614846d1f5d478e22d928c9e573cac59782bf17a146d68da82bd057627da8dacb2f058e272a447c88f236a0af415d89fca36b27441638b32a26f338418543ad875a4f7a89ac0cf01921142876c0950945430685f908d0482434285fc24d226940ae815846d24660904899502ba486090489b50218c42019280fc9b1067e26b27eec29901320a423a6c7190e99323e2cc8c8e9f6319fc2004f65895a597a772c4bb2aa53b862e595e89d97054c7b24eaf8a1a23026f9c50d26c129b6209934918c916a62298df30b5100b60168a6c8a27) (ReplayFast.packedGroup 6 0x121c429491baa2222c6425852929160d8c1f883f51162246c46684d3121a368c421877d075e02a4a4f8cd09163212c294948b06c60f0446388b111ba251c26988d50c322574a7e48b192e2212c2948363118e0ebc05481e5071a22c426987d312d650f4255895a8fa71ccc0bc86b90a960f0434888a310861f6c3f387d310a60f7414f836a916302a41c6873302f20fcc1fa88b12c6a25bca1e84ab12c122c605488c3116217c24b8c84b0a520d8c35c854b0782231c4bd886509a625a46d187db2a22244430c885312bb1ccc4c2484b8a52522c1b188c707e60fd4398895d10ca212c305860f093e25a2432c971118d212e35c854b078200941f8801707e60fd4429884f29fa1f6c432896929264c84b1a8911117e02e44258ee492bb231c398852929160d8c35c854b078225744a3898b10a61f6c45188d893170fcc1fa860b0c1e127c46a495d92ba26161d780a893033ea485e8fc892bb522c01283f1002e0fd489483f307ea58d4294836312ba029c66887751076368c451896a92bb0fc41fa8fc491e7183ca7e4363918e0fc41fa8977130226244ae948b11b614e44c28fc5075e02a4053838d02e61cc41b182c9058623cc48b8085275d261601283f1002e0fd4894495d930215444c2898912ee231c1f883f51a7225741fd85cb251a11949524985931225dc46383f11a7225741fd85cb255526064c0948b11b605cca88891712ee1ce446383f107ea0ec47e285390152029c399838d06c6194c15d806511e526064bb802507e2005c1fa84c70aa222844bec96d017125d6266937492e31a444ba496387e20fd4ab64929a0ea13ac82448c792fa3e9c46348df89ee3efc0da9062918f24a446384c709a625c41f883f312c6587493d84091309231e49484d312e225f44c08963118e50844c585511ecd231e4be898112c6231c01283f1002e237c05c80ab0aa24b424c0c9811252134c4b888c7095e00941f8801707ea4a1c21e898b2842237c05c898f81563ea24c0cfa712f924a601283f1002e0fd449489811326522c4c7912981723f1285ec4eb1fa1263e4c08993015a262c494898f12fa0fc41f983f52c6a25c4256843d250e3e9e1fd8962930324a44c7897d0afa15ac1f883f307ea0fdc36786070d1a2604b1a8971095a4c0c94c8f8789d64bd24c0c57d0ad61b3c346897d131e181c4a689811252009400b88c7017212ec0da94c4930324a40f8857d0ad61a344c7897d07e20fdc4c985370c0e4c1c95384eb262524a64be857d0ad6258c69c8f870d1a264c4c0898b2842237c29d855107e20fcc1fb9607258a059c9f68929086a10a49404f87815a26044c54f6787e20fd4295843d07f64a2a7b2cf0d1e32109c79e498192c625f41f883f70a560fec2a8898113093ade810864e928b0fcc1fa89449a831a444c34c7f873e0b941854c41810a52924a9c3572ccd253e1d09544929b0fd462049498e7a131c32949478d2223620e1c1e50e6a070a4a2c0cf094d250e11a8eb692831cd41618644925f0514ab449239a825b1a483d3db0151234621e93d2834707940ba81a291731acc39786e29157557c6cc48118b3242f2302c17f070118061d5873e89b715342a584da8a0b0f0c1df8344811b07ac01b808d29c1103601885ad10990cce172833306621c7c63f40578b5a015a205c71f0df106fe7b39128815325042068953015a2524282873907e60fd42058601081a254c28284a9098e130c4a68943037e02a446841bf8c0210344a980ad12920f9c48381bf125e22aca1e46018a0a029c05a840d12a602b44a488d10a6625042068953015a2524282873907e60fd4300840b8aae58d44a1840b128918062068953015a252428283e7120e12a426189431b4a10f440b881129ee11fa282c941128a181428283e70c0222c41f8864787f64692302c40d12a614145a588ab1291141628280a70c8d141645c840d12a6141449185470c09248e1f3860111620fc41fa8874915714ac4a24505881a254c056894907ce180445883f507ee22ac7c185051f0d22ae32383e70c0222c47c44647881a254c05689490a960f9c30088b1129a241c45c80c1078a14a42a388d1128a12ec0f1817501ea541c3ae875f0f5220ec3bb894727b20694451814d04e60e2c49796791245181605588d08c031804206895309a652b44a1460187a6009400b80b9081a254c1dd818f21da10342a3895289a30fcc1fa9238881b10344689421129213444a2860109a6250c205c43d0815180620688d109a22514a10894907e60fd41fb894d0c0e1544ae889432c6a251c45c84cd09764bd2268c40d11a21344302894d0c0e1802302d4fb09a6250a300c3d3014e12a420688d12842252429883e7120e0fd4974843d1286134c261894d117222c44a0872d1dca51149f944d1881a2344a1089490a620fcc1fa855729a21c6c4a6849f0c0e4b344a192fb090a4ba2206c3e7120e0fcc1fa83f7081a0e4449786c30c02250c269894d1b72134445c4601929214f41f38907090610f49e9883f1036585c6d2440d881a253426989430c02585ca3683f107e60fd4958927b08c24b02300c18f004a0fc400b83f5098e02e41ae44d387e60fd430f84c1093d10361f3890707e60fd46dc88b9081a250c268c4c32c6910361f389070c221cb429e83f507ee153c38389490d8624bc430888d2b5e)))) (q (q (ReplayFast.packedGroup 6 0x497c94392d70b2200fc1e8820b24560bec8f8401f8352231c4328935003e25fc171897b0e620e9c9ed80a906c60b3416188bf256e24421b1c36d07ee0fd436189770d820d8c305861129be24421b1d3db01520efc39c86fd0aa20d8a1b6c4b712b10d8e2a583f107ea0fdc8db91bf2342141c23085e685c706a449a801f12fe1b0439b83a70dfa151c0e1c737004a0fc400b83f506ba154405c8027804e194a00fc3f707ea06a449a86c312ee2194463857d0ad61b3c395868d003e070c46b836305c60db4054839d29e10db61fb83f5035224d4361897710ca231c395857d0ad61b3c346801f03860d8c17184d312d210f446b836d117e12bc2a892df25ae19ec1d981b520c243e48db8115058e33021d9c1a9126a070c49788d686db0efc269896907ee0fd436189770d66152cb6c89110c32214c40e8da509562562171c8d70d66152c4a6897b014e0b8c1b683bf0976079c1668dc70bce2444307932112d10b8e46b894d036e241a0e1c1a9126a15f42b586cf0d1a007c1fb83f50d8625dc2988025002e063c2a48855129a02e4acf897b038615ca00fc60712f61b3c1fb83f50d8600941f8801706ba007c0c785492b3e02e200fc3f707ea1b0c4bb860712f6134c4b4843d07e20d7446b83a5016a007c45f8551095e4b7c36c925e8353231c1f883f507820ecc28b872b05c6235c432942112ee14c40d4860712f6134c1ae8969014e02d46d1843d29fa186445f883f122212bc06187631026206c1f3848908fe079c078842912b106a628b82e30766231c39588d703520d8c1da855107e20fd492a835d25320e3c05a80a9117e53c425d897a86c7235c1da801e8353235c1da88d7284225dc29886b50352524c41d888d26c6241a0d4c8d7284225dc298845703520e3c2e3434b9bae4fbc94884691f650b8e46383630766145c1a582e3284215f42b5868d0af214b42e345798d221a4c495452d8a6e19f43959497112621fca74833f125a14b449542e38a6e1cac4a388cf2b0a0b8c054434b8a2e14dc463867d076615f42b583630d1a0fc41a58579205e22c495445798efa0d2c28b8537118e19f439586b5076615f42b583630d1a0f04a1088d90a9a15e4427860b07e20fcc1fa8551093e2354458940a8efb0d2c46383b32842251a1f0c45713e10d2e28b8537118e19f42be856b06c61a341f883f506964bac954846126250d2e1fb8517118e19f42be856b06c61a341f88549129a06dc0da90430aa60e3c054834b07c115e633e872b0d6a21ec446956f292e1b8c19d80a907164f7a296c5370d6a0fc41fa83f7099a14b495192e51076118444686de8a2f0d8c1f989870a9a0ecc4708517118e35044bf83c107ea212c430898d11461f6c3be857913221cc4421885312e6182c2a8849e90c30d8c1d9942111c1212e294902f2055210e1e0873111e5171eaca80a88a2f0fd41fb86af0d72171c4c643b390860e4435a8363031e0ecc2a483d30afa15ac34688c7004a005c4258855129a02e428b959f0ef625ec44b886090ab029c4a6484b8e560fc41fa83f70cfa4bac98492a90dc6118c2769659112d210e1b1818f076615241e9877d92fe26344ae896687670ecc35a857307ea0fdc1d986af0a3e1c0c1b1897f07a60fc42bc894d1322029c9fe855112ce34e43a3c3fb0c7115e64c383f107e6134c4b9896709560fec204855124f50f4e29e853912fd0ece46383f307ea0fdc3a383d30e3e1c94293851f03ae14a442183b3094e15442bc8d8c8e8f0fd41fb87170aa6147a1e9c3f507ee0f4caa485270e42210c294855107662514463894d0af3029c32985790e56145c3bd88970dc6218433e897a8af30d8c1e088c71a8225cc4c8854f0e62183c42a87770a2f33442b943d38a2e15e40128017031e02e41e94579804a005c0c7851701720fc41fa85511f8915ceac280a88a2f07643a385170e520ecc2be856b06c61a342b98579098e549432880850bc515e62948173129a029c2a885792a4a0f9c0b5816719a20c3c3ba82d727451d1e1d985570e8e567c69c83f107e62534080828d1f825614a52900311ca23ba3a3c3f107ea121e674926324aa117c93943b387160e341f180a886c702b41b143b18e8e01da1b1c48706c60ecc29983b10efa2024421c025002e063c05c894c9013231c1f884c31a7225544b789690b960fecafb477d87620d8c1d98533090e120c21e8d3907e20fcc1fa855125164ad49738427218225621d8c3b306c6121c1d88025002e063c26380b909a60fc41fb80a9071a20243be88bd12aa25ac05583fb099a3eaa3bec533087a368c421877d288204bc2a8884a901314cc0bc89692dd622fa1d9c363076614a4295801f0776235a1d9c48709520d8c35c854b0782231c48488bb07ce02a41d98947119a50f446a84c309a622b446e88d30e620b142e586111011242646b85470772007a45dc48706c6246c45d854706c6210c451895d12b522ee2a3876709520fc41fa83f712ba43044ad93210986133448488bb25c24a742318d9e92bb231c1f883f707f63d9c94e84cd12d6134cb488d390b964a9248dc48706c60fc41fb88d9099a154494e88b187f6234a425c3f107ea0fdc94592e109da4192243c7390aae212c29483630d72152c1e088c707e60fd41fb88b126420f9c399891b12de10f46d189832d221f6c34892b325ae) (q (ReplayFast.packedGroup 6 0x2414397808b03d2232c0f283bf003a15b42bd81f30aea58549aa8653014e242c392860b19a2153c3ba87770f96213c3ef8d9907b60cec18c82f111f9171e0f482da87e307a404585292b3e0b6eb27961483d30ed49e4408b83ee171c04581e911960eec30241e9811615e448085c72b0a241448c873503ee07940b9838d076e0c44186812f06760f6c3f2877b03d10b6635f86fa8117247cac289050dc2232c1c981e50b8e07dc37490070fca1dec0458311025e0b6448083f1122a14d40d142d9ab0a24141c981e502e607a60cf80a71661022e48f9585120a1b8446581e50dd2401c3f188690fba1f2c3f2877b0fc221fc1c985c712321cd445481e903e60e7c48081731b32534c3be8357069e238c2f088fd123a58942e682d905b61a4c352867d0cf617bc045860d04123524ad7408b8f061e143b887a704f6000c0458137033d17be2f785ff0c7d1df6ac2890503ca401c3f2877b03ee0c3c097853d28811ba619d9585120a07dc0f9943111fa0cfc48e46e18b8e07dc1da8605828a0c422e3d585120a179c48f85c707260e3c46586051201171e48c85e7123e19dcac289050e6a07d42e388cb0c0a0ed448086070d6a1b8444c87e70dd2222c0f388af016a0a3a374c1f70676051418545c79232179c48f86772b0a241439a81e50dd224540ba85350d66171a374d585120a079448c85e7123e19dc39a83f1120205cc35a853d0b8f171c33c46e78a6a22e2302c1f703ea0e9430245e7876e4f222e3c0a72c2915f6627832287e3062c1f8457983ee07d41d194368ae7005c2b9807d2b1e52cca904573802e042c08480cb296515ae1dd942e8a5b1ba438186e68a2f005c042939a8a0f033caef44fd836a134e04d94a689a321642629386890b188461244598b32162c85a43f7a37e471c8098889215d0fd6022808687e70fcc22c91b908ae46921f9d1b72382117c8d043f183ee07d4365838887cf223c55743e19f06467c23d91ba87a748048ff8b99136d0ece1d98eff085e494a1d9c429084e3c0a1d4c59507f90e76217921086db3bbc2138ef886c710a421a922483871a544ba40258c2200920d4d0af198a4682063cc49188902b621a916881530b04063402584060aaa00fc691099a13f40e5943a802f06a41fa83f70152005c25484d1003e140c361893309564b1a00fc01f0152005c2be856b07521a3405684a909a2231c1fa83f70a92070c1b1846f06da4b940128fc686db0fd41fb84eb11bd0d8e1f883f5252219f44b984ab12cd070e1d4801f0152005c2be856b0d1a12a426888c707e2115c22d83e70cfa4aba056c4a929a1009627681b520d5005e00b80a907ea0db401280ad2916070c96c40ad86da0fc41fa8363015a1544945436387ea0fdc2a892e0815b007c1fd81a9217e4b1a012c36d002e02a400f81a9118e15f42b583f107ea0fdc34680250cfa24f4361898d015a4a1c27592d6815b134c4b9855106c500961fa92df0aa24baa00bc0a9003e06a4463857d0ad600941f8801707ea0fdc1b683b30a061b0c05694210d1a24f433e839d0172131c1f0929a87670db405484d3003e231c2be856b07521a341f3867d073a009400b83b32b3e25f21d9c3f107ee15242a881b5175d0e761f883d30aa20ecc1ce43e7931a10f44b943a98752151c0e180a887530db401280170152567c00f896d0172258a1b6c0a9003e06a4294852b0a720db48768b4b12720ea446d43e187f64b1a1e9d2a908c63f7a1e0c6c1074e451a054c3c107ee0fd40d480a912761b0c00f88c70afa15ac1f8969107a6522c34689910cfa4c3497b846d25450f4e1fb83f5035202a449d86c3003e262429589610aa225721e0c0a907ee0fd40d4893b0d8626241f983c112de10f4b488983256610244b043c181520fdc1fa81a912761b0c00f83c10906007c05483f707ea06a449d86c3131214ac1f988092c690f0646e802507e2005c1fa83f70172230c05583c12d223eac7df84570aa23f221e0c3f125a225821d9c46325350e761f883f713010db61e9853710962382105d3251f3502a600f81a901520ecc105839d169624e4295836c84170ecc054801f0352231c2be856b0d1a082c49e439d81520e721d9c0a9073a0fdc1fa86c3003e15f42b583c10d1a40ac1d943c1803e0db41d183f707ea1b0c295853911b61ce40bf87ed03790ece1f883f723aa472427591a4873b0fc41fa839d233e46ec236855127510e761f8839d2352115c2a891c4873b0fc41fa945b08c215448d0436d87e20fd48e98c752371082e33e860723b502a600f81a9118e15f42b583f107ea0fdc0548691126e1b0c105902b0d1a0e746a042e1816a58fa054c01f0352231c2be856b07e60fd41fb820b0d1a253417080a9059a0b0c1b686c3127a240c33e85370c0e4c8496a92f113e21214499436d8afa15ac346801f118e0fc41fa902b06da0e7633e860725e20f84957436d924223244c69321016a25cc2a483639ece259a170c01f0352231c9ed83e507160cec170839b12790b8630382e121ed082e0d480ad041624e44c2801f0352231c1f883f50586240c9908d39126259d4499420b8e721b041d3820b0a8e1bf2105c3a727b6082a171d2a51f5e119c946420b8d820e9c05482c3015a1ce40d4802507e2005c1fa83f70dfa1be41ae85510172355c95b8917121a10f425695d121f2) (ReplayFast.packedGroup 6 0x2abc27b926e891714cc2454ec986ae36ca68ac00f1a293b160b5826893bf27dc50f833f13bd3b0e2b78dd69c7313b427b8fd89c6f19b43da4e359ea23d842758f589c6338c427984f5243d38c690c84f7248138b6278902c9c57070c20f4e159c2a413c748842920b5385670a8435084e3a1a70ace85085e41126ffd059209a10a474746978d321a5c2c14de38bee1ca26ebc5770d35372e27b84f5254d372686490d1084e432a6e3c85d0df936ce0ed8bf502d9366e2558b2c9b2b077c0844d91813a036a6bdc71d0e4e193a609cc132d0a4994213925899eb42ec71c8f11084e3c72056cec319ea02b47624cf5884e10a476443b3876633d49244d71a6ae3e626abd66f1f39350632b8fc49a7f0c546e64d398b7a4b2a68cd3c90e6e0b543274d158036247a689c1d70379340e87e8d031d3e10dc8734d03886210cc754485b885e216a67ad25d086a3c02672c24d04963c0a671d0db086a3a7266ac15f2bdd33061a68d4a995b24740f04c7d823e00a263dc6d70dba466a639cc731ede161c7b64c738b1a164c7f04c5987920bacaf7802893b7276c506833f13e5313e0c285229897101428f4c498e321c94329437385260dcc14c4c458b2e36d261dca0705822eea5d7cbb7096a2efa43dd0cd230608d48994831847a092484947c5939227cc15d89b28eb74e1c2d885e286ff0dfc14546158d7e0632309c187030600a20acc04702b257bc5d780b90356507222ecf7f234211748cf45c98ca2515cada810a86bf54741a4d45b2376115c8d44323840a0d0483341198d221ccc999875b29620cfc0a686150c2620e441887c50fce21ec19196372ade1aac32e811906be17241a44c258796054c0f04c098b663a225fac13f028e1bea3b9c0cd03c11b1e22386c70ee6129a5dac34f0ff92a3e547824b049a3d125d7c5c72bde011c09e80b88eb7153c1e1875a973314ec4c84b8b83ae4ecc991862309492e1e21a8253191d2dfe029825b085e00bc03b4b4b89ee323a598c4e128611c4e2ca944c8b7316e43898f16955f2abc598907d09e2412a598c4e509ce414a557d07721052a5e05081e0951f42e48ec82531db924361a6890c94d3114422785f70a45199e157962c8ccb1a344f886650cce1924325872893e35acc34649938676340c6b3960c93231caca3c498d82e61ad433c498b85760af44fc498980ce107a4c3c05d04c652324c2c78b0e921f624c1c031047231ca4bfc5951b2925f60188051047201da3b6c2610ed925ee018824f14c925de18b8c3e88ab30ec22a49758b2e312a4b9c03114c925c62e585cf1489258e4b18a8c92df0d0c5c5496d8032021a41dc3c90e721b040e1450b88020ffc007936a891705d421e847f101e205441d848b0e1a142a4b5c0c30c320b04154496984a2093c7924967ac922394329496394d229ca4b0c625002d25760b5969a92b71cdc489865292b31cbc6db49558ef6251a4a6c47d2351252e0fb81f306a250c216dc1f703e60b6a4a3c1e30a7a35c2468d40111a1019e0338d18928b02ac9ce494183161b2c1cf951a927b062c365959309c20e1249dc4530bee1bf249cd427037124de06b8028926b0e8c14382df0b0524ce1c481e1055a513a498c05f07e9136608a84d88bff293452f8a75150a29e20e2c7330bfe0cfc34981c4925f49fca618fb68b6f51ac9ac41c1877607020e1c5b72da1022e04581c2802f005caa5492d802e2ed207cc01701f11ef600b87bc880b005c202492b802e2a5a0c2c0170309248600b8b7e923f005cb65491d802e542242ec01710b9052600b81489237005ca5c4919802e4e6a48bc0172a150b5600b82d4922b005c5fa4913802e244a488c0172661243600b962e9217005cae64909802e5782483c01719c9241600b8cd49207005c6e54901802e564247ec0171b9123ce00b9574827b005c09e4625802e1892477c0172a4d23a600b94b291cf005c9b648e5802e50ca314c0170c51047600b811c91c7005c9d848e1802e4cba014c0170051160e00b858291bf172cacd463d8c7a1c44351457d8fc21f743e087cb0af9237615782928427044c32e821291b707dc0f9834f28612366390865491af0764394456d8ada15d42f143df83ce0f7a0e7c72f039d1b9e1c986e691a314c446848d58c2225022bdc57b11d1234e1d394de919f0e4c63d48cd89522a3a465c2351891064601f819091930354a6c467181324e0a287c6710a1d231e67a8c58918718846c84371824e0dc245fc599181122f62c696fe9177079c961415582aa2e1a458c3a32cf122be0e48ce2915b07246bd48a98392378a451c1c918f922660e48e3090cb07247164861839234fa42ac1c91b35212e0e48db290870724689483f839232b2404c1c91c691fb60e48e148f4f07247154785839238da3bec1c91bfd1bee00b829b003a44fa374c3911a291b861fc96608d4b1ccca6a467b8a9a4cfa31fc72f292d181633487b48bff1ccc98045ef818e422c85282431d310f7e16083de8bc305a4188457f837e05ac78a457b803a0aec15f894a87e314cca1e43198e72538a178c4651e190b6ea1888e683d314bc45141cf871e5b1a045c1cf114500760fa81f3003a56ac9db95470d5a15fc2b6913905b61c6c264856d03ea00542ab93352c1e3f1200ed3c90716022c1f885c70e7a131c1db891f073e240400b86b52b0a))) (q (ReplayFast.packedGroup 6 0x12c4b5e48fd8a7a25ba363c6ad11f918a635686288c47188c3634773879a1dca5dac1531769232601f957a896b12d4a3e467382a223220c4c67303111ab635685c699a714342b38453004215a427146cd84061b32491c5bd0e5108560f1892283db07b410a408d87da02325a4c52f1b3925be1c895368f2b091c3ca48f3aa2e23ca16ad3c905a925b69a68f1688bb43e422e91b708c63e124a4c65d27211f16afa95ef0e3a194a2e4c96f16e20d045e9456da36a2b544db82c11555149e90a902909ee48da263c7c5057a0b1c59543718082071405c4339861e0dc418941c5802225b205acad9154a2b145a48ad2804f131c01384c70ca25b6426389490c36334c08485c9226a02d4032835e816b131c66980b512925a04b6c8109019602bc059957d0b5e31249dd856d0672071448540b5ab3e25246699681016a131c084861b226a5a54a9280cb03ee23a409585270a91334e042894919a603ec05a87272b3e15b40b089050a91334e4a48cd301925b649624ce599ca3a7412c90da9b3711dc8e04bcda3823cb41259104978f0a4c1b9926e96df0a4c1b7828a96af13a477792a2969312aca1e4b1b96363e34a3b8f8496372c6c8d0847b23892c6e23a846f23512b3e779824b21992aee226844f0ade2a7600c822c86df0a4c1b7829894ab195c1494a51849a48ca0a1c72b0285246ea8b891a947f486491184291ded28d695492cf08523d024abcafb15762b52480c3b70529232e230922c8ce328e4576839315a117fe53e834114bd141e7ae9676864745f42378f7c85e72a7451a41c5838a131c01341c5a5d202cc26396d90e7a071419196492ae605ac2ed952502122524b4a861b119607d4338896705e62402191c1c50e7a5b64acf84c725d202cc05a957302d65494abe8109073e1b14065856d0a9244fc62c93890ce2255a0e2c4c725d202bc0e285c902d6141c4a4960920420d7a0e2d5772db24ba405795732dd20a2c14892e92ae605ac28396e927565b642639249021202eca2b85c30e7a313405a833b0716252430581c50bfe3b441918a3b147e2adcb418ad2947f0794b2e8e490d222af251dcac116024fa45784323947628fc52884ab06462dba528d3a11cb23c8411c914a86471a4c2558d9b178e0c8c5e64a3f97962f649f48b769477079415d8a3b2cba58cc7244a3b96ae2c6c9e58b488bff17fc5718ad115da2ae4aa78aea8bff28ec2ff835e94772f0c5b68b2b17762f0434983238e560c8a2ffc2bb03ca2d0cb2e8b10838b071476885ff147628cc9f48a3e8bff294415d8a75095617fa528ca5114924fa452a41c594722a2c5278a61038a29ca54eca9d07260e345675149884a452251aca47146a28da97cc2eb07014ba6263816b021521c63978870a5cb58b400c960aa5c315dc2fc913f0e514b2e1c68ba49cdb4b2c73684611ced4b2e23d84631e4d49be050828aa24f3aec76b9127047242ca772d26f1dca50fc55752c78496444a962c61b0cc14b0e7969295086a4be2960c85d0e514ade16b8d98a493503470b94a2a17b0d3c114508d8bae53bc4084e9b818e429474d823f21193ac639b86fc919742f40fb8388818f031c465824b04923ac243dc0a3089d20c643d883124914ace98e822ca177116c7834ebba1763aec11a8ea6a51f051c09f8028a1bb10b486e5281a1324d9278dd59309c23c6a0e2c20503892b96101822b0d9b133ca0f437d8ade15dc34d938a81172b1c55c8ae715ca022c571418780ba523cad88571283e30940c381850052060c366418986fa049c17a41878312061c3664823830a208a93ec2f50615433e77b923d04a6433a93ccc7703fd49ce17294c0a4c71ccc9fe4993932655e292fd6df0d1944c689890c90476486a848c24504a2424292ed4110a4d455611b9154a4b33df48c1846f22f949268579125046e460a920d3691d9d48ae01895f29dff13cc77f5227948a28cc19f8a369df3540c77c84370866486a77cceed08623be2912c45b1f8548462b285710d19452e89e846122954806570834317d147fe3929386a3e311447e251ed9e62093c88451e5a74e4f02561cac315be0cfc5855169886a3b6a766d0a7232e094c766513f8b621a6a831d06302d944e621a8d82a2673e2c7bf84271f0144a674c8433215142ae74c90ab085242a287ed0b52156109c85440278e6e009a87cc45d08de115c7c150f78b16161c8d450ed807a3fa275ec5931d79285e50b94872091411674684331d1a10b4942904509de49f2860c1672181432eaab9352a0cf509cb609066a18305a413350bfa0ce099a85ec5832942240285dc24b047e4252849c7310d5541f677491ed08524792619c5950b3230cc88e50778136129a833c5b52201418e0a3890aa0bb0cfc588505b855e099a82cd05d08523a4a825d34526b9410e90e8efb0852489a78dc6cb1e3540be39b864ea0573d6c9df8faca00f19b4a08500383be040a46cc71711b13f7e03384209fb34c741144fc79f5657bc0c646ef8dde3f0635f96a111413efea0f9100971f1a4c5c74fab81fa078278ec58d194d39ae5fa934a92670b944994d1580323452722cf1d1cd610d47224fa780ce10727b6c65706b93d9e56c843d15a53d66a0f822e9e3b3e947d7842f1cd13c0e4e0867d137d3c0678090e509ea43aa780c4f309ee445a77fcdcb26253bbe2798aae9dcb) (q (ReplayFast.packedGroup 6 0x3fbc2834795ab324e1a283c0c704de18041b680270c5e141c5758aed14722b4433889b30e5602ac9fc8f9d1f2a399c7b98db70f2917fe2ff8343067a299a2feca61067e2a2a1b6c0c71af60db439b80c7004e171c489864e86db2e74a5e94270c02031c13790dd014e009c74b836d0ca24d4cb4f959909524e1c561901f12b21cf42608fa70c9e255cac08dd50a6e0fec2fe938b251614947b348f187f623c21b6c0c7173a52f4300826f004e0db432893532d3e131c1b1873d09825b4a1b6c0c71d2e18bc1b6495995a219c457689b312b22a9a6bdc027294e025404b8d7b28e1437606385510ca1232e0f09007013e29a23e2d4f326c64372323d13528f517f62fe89be818f009c2e380c704874efc9d340c78f8a099c3008243027e051c0ae933326ae232c1db80c71572191c2d993d28c8f009c26085510c8e15b41fd8f7f00e257bca534647a912489c56189570a7a191a465c243004e0a64460cfdd294d090eb6087c5297a2e741338ca30c02192432588c111960edc9b685510f6a2abc1218956a11b469476b8429235d232e5ce87c50c96099c9ec8d5b297a4d4cb7486490616232c65080212c45232e1bd829091831f145ce86490c9623041db839f26da0c3c5ce94bd02463282460c7c5297a2e74133864b27b216c46ad830b0c92192c46084c10aa2048c650908d1195230634f86cb11814f66a3d8312a7a7130420d498980ce07844c480d30051263e25c83fb131d0b5639b82d50ca54f2e39b8dc6a78336cc9a953a7876a4e9a9dfc14524654ec634b93868f8b4ec409f814726664ecc01393b1028a529c0ae87c4a76352f49a993b127670a4c14c839f2bf63f129d8c0270b8e48cca12895b04ce31249c38ca3179e4ea6908947a95af52bc56b4ab995a22bac55c8aed14722e3c57153a7828a24e2919c0b70162246254bc09d152d4376a7992329d433a8486e8e9e9d4310942198ea08487090c2e453a388423f7c00c818ca73733d4722847d08f623c2846c3c92b26113213ec41b083a15bc13e439d925e3c3421792a486db39d48464363873a0d8c1b6537381564ff26e3c0270b8e371a42ec85d26e54e462a8894c9d0f1094743424398863a341219000a337124c0f05195a336466436b9194a547378c9cb522f873e28a278fc4251e3d484e23d8f0ca0ef025483b511f9daa42bc8e18b87234142368be911f2312429422c85a7211940ce05292a29f3f06d4a534e31936226541c989c09c5b38c48138e2d20650e7690d839d1dd93e6e04f84528f2b162c3ca48f591ea3e6c23c847b247d3e6e7cf84771f35232e917921308ee232a917d21d247e117c917538b85820cfc5505213a43211949095383abde02e247ad21d243211f47ca44c7898e23d29acd35907f617229bac66d09b94db6b6f8c30a29718848a5536b850e0e1a144c28901714d5eb74943105fa0a449ab8298a6c70a1c2c14e55861a39541895359a6b208f412a8eb4a6b33b3c121912091eb23d44d95357851a0cccb0d53458282047299fc3b5052117f656e82c115610a2604d82890bf94ce612482551d494cce3108016a377003c2105099ad56174a53ed09903f929c65388a7c95cf117c8dd470795da1c1c57352b38d9a4aca19bc423066d407e80f89bea66316cc7ef4f559d3252fc7674e9b894a035ca4645efa15e3b541279182818f17bc74d80c71ea94cbe6ad8582866f106c69385bb066d4c4631580d9057148cea7285829b5316d46d441c38e52070c34d50cdab165022343c12305e91a06343855b0d0125b64b6842297c348cc779825321992e6e483849e94fb29f45cd839117c12eb65e085cd177d29ae5d68a6b17aa0e445cb524fa6221082466c4e9249d22964528473919a11ca5d6ca6b07260e345d65321873e4ce2239c473254e11d47d6519d8c9a4f14b044ff59fea4672508c4ad097628428b1d16321cd37ee0c2887a97f737ec5fd5163a55a4a348b18cbd209d29f65388a7ca6234f9c0e152ff887e4d32974c1b103c144d63768d5a9f2f06b40f04ee5824600a25abc6dd222d2abe7728aaf09ea2d5a105d32504164bfc22f8f96a01744d49744f7f9eda0a4a7aec24d191d11366f1844c9ddf357c2bb8dbc9c0b3bbc702467b8e5a183c33d4e7f9bc6114a4a6ce7f1efe25348d24e7f9cfe11dc23c8f8c9cff474c23d8f8887c3402c1f04bfba1c22fec7b44cff9cfe33fc7ae439b873657ea6f1c5f31bc54c2612b8249220d4c1e55a8d3d0c4e4f82528ca5121994c06250849f2ac6076c5ac52ffa64a3e5289ac5d1226a2f72974d13515b54b162e58acc99ff39fc67f84f326213d261618f489ba3123cae98dd0a5474d2487c500ba01653e47c6500b88c24a8a15fd00b057e0b24b2d4a17942e4a4c273929a8a27144c39452a388d23dfa924c3792c020bd274ec2831d3948de34c948ea45b0eac14c4f2b9e5659aa911cbf115c60b245dc518582fe49ba87cc43f184e57ea805d0f914f52b5656a8afd072628f254dc39317292a568be900b09da46122bdc6ad0af529ae5358a95071e29da4b8c9711536174452151b78c4a0ada8a5d559120544d62e785cb15b943e6b2d82bb14ad0afeb2d82bf14993d7695684f525493bbead9805d2b62033415a4e9d844a160a6d8d599123536760188db092434f2449048df8e62237a00bd5ab002d24b6356892c92df) (ReplayFast.packedGroup 6 0x2f545c6833f184529d671c8a7495072ee45be8a8327e22fca71cd22b1c714f0e5dc8b7d067e2fca9b5cc0717860cfc5c2535b95ea2bec57c896f15dd30ce61993c28f4b1e949ad529f824a4a7a466c4f311994c1e0f980690051433e10184cf2d82509c8804a6794ce433a28ec51d08a54a7e3da959d200d485ea0182f4a0af048c1bc8ca0a0874d8c94f4e7d866a4dac9884e51851a0c2a51fc42920ad25ce80c84351cf922d67289043116a28fc98384771dda25cc90b5307a08622d436b8a3e904734f4983856f0aea208a9ddc41d2da6006c35f8fc6a68b0b9c988c331066a16f49dd4fe1846e450a7d7c43f1141379628a887a9aaf355c234928c8573216415c93112c512f668018de5274d2f2e5e58faf1fc211dc7ed4bcb97964aac23c930e979711f423d92a496ef1b6467a44558252028c28d845496eb559c17b81bd02f60d3c17a4a8596ea172c5e58b7717b22a1459a52c7a68a4b1aa00c58d0b12161c88e4bc99fb64c3c23492e680f3172c03c4b7597922ccc5ba8a8517ad2eb68058baca4ef05ac08150dba1b649da9fccae90c0e2bb2383cae115d21c1c51c52c5a01625c47d981e511161f743e5956b29a64b12956c9bd0c0e2702096c1db025a24da143c2870521499e23591a8a4833c4412590e886fb0df42c14e7788da39da85dd0bb1e213ad692093691d3e08d475a4f07a55a499a774cf4708ee3d02773cee908ee3b9a178cf1105e23c1a832c47708c241929f6cf111e0e11a4734445988b242a42c691a6a7d746ac64790b88353470c0d491aca6730864aa35309a34a323c8594a6994d214828e7c4f109ca473a877d1ab201e45c487790a8959f2774246867d263117be2f79339159d29469f5930914a14fae8e190af04a2460a9b5c72526354b1e9638f3ca2771b3411846df8e561b7a113c22711e50a3e9d5828e82b7011c0ad81452705248e115913b27ce248a8f4d1c909d6475289bc2ad1b21436e81f90db111249aa750d13706252f865f08ea11e5e09447524ea184b6093c8834a6794ce3cf41288ea6841f1d5c1074b9d930e2e72120c24123d139667508e588f7b350c3de5249814249228dbc6ad236d4b8603093ea8d931b249b54c7d83ee31f24afc5c7004e257a4bcc5c7004e25e20c3c1f3030d419e395966492670f2c4994c5983c652522dbc4bd0b6d17d62fa92e0973b2e74833495d83ee3162332c59b0cc924ee4ae9580926b026c49d45798af224d297fc19d23213c2e97f93109ce325647fa82531d190b6639c854105b12a4e1a896c08c4b189498d4a7f89d6423a08ec203099e047253cc67d2475298e5318a93067e29da53acf0b27d9297e7348e7109d639e248ac1530d2e24524ecc34306822762369c1df0e4e128a33dca7f0da619ea250c4a30942189c210467b94f629d453c867b14bd4fce1669662a7df01741fa40d7a69a3c5c06b4035806a00ec7b44bb39a0a2ecc5844441888247429f5c2ad04514d5e10d93569207086c48144419dae42cc22091ae96b32d642534f95a4b649c42139250917f3e5445f90eb0b12439a50ac4b7095612e450a53e9926e12929ecc28126b14efe5f885cd17e51ef62e394250f794e9e6788fa6a56b18a46a549a7a5164b9c21392b4891b12344d34629a8ce18a29b1d6cd01aa036420e4ff1ad4e4742314c629084615947f8512da17244b411c8edca6030e345d44ead847e08d47524a8fabf64c022ecca8f2236176475653598df60ac29abc2af12054d1612c824d1d4d0a3e32b828ea64b02ac51852f3a11652fc8904befa5e62fbc2998a82a5e714ac29c8a86a5a7291405589bea5a3154455752cb8aa221d2956c259049a3a7a89ad1a32356139c8d245138aa6144a888d1352222282c16489f2a53f519c21f8700a4d32ee45f882cd140948ce50184ad141539ee019803d1cf5444e88992a4a44f42a48d382531d9d3b9610184cf03ea0ab410d82811dc9466e10184cf268942f6a5290bc9983330478b513593662b441668ae8a22f49a49285113a4fe354c78640d78942127c06b9652a2230b2c1638bbe8c53519c21186292d620ac27b9d24b215e470c1298ed4953742cc8e882531dad258e4b18f7315360d6c1c88962a1c72efc6028393151118b63168728926f034c49b50dd99ba466a316c6cd0c5941e625b84b9137927b64fb89a1071a27b27e0c9f714420e4c4d04f95917e165c2c692ac9e77283c25d8c049c733cec71c8f949f6755c45844f9d8a7214dc5234f95a1c643aa7b9d2cb17853d9e29b853915193cee88b96e521c93c2e79d8f0b09ce3c4a77cc5cd0c813b069528fdb08c64b9a71cc4f109ca444271ac0ab01e500e601c8f689af7558c99593109aaf118c23d92ec87070b94939871f07052dee0d790fe8c2b08ac36686c10406133c11582291fb21b3400c801b0c292a9e9f58f1108fa39a2533c24f04b6444a4c7d23312712566979929f20f213ac82749579d824b4c942842f255918066a0829286db0fec2b640c7804e171c12180c684df38d471c942d1f65031e063836d04de1cdc32890dd09820edc30045ff8bfe489a2e4c5c912ad1e565f4833f16f518067e086fc8a0f28dc05589b084df0db406380270c0209bc3ca850712b24d6480f922712ae02ac9688551131d256628380c706da3be46ab83630982154413e93248a0f031c3ca826f0c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39b49f640819e0e489a03ed1a5254a18dc953407380e6020403e81dd056a2a646ca407d810201cc042807d019a1ab49eb81090ae605840b381231ca203340848e7d1c0901f60138085010201cc064807d015e058407d80b3262207dc07e40b38bca56c40df40af80fa009c04285e501fd01f606494c30166009c04285e5010201cc057807d02c2059c07d81e107ca208c08181db019e032c9cf95cf11da2a54482936082070c5498882db01fb048c2b940cf815e01f406480b301f605840f08081104601cc1f281672986009c04285e503b60b8c19140af8192530c01380850bca020405781092a4a55f406793a719fa5532065cfef096e2afa057c07307ca0324a6180b3015e009c04285e501020424a92957d019652f49d38c7d19fa4c44ae78fef23050326042808100e6032415f81612a460f946c69615274e15cc07e9345041503f6013934501f903260138085010201cc1f2810b02c2548c6c681072c7a58549d380bb0ae603241b19345020617940ed8ab9157e0fec77e92970c66172c51d4363aa465a32064c1070192042cb1e95230936113c7e243239846181429342e39fde2afc3a38efc857f020408542b5a852548c0b6420b804e179408595b10416573c5c1832284173bf49cf8257047a45248a140fd8bca56c4b4b914f01fa470a081c5e515723bf49cf8abf09622aa41618ad281ff01cc4c9408180e60214013810307960ad403e8081020203fca91947309861544b0a8dfb04160afc2f2887504ae3b04b2182e2857f0f2ca39808100fa0c5416d8dfb06b90ad60818027010a179403996c128520f942618551066e264c18a80270bca037416d82bf056a28e457195cf0a723b5c8e891af1aa642ca15ac2b52b010afe0a9967d015e418c1119626856b3cac15f853911e1040e039808502060404a9182b507ca15447f788f4856b040ca918101004e02142f2807307ca130c2a882b506c6381432b820b0b9203f41fd82e286c70ad4081807300fa009c04285e5045206fa15ac551098601cc1f281032a4603fc080808100fa12a40428027056a3db470242b58bca076cb0a83fb00e251cc6fd887504160dfc1714103804e02142f280731326009c04285e500e60f942a8810314722ba45718fef0a7248f48c38637247d040e2a8807307ca009c04285e50206029ca6182b526c60d8c2e485ff07f614e41ce42b5810a01cc01385e50206530c1f284c3015e02cc1ba815d0aa2155425481db07f60ad422c8f9d06ee179c83144599fe24864952837f957e3d24542437789861854b18841b10764eea1bac02702da2464693857b2b01040e03983e5004e02142f28e4102062f640b680c9019650a4ac0857b20c50ad61fd807083b7179443785c91e564622082c0a30a3a235a07ecfef175a17442e7833d172502b605088d70bf20dfa039c16302d6021401385e5015a34c41aa8073021236549d79525019e0ad41488657274e33f4ae7835e80e7009c0568d31010a17940b1816902d60cec0ed80a701fa01547d582b50522130c2aa85510c0a195c1a7810500e60dd4ae79223183a121c70e8963153e0c64783824d17de4c121bac2910986195c05380551d02009c1d990f31c2a00ec9b287910ee20dd460e837713ea29c417982c92c0608d40ce867a86ef00ec67a83b301ba0c647e3810d026606744d3846122250dd601380dd1e560afc29c83fb222501ce0568d31004e02142f2816902d60cec06e958100e6116443781890a722a6a082d3630836041490842b5860a02b20edcc950159041637e85f90d8249ba056c1052986029c0b180ad0ee6009c04285e502d205ac02a8cf11f56076c1488657274e33f41af93db2b9d076e1aa810502c602b40b480a7298601540f080cb1f561dcc01380850bca05ac9d38cfd076e0d3c85e8f15157104160b581050206042c2aa80270aa203248018163015a1dcc04285e506760a64149838b06ea195c95986f70a4a3c5438383550cae09cc01385e503b62f247ce8f2b26b5076e1c5839f258906264b88a391516173454440ad83ae0764056812303ee009c04285e502c605a40b580dd03b659f49d794c311d2013c1a7835505ee30747e3869f031221bc86d831914d5076e0eb81d9015a048c1a782f724920a42056c16b015a130ca9240ad86aa009c04285e503ae076c0b58377275e15449b1829b298622fc0ec816901ba0d3c188838b076e0a34158931b056a375402780ad257633fc70e824d24562ae41fd82f0815b17944378a8322c63854879895719ea02b465e8477134d0dde01380850bca076ca61816902d654942aa855106ee2abc43795851e56469c8eb847723a10dde0ec81d7253d076e0eb9276831322fc7388b8d1fe9024e9578f4708524b52042c093019603240ed808506ae57248314093810a040c05980271882304405783570a2e170c08494c3046603746f08bdb07ca099c09f890b040616d4983804f0436087c26791010bbe16142cd84c30aaa154489f87b5275618b453a8189061a0e2c1db837715064f9445a850314c638740fd922b0f121e3c1788ee7104a218c774809312ea14f479a50bf8b961aa271cc4e1061d310e6219001046e3fd2437d6a510de4efa611d029242a13b4918493ba17e09c222ccae3147214e495d86052d4501ce22c8ed9236242d449d805300e52e369158e8c96fb) (ReplayFast.packedGroup 6 0x24c40ac493594f64fcc4cd4931a85201c449884cf04060f2c1e683c702d2059c49a90c118c635ac2f291391fdd24d603990c107cd24c6393871d0c9e133c1018167267605a406346b78366134a16ed605051505de35b82dd02ed088611093b091cb58ac2cd866911c9246e39e9452874b01cc2e383a52ad2454c05b88e092174d8cab14905a12244c237dc1230d0e1bec19695ee8d2f08bc2b8868685bf0b7c34b4891aa1e2242341c65b0d0523c63998343058e30da476c0a704e60a5a45fc07302ba4e0a389c4f70e2520ee127813a8f5f519ca46400184a6000445e44318b36177a215c0490c2d03a62cb8031049e07f2000d37f0001003686380e9225e00348fe8217241208ec2d3842b1dd600c421b87ae885701cc0748217241200348fe883b086210ac8f391ef1d8a24c241dc83b218e00dc7c9803b204a01cc6d38158907703a489782172412169c863823b001a47f43d7d1790f5e31b210bc21728be479a10bc00d23fa11b4905419181da20ea0b2c2371b6900368bc80e9225e431c11a920b0b2600343c481911b6a05948f3400d842e47dc00690c701d244bc11a93370f3247bc13ec48f04f9085e00690c7241603a4897823511da3e4c23091e728ae012490488bf0f124cdc3cc8d0d23de013c10b48bfa41611848f390c70b2603a489782351b6a0596a149024801b482c0b2800d1f250596074912f053a456c0b291f7051a40ca0b2d20b08c2530c8f340e982ca48248bc80e90c6e482a074d20b11e2431c0b2920901d247bc45a95231dd503a647880e9121647da074c069117e45e451291fd01d23e4c024821691e3431c8bc8165241209342c691e710221e2c3a484612c9647dc8f7846d1bee47f245fd0c722f20594904824d0b1a482c31b88f123ce20443c587492c9622fc8f748f1a416003448248bf917e3bac02e9484917f059490488f1086a22fc8f391f72416242e2348905a9863e4a478c165218e48248bc83610f221d5c126800082cb05947c9800d241523b6234920a903301a4073416591da05948bc881911e247bc029920b218e092c2c9938101ba515c8f38c8f08c211dc8fb9205036e13f4a128a1b1b7a15dc64c4819903247bc478c0690b6a108240cc429103105960b2831091db3bac474c26311af0174460c041010d059690581651033515c8f3416582ca0c341309693291a009c00d8461023a134c8fb416582ca0984186416590323bac0b2830c90330a6c863803f0b26477c8bc824b03fa1e342f287ad0c5e009c16883d11032477245fc435085e10dc8f391ef144a47f245ac58d04a60d842178984915716344c28db490eb163412995ec90a710bc3ec483b885a4e02411c50d087d028e0519472903b1b749544819a3360c0c46047c3a63a5b823b9c59b0a8e30c23a3c2cd1b1e22ea390d4c305311c1e15682908df700a410f82f488171c6420545478de21bacb6f932e81df079c0774545ad2a451a1ddd39705290ee61dc8908838307040a287390a8e0eec5d381bd2a0202b414841c18a8a009c2e381450e72151c1dd81c1016e51240de86ff1b8e166ca3d8ca30b6a05ec4b046ad8b2629f232fc59d286915160a285470a8a07022b5c3ff080215948dd42b985721c022a2d48b0ad6130c2e381450e72151c32f854507762e9c05b81bd0dfa24d40eb891d094e106434588e28cf741a4832904d08ca411a2b5d48b0992151c0a2856a8cbf151c9ca4643a26a473c8f44633806e00c473241bba76a21ec0dd40e1839a03840d244c5926e246c39284c5094d18b601e85951869185675a80cd0866109472c89431da117e62609354819b03349d641a994a206a22fbcbaf13e5179e101954680f30b3403c88ba896b10f425a458581061bea2bdc6430fca1d9440e8e5d01e915ce89e8f752289149e4558d9685870b0c70688d4818b38840628caa89ff4a649438465252913ee23b94ce8997166c4f843a1876e34621c2c0271372194425495992d3e009c4df873d09822e4432789b3136a26ac1c28409296e26dc40c883509f6132c26689bb0aa24d3cb04865e870b009c31089ab078a1c6c30589c10ca25a7c1d08385132a514429343a1804e26fc30f89b50c1613fa1c2c9bf0d221cac2a687c310a61ad44d7932902fe26fca9a83a1135a407c1c2814d24c1149e01389bf0d2226c4397862113560f1430f89b50c3a182c2a695990ae6149c429833b203e1ad49bd958a8ae7009c30f89b50c16194427fc4a9106e207427f89b28a4f1944254802720aa1f9440e94b7081226ca292c0190022021e039808681cf16cc073436d86da131a0afc04106ae057c04396a928de4e0c02c94ea8a3b004c00d80868a3333e4944451780b2036a258cc3b1679126e5638a39136623f4576445985b62a321cecfc105822d541c98a52825b075c096437f87860efc5b643779ec639941298f8a8343078c05581a086eb2b5c55b4363ac7246a2191c5cf185d0b8e8b491a885c31ca419595e685b714f42988a86857f10a495e42b5a5ea118496b421797ee4cd2105c5f70a324e5a0fbc42f1f69076e2b78660837f154495d41098db631ec8ed4107a3a61b648ea410392e6403a07fc5a7042d01ce170807281fb13c483740fb8aca433a067c71b0e421be2066cead1d71032e1989237295503260eb963b22b902ce36087390df102beb2390e0810b)) (q (ReplayFast.packedGroup 6 0x5684631826b175632740288c6511f62b744df87431b5902362678cfb011a360c4988ccb0b2e07746b583eb09ea36040b58c63130610dc2a88d7887d724c466584cf19f602346c1823b07d635f44a88d690226165cae543eb899e33ec0468d83047624c4665803b03fe1e443b88789104a196c2778a6509b24d7c36785030a6a063c2a48d80811b33ec4988ccb0b2e1a0c0468d6912a235f408a83ea811b24c4665811301190fae27795ca811b133c0ee8d6b02d6318c0288cfb1262332c3418c450f1201542ce859700760f241e69457266a3274007808d2b8a35dc6ba95fb07d61d0c6a8468380aa56d446341dd8d06360c560833b00aa0774ada816c95834cec02a4683867601540ee89310d06570c0b64683958235a44988ccb12a235f46c585890d421a0c43b8793117a33ea560c055188251542678317048a170c19d82030796362c35082691581310616b833b18a20c3cae1805480e3193c1f3405580e2029c02a40c580fe020c014407180e20f241e68a29018904ce0898132987716d4866408f8786023a61bc0530b5a08fc5864c359dce3b7a1cccd2f00420e62617cfb315d91e9608a87a498472ee457182c71409304659b8adf057a28025fbc1e5059d2f661e993330ad92f264d984af15c128fe5e48433147d2f267438e8a81fb03f48244a85950a3fcc0178ea4975f2a9c4c28f0d08f639ca5d3c61105552e362b895bf045d2cfe0228a7091c7238c37e4b218036004c0434a7987a629e45d948a790c6229a58bccd3266a00440098eee8f2f164c3cb4a17813e24dc22849f59f6210041ff8fd513c7004c2b49410922b105c2af935c91b7116c46d855113c5116e48a84612986278c22d8551252d083e01d8c452b96083c3c849e3922a11a42308465254a530c7ed4991ab9600249154915922a3f0c6ab83ff08023ec42b4801328224b8a48ad4c3251a245496d84770aa24b9a48ac4a923c6530c46dc8db08ea489246dc9f51f99162e2c5964a916f236c48a42b981b20ae227dc46d09f521e61e7828e87e31ce41f845f98e7a17e240dc2af25c9060e0c192f88f8b018489b4127824e4922312c3f906bd07ce117857103e615943128228830f56cc0c346478de6191a38ac343271514c69688a16898f16cc84c449f83ea3a721dec4c10c3e1cf424f84a5077a077c3368e00870f062c3658386896312ec2578be687e31afc45b428f80e6050e29893fb0e6648a42639021077e1cf432984a909820a3c1f889c9140626742a786190382283c0a18a091b4a1acc40d84b10e290fc61479229098e408439e85310b8e0b0452781c1168a278c1da8b2102fe27c42ee85db0f890a3e91484c720421cf432984c1095214c42e3887907e20b0414780ab16722cfc5a28533087a27c41438b2119a2526caad43f1a452131c810873d0ca612a426088790b8e27245078a0313e20a1c4f5899107e228224c8d229098e408439e86530952130443c8b3d141d0a1e2ee83c9074e0f046e382870a8d21e6298814310f2272450188d1141121e629e839305822ce443c8b3e927701b4a524531a452131c810873d0ca615444f8853114e624ec5e183b71b8d24ee91484c720421cf432984a90bf22edc595814311a22ef2298d229098e408439e8653095217e45db89f10bb6177459585c703820ed45e18143177a14c4a1e8b9502fe1f1231fc34d18fd12c634884b0828718fc1c583b5073e050c4f98a73172a14f44a386b50ef6225c9fd89911771050e31f828f076a050a31fc93b2452131c4f98b8d162e078c31f8a72971b0d5c2634b178532029c58b8b95134629cc387919b2b8d2c5e810873d27122504a8f913f13e124ee14781430c7f0514387428fa4521cf426385c70582408459e8b4513c62c84365818b073e1b24a79896709820a3c58b863e8287131c4ce81e5028618fe1ab83c90d96062c4a0839f050a24ec6138b1306dd050e91484c727f612c4348854d0e661cf41df8b8d139228144f58b3d141e14dc33e86b5071e18fc0a1888d13b61f2c4278ad7053e534c4ce4b8da4521cf41608b2113c62d1459ec3b706312b9e1a695f1061631fc6708567127e58fa4f1c4c724520e3c35a93fb0e66079c160835715ce2c44349833f2c6e1f944f1877b05ae251c5278145076a0c2a573c6b50d9e2b5c527853d015605cc33c867d16752b5e1e5902112a64db44f84a9f808e06cc9c14a99ad6a09c2543d17b232e09448534a85806200ec74546d39fc2439a313c627220e162c87046278b1a166494b415fa51e0c4a0acc6270946034c9f086d3269a15bc0ed8b1302be05640e092112be12a0e313849f0b664f849a68a830ca216cc542835507cd2a1632883e507cd2a0e313849f06ae16fc2d9826894fb0c3c6e7869e94eb0d3c1874125993214342bb8de9024a138a016ca1b20ea4224016846d20a5286e0168a1b20a500b6a2f802d2a463a52016d01d005a530c7b0402da10e4224016905f08ea11a483a8a2520d529c602e808694d734540434a3b898e4ccc8884a1ba112154423b908283ef39bc0fb8fcc93eb11a496d49f18e7a3ada4ddc1d7264612824dcc2690d9a26624d3c931008e06d445f4055926201524c2d2a71e7e10a49664109a2ce3b1c2149160820f4654084810682af055c198497388ee2b9a4b8d1872302117c8be49619262011c0a288be9287) (q (ReplayFast.packedGroup 6 0x2d1c06184b303ce046458a834f066e56fc0a986cf0812007439e89110aa20e742e18b73118e10044a98d7d13e225321cec07313962cec16c8b470966030c5978b53169a1a441e68aab0812243c0f38119162a0d3cadf83370e7a24442a886cf073a25248d791b10a7a19944a98a5292931cf41a781530d9e01cc4e58ad707a2294c055853d1f6e496c54f8c5116265b021cec73d069e45fc7248ad707390f360f383cc922300744b3922106862aaa31fcb4716a225bc5a6461387560c4a16cc2d90bf22d42306c61f06d31cf432942d9967601cc4e582d9165e5324555806f059618bc2f28b530b960f940b58ed885b301cc4e58b3b097a2d4c398801d059a01e419d8343067e2aac58a815306d21ff45498a53028e04fc49b8c250c1a087c0ab891108320b5c172830105fa35ac591852705b22d52306c16f028e00740978a53079e01cc4e58613030a4c2c5a7853304290da65a9807313962cec25e807906760d0c555833f162a2d340a9801d010601fc1b481c1126224dc31f815486d301cc4e584bd00f201b419f8b1506760b341e785cb0e62243c529816718fe2c8c9858d89164e1f843f287dd0fc61c34306880310fe1d943e5886918de10e4acd80f306d219042ca894899571a2c34486c6993b1cb4a4c48e3993a32aa2e0d5010b82238a1b4c17306d1362e1358cc104e1360e55a8d3d0ade056466e8905893a3352092c12522611b4e369846f08f64542369cf7908da3dda092c9050da5015602a8124953f015454f468780aa1a1a34bc0550d2d22fe02a88be814701540514a9780aa2a5a2a3c0550a8d1dce02a87728f8701543e142e180aa0b820adc05502b5360602a9056924701544914d7d80aa4e0a289c0550a2535e602a90dc9aef01549ba4d7580aa4a8a323c0550c8d35b602a936c9ad701549d148cb80aa232a5bdc05516f5262602a89889ad301549594d5b80aa493a0e1c0550385355e02a90069aa701549984d5180aa39fa091c055024534be02a92e89a2b01547cb4d0d80aa378a226c055089917d602a85f499ff015492f4cfb80aa3e9a678c0551fbd338602a947099ab0154a394ccb80aa38aa656c0551f7d32ae02a8f58994301547ec4c9d80aa4c72332c0550cc9019e02a806698f7015487f439780aa0e5a636c0551941318e02a8df298bb01549b04c5180aa57ba336c0550cd9310602a96de975b0154b694bab80aa44025bbc05528dd2b5602a9540952b01546ad466f80aa19ba48fc05528391ca602a872883c301540f0487180aa38da3dac0550f691c3e1da870e8f8b0a3c24689dd26320fec29b96108df7015439b86bf1ab504f602a81ab00ce04f2302cc1b18422f444678a908bab07d404c8073294e01541468ea10b36167c2b4830b242207d49ef80730df6003c0098b73008252f4b60899305ea08bc302827f018e0f9c2ea8ad51c622a542ff8ac316ee2afa37dc0732ca107d602a828d013207d405b88e1028a2464185866b16d630c437d961b230a21c237dc28d061607d405b8099123209fc02a809903ea1f14315954701b21bec53547c580aa07d447080730f8a048c4988687123e01748ff47c580aa075c3e2826928dd2a1e03989b28c1f015454b828a8bab464c2ea918d150e04ec853457b83ce0b3430780c30af622ea5bcd39116352dde6dc8a5d1549255e4ab8b770765089e2de822696b32eb48058ad091df01544774ae780aa33545894ac1aaee3c1251dc011004223ea48ec0111239266613f829092bb1a24345858292a315447ca493180aa32b248ec02127b1240e8cd94a691f7240c00b45859c5e08643928267056e05542c24891ab322242463c35716e648444cc95992956243417f8fdc8c7f01541da8953028a24749088ae722010a1e01387371122501c1db8d192c8a1c7c7588fdd050e0704a128f9f16260c2c133832f05e9083631f820d251d224602a87372582193a438d41d12b91d0e02a807328dd1c9eafd8b588e4701cc28e8a3a89f713ec96e845f25f51ba630f95631d3517562ea903f0dd240d438ed4570531175682085d520761c7423a8f4e8bab410439190410baa40e438e84691e9d1c7637494c32069175638e8e831fd61ba481a8a250ba91c8e31b900c8e3b1ba4a91903484831e8499b82408dd31ba4820846d0aa240ea374d04108ee40f2341c0c707cd175645a9036899f01fc0b644c78d6a1cbc263833b10e1131ead386e9111a04bc3e592b7061d100e30f84c724710fae1668d96879b174447843cb82d65792059c3a701650e0613f838103ae22421e4c07f0106184a1e3cfdd16260a6211dc5930b1a475a0efc8bd0f1e218c35084f50dae1a020eecc5d080507662cb820e811b066c09a40718b26260a02ac05528be01cc04687270e3a0f341e3807103b2133c1018b7883b301cc04687270e3a0f341e381d907ce193cadb805483b30154391871d07960f34adb89b8811b133c67d808d04761a0c6c1408d811a362c02a95c319f6077c1f58d830b1a24c40ee8d6b011a362c02a84cf04060f24393871d03b20f1c631826b060a35b467b89830c9e172c47543eb83ba35ac0468d8b07d601520efc1dd1ad602346c5805503be0fae182842b0531077e2678d830b4e33ec2c68931199607746b5808d1b160bec6b4803b03fe1e2c3a485d50f124cdc08980550b3e080c0ef83c72b86) (ReplayFast.packedGroup 6 0x289420ac4151c0511367d88ce6883311f41fbc3f71bea11347078a251c46119c20c444d889a395c1fb8df50a9e3494a918dc5191911361fb945f1be9019e247841d08aa019a20cc5511c9d0fde2a883d388f2393a1d6cd0f1a362c5c68b40919ab202446ee43a59bde10bc63843498cfe32020fac167190906f621383a903774dbc69641ad8f26211a0c8c19118b6096c690419184a2093c644418789e213dc6754181884e34b2051ce5f014634a20bfc54f0a9a014c214841081471e140518df908ee1544729417b849607f2051d7010146517c72d40a381461e142a783610f121d1420984691c26289471340a3992205ec65f952308f637e204fc09f014505ee0bd94c31bf105ee3c2810108c2389c04d84771ca63e7c02a802d1c8e09dc2768789104a5bea0a1c03f0a9e15341258053085207f465c8410816b5ba465193c91862166cb3d854681631b4c2b9406b80a60642031c06b00c602d42a880b11dc2075c0bf81452986348c0c0840100220ffc2b384530e4e0a4a058c0b500d601cc2aa81810286154403181450382171c0bd963f016e02c41a796c1035a4b445b583b51ee2114c68989090e02061c26241ad828a02d40bd834f2d82054c2a881ad069218fa0d6c1c1028a02d403985550302050c03584c102f658fc1a783ad2d8202c405b8551031e171c2f287430a3a23041e9886f035a0174262939716d640648ec8107239618b48d3417b816a1544b6283b5028a02c405b80730b8e018c03580b50aaa06040bd88e10aa206f4689817f0e4e0a420bdd3970ade4e5c6eb8d7480d701cc2e383a5016a132403586210aa215540c0817b26a606ecaac8153126202dcb6241bb899218840e094490f8650d4651817f27ca05f689f872882f701cc05a84c900d61554a2480730b8e02d42aa84c900d60e94461946902f64d4c10e8621028a070433282610bba160c337830e82f7159c2bb85f5125501ae0a280b50aa229bca6183f702fa05ec03985c7016e00a4035805d02d602d426481ad028a07040dd8db10cca0c4a0ddd4c307ee05f40bd80730b8e02dc014806b00ba0e940ea863f02d602d42649377035a15440c08145037602dca618073016a15540c081430aa205140e0841903ea0a4220cd2d10b922f644b8406ba9860fdc0be817b00e6171c05b8029016a06b40bf81d5074a15440c081450aaa018c0e0942300d64d2c1ab892287ef0e9405a85510302051403984c90aaa070466a8397184a07840638151129e26821d2c145016a15441a4c3b51a25050e62e8d77093213243108142837314842498a688303051438740b5816a05ac0e08181037202d40b59666837307d499f4181816a548c0318145076a06e45c5835c816b02d40c081c10bca132c4a94181828a1c3c0318181036333f40d78c47080106060c080b500e65654a529110830307040c08d3116d60d7c9cb8b1a8303060426f84dd002600842bb840108a60d7a0d7ccfd1f6234d20c0c145076a0a641fb8291298610fc1a440b5816a19420a1d38f270a137a05ac0b52aee1cf46a78063028a070403985c328be06049d48ca309ba06bc0a1937d0ada0db4822853082871cf49be8142835f3b4480a8ae317e628145f68bb90d22079c47841818bb64df41ab8180816b1cf4a68807302c202d40d7807f0c7e4df49aa8d91121d06bea918d4f29a2071448896e908a60d7205ac16b2a460584abb94d10a521cf46a7806300e6246c46c86552daa06bc24281c515ca145c2bf95671a5e022c77e939f18260f4405a41af8e7a353cb6a874d089a195448d952302c25344039806500fe2dec22e4181a19e031a064c6a118ee3152031c1c100c615440648cf10aca0ffc2a18553030206bc24e8a8306bd06be06480630aa607042a180671ab605141d295668193018c2a981c10a8605fc2a8885903023c2c06481af03620a520c0ccfb08362eb40bf93e680c7018c0c081d7092e33ea0c0c06304fa15540a281c10302078467d8067029e12546ab8521129e356a0c0c0630aaa07040bf81810832106c9f38bac883305140ea80630aaa07040bf81811ab6017c0b6827d083215dc5b5800f080205144508b75094510660318555038205fc0c08d5b083212540ea800f080209f403985c70942160c67f866f1142128e0a28d150621128603184950aaa07040bf81811ab6017c2b493e5176a070a031c4a300c6142c770840107fe075c0be8181001e159c22984a08947272c0b0805f1a7a2ad42b789bb03c212740ac4063914a058c2ab871b028a07043e2806700c606b454f84a3264615dc5b58a52953f1f140318067035a058c0a281c1083615c49088a5396ea0c423e2c41d084215bc4dd81c10842484420e816329a254f403981e101b212743e249cb8aae1c5c0a2816d297a509c0a88e891a46349c2b7857109421ed429193968f8b1f141f949a197564f9c89d496f8c1e0a4a4b3c03b195d25260f3958c8e4f1c043934911808206bc5bb490fac1e0a4a463c73d0c9d18fe03985c7010601fc49843cd80e60f4a1cec9a1147a0b1c53b4337a042194a16cc3b72b7e0e0c2bc927282330b6459d8b5300e62d34348811916aa5614597833700e6272c59d83cd15560b561db82d50aa24f2c68c4119ab0a0b6459d8b5300e6046419bc9dd0c7d046603989cb16a62cec5a68691165e0f3455582d9121e)))) (q (q (ReplayFast.packedGroup 6 0x152c11984e728f6179437d83bd17c9139e0c08c891a42092c6c24187902234820c0c18703021d1442b85c309ae028c3348417080e059402081010996171c273418783021ffc3c980a30a16061c62d8307192631aa285c1810e8a1fac3ff8793082e059444f83610a16330c2798d1b00aa343c2308d248a1706043ff879306c200cc3ac85c301460c1c680819126f1061e20b816518ae061c2798c8500aa31e42308c8c89cf162c31784c92bb2070448390770171136e0b284db1c3d135e20b84d70146166c0b28e5708b611dc26dc0551c95135e0c087ff0f26135c13b8d2489af06043ff879308c211dc26b82771a1d135e0c087ff0f26159c20b816500aa4e5c9d58d1b0a36124c66a83610941105e00287a70282105c45444cb8466127646b857e882f2024051866908c21fb423b8e0110c900160b2800500924cf40514005800a132c24e8165022a153c2a680731a0e135401d936512ce1e240c787450fea209404884db1626157c6388053082d13562c98df48997001426581ab105a209c3c987f70a9e15340b3816918e236ac6838053049e00c420b855903f9132e05183011b251316051849d060251546c9449d82ca028cad08cd6800b001427284ed098a06ac41688270f261fdc24e43ad875a028a262c165098a269c05183011b411316457855119d50eb61808854800b00143f587f30e8a20943c996fb09390016051854f0a9615341d696fb0356135c26a800b000a00242b0855b0abe0ff420b84290ff2202c22284c518ae0c0463344c582ca059c457844d19bd0eb641688270f261fdc1d6849d83021064051849d094635740b38cc68947059c677449d883205fc62f849d1912109c0d6449d8146166ca1a8c8d18b608cc01f94ba875b209c3fb841902fe20b43c980a3030e0eb46448c5f0b3650d464682330b2236d462d43ad830e209c3fb841901460eb44308d5d11310eb60c388270fee1064416879302ca0eb46a4805d1a4223042cc82331b690eb620c816511d23534230844d1a7505961d6855102c9126627696fa87ef109c72b43d38d16241a0ddc54f0a9615342608c0e82cb06ec0b2847b07a50eb60b281bb08f620221a4c4e92df507d62cd864b152a178a0ddc14102ca06ec2a880a31a6222a20ddc1bb1bd506f603984c8837711f46fa41ad9a5a047464441ab8cc6046c26d4165814605946598cbb08ee34c46524187884e06ec66441658aa220fa0a0cd310147153c1a480a30282517ca918c97196e314c1b087890e8a104c2b58ca88283530c051411d8a9e1534b7b40a3875a0d2405183f700e605040b28187194a37d46f584f509ce335c6f38d07023a1e249e8411d8e8a04742328ddc823b0484269827d023a376420c8d36830f05940a083f7075a028c27884eb1c9e38ec68d93d10f121d140bf84610989059603983f702ca128c0c381ab037a11dc29080a30a96134c0c781b31ba61b6c29f81ad04ed06f61fb8165028206ac0518e4f27a21e24a5f8825085206f20c3c3f702ca0504051818703ea132c41281bd837a5c441d6849908ee17d224cc3ad1c9e118413e8e1a83eb0fdc0b280a30f1221ac0d541bd9c0e11dc70741ab9a3611dc692418799d611dc679416580e60fdc1a480a30a9632946fa8deb0dae11946ee81650f12211429f818f09a6126466b4165869232940518df507ee37ac2328ddd0dae01cc2a581870a7e063c2698cd702ca127443b4187814637d40a088470f26142a0b2c0a30e8a0eb46fa83f71bd611946ee814119ae059413e8dd882cb153c2a680531229050603985c707ee0d24051854b028232946fa8deb18e21b5c0b284651bba1ef40c781870a7e335c24e8846830f152c0c781ab0a7e247c42287f5104a0244b8880f91bcd05960a08c7107ee37ac05184f52e1505061fb80a3028213c40fa81868283145c03985c707ee05947278c85037a33ac2308e1b0136134c0d5814111dd06f61fb8e4f075a028c01e84611c36026c6e88e07037a392c4748d4508321ffc3c9886b1a35059628b857308ee323405184770c5a395c4748d4d0b2a05ac6df83d51c1e10643ff879302ca3492316c0a3007a11dc1d681bd1c1e05ac6df88210beb390c03385208ae711dc67981671919148622f8e228a2f0fdc251450ba7a2341a265c42902fe4dbc38944c59c36019c70344a3869232ec23b8cb28943321423b8c8c8123026c04c8090893b1e4c24cc86b1a0d11562308e42889b040403187bc87ef15441d6c349014620fc1fb844d075a22a427b89a7115d11361a4883f089a530c454444d87ee028c4048843089a1e9c23083990fd9113601f8498882b01cc3de43f7901221941d6847711510eb61a494c3107d0d261a48809075a11f443243ad869220241d6847b11510eb61d687a7162e11a43f643ad88f63ec4454434987ee11ec24e844d093a11541a480a3075a3864b88882d0f2650a466f886b1a1d0eb624e845506920fdc0518a25075a1534a2f95231f6238fc20a8c80875b1ffc3fd879310525c4423e83ad10d650a4673449d8146341c1fb834908aa377424e8de708fa37ac05388230525127601b84998f2e5c4222ac46907ed0d262a883488833153c2a690d286930d2420c83f708f637aa1a4c349089b34ac1ff434987ee028ca14854d089a13bc68b945f10d61004a918e3f08d21e241a48e190e8a) (q (ReplayFast.packedGroup 6 0x111699d8417085717e420cca551141105e0ae802718a2240a208c2930bb6166c4a688a5114240843258c4128550f4e0208298850f35740b580270b360a1c0b3947b194614749d4861d0b621d6c32387d524f90a1e39e828707a635b2143c16b050d103e0bf8b1287a70d5c1e943f7a25242ba1e9c3f704ce56d41e943f78b3618845b588b707a6582c007861687a7187c8108b6b0cca2c6c9d5835e877b22fc58d4287804e171c48b8737050e0ef49e542878dea0a1a1dec59b076e33fa143c0b5004e171c14343adac562f6c6f08772874b4fcc4624349849608fc7f3432b93320f9a116d04d20a211f47a8408f8d9a08b2000c001011d0a26000940484ab0004833420b800221420eac0012a25074e000950683930004a9941bb80021e020d5c00103a50646000874e8303000444d41658002213a0a1c6f30dda1ca20a0d01b09e6474a094d11509e63fea08ec68907a5040608090ed2151040601f803b201d01560b4805481471a4c0f382ee812302448e2926723a5024604891a108e24692048c46d1b35019e6f48c6280ab059c13840078a460754a1384cf0106313a001c59b1882160a000c0a302ca00040018007085622a42a88df51bd6119413e8ddc800f01542a8800680ab015400080030146166c2d985df28f622b44328553066d0156294800708ee2022003c0010006028c2cd85b30bbe009c2e3816500ce192c3248c410b06001c625840501ce4cb40078288800f000400180a30b3616cc0dd85de8007000c3be80070aa2381a003c0030002383c0b2945708ee3762000c00302ca028c00080072b423762003c0030002028c0038055060e336a02ac0030002342c7058091023a380c02a8e0709e62e1a02ac00300021df402a8164800f000c0008e0b0efa02440b280071c0e269c66d811d1c06015602a8142800f000c0008daf1c16024421a8d0b000e336c2798cb0800f028c63080030002382c0488d0b0656380a000c101113202440a088a9086a210c2c68007109601b40e48be102ca028c09487a718c21d4c457810d0002329c06e82548253047445783ad1022560c0d5410180ce0404003809100da153c2a881291c9636ec71f819109ca117c70f848f1bee09b45774129825215440338101000e0244036854f086a094c10581811c361184727418183020cae2728b868417123c6fb826d15c1060622f8e18825315440338101012215346908d171a3610d42728bec8203001c048806d014615340a085511bde341c6d58deb04a604046f3875310b213841368d372aa2364c18b8abc820305046f780911a0e094c2c68075028237bc0488d0706c21e2441281ab098901d608a84e92b95001e04880a3000e05044548def1a0e15441838deb19ae019c6f383492dde20b2033c551014619a43a9806709ba006c094947524221082003c091000e210c44c8253086a01d4457811d0f4e323c279886507321fb4230880880eb0c1c05140078aa2001c72584771cad001e05183070aa2024421a80750202047467584e5000d0406048843519ce345c71d84f31eba35fa03ac1650146153c2a6875317c6004c01084c300e90246048810102d60602080c165020231ac1de884a8203024408081819146154425041018202024400180a3081e1df44218167115e22f43c4882509321e9c69e8753156a04a44828158828737f42308e0e8203024400181651c1622646448d210aa2017c08080410b325aa472581670b8e05fc1198cef005213cc25f40918146050cae18d070122059c0b5880d19ae36ac3c988bd1bdd050e0b280a32b4231c208ec4ed2dfa227a048c8a902ca04040488186800f028c44f87eb104a06ac17d8cce800b01cc4a14003882e001c001800508521544250816501460104080817f030202e2002c0050282377420b820b1be9000e00380030282050a001c417000e0cac0028141023a37bc6ee85870006106469b816b1b560e9468340038ffe1fe43c9880b00050e961288165020205fc2e3804100ba059c0148cd7021a329c12ac18f284904760b28007000a109c22d4005800a001c20b811d04aa0cae195842708523222195c1410749095603980a30cca19a40b28181076e509418c84e2823b04740b2414387ee37d2002c007082e050400281651bce10a46408e4308c2113470c4007828200140038de70286115470c414382ca001c0028d170282379c6bf85990286320408ec44d082d000e2a7854b0bd611140018d0709aa4d92003c141000e105c6fa811d1bba082e23285511bd504760b2820b0146105c0a08007082231c408e87f91016059402a874510ae37d46b987b11bde1994048825526924f7414742558146105c0a08007082231c408e874510ae37d43d88def0b3609542da864b0bbd0956051841702ca37540a08007082231c408e87ff0eb219a43948d570d9a048434d8cd7065636ac12a8cb48823105c207c165077b04040d6c17f030f010403ac0630171001e051841702ca01d4020810102fe02e40038181838219920bfc095012e3352003c18100ea105c0b284cb1a42153c2a5854d1022323c3c487450fea104420784a3000e1574279844509b501d60c083bd00ea06b43ff8793030d01d605184d72bb20ef420b81650aa215540e084a1006605fc02987ff0eb201d406e85c7284a23946ab43bd8146135caec84070a9e) (ReplayFast.packedGroup 6 0x81444e871106490bb627384331e3d08b627b91a6842f476c35091d682af087c0ab41bb800e09b20d2c0070ca10656b609429018d06468d48c75233d061e86a924482ef091484d41718b12094c107414184925692094d1831daa404c8d0883b237d048646e806480b7350c02d84c4822307140c34107873e0bb418840fd8e662522076c047117d03ae63683108127347ca06864e800f517c251800708220d5c04940e388ee11b4882409381d6142ca2f80ed1ff6130c75584a301c604a488a8e7b0126408406380070bba08cc013846b1c3a44243258df7034a43d4226910f26f204543aa40ed81d6142c04990210986517c063800701c6128c2ee80270b2203b47538ff708da3874882864b1bee0694878910d0852495a076c47701c503ae07180eb08ee03ac28580932042001c2ee802701da03f483d95d90e6e069207ec50b01c608cc2728c8f08d6041a076c4c328be031c42c80e301d611ac11984f3191e024c81084c328be001c2ee802720e2192c0d2813b08a903ae11980e310221e443ab803f0986517c06384a301d63cfc42c898526f24b32075c23301c620443c6885f0b32024c81080070bb608b401385c70c5e03b2049c4c328be031c285800701c6128c2ee85db0466009c2e3862f01261664408878d10be03ac76b91d3202e461c41d91c92bb22394076c6cf0e6e000c2f4860881d7142c07184a328be130c1198477012225cc0a08df71c7a323a049c0ed2165001e261945f01c6024c0038c33046603ac2038477223a3aac22684f10066322a076c477216d03ae2fc80e30bb611dc20d90f4800f024c25185db0bf2001c20d90f0800f517c2fc84a31c3a4454071847b1ed64eac2bb86572142176c2ee8849276a026c2618ea70466009c2e3862f085203acb6e8417297a1ed400340eba1664d2484a8879186e06549ff409381c6024c285847701da11ec0718233191e128ca2f84c30bba176c01385c70e7a17e40318557083619245498dff01d60a94a1280fd0cde0df417a40fd986a10a48f540ed81c6176c2ee84c328be128c049850b07f611b4557823308ee204423087910eae00fc088899f01fa192c076844282233d0497592fd26f209f496740eb9f6e10a45d740938946024c07584ff210103ae049823301c603ac2788c8f08d6142c083c0e30946517c261867b20b209f483940eb8126128c27f802c812708cc07188110f1e218c3c887710946517c2618eff191e03ac083846b08be044404993028223117c235811123ea47ec13e907c8223210429e8974820f0a9490140ed8256532c30d8d568127024c13e92f081d7038c119945f09463bfc647812f10221e443b88c33098617742ed80eb08d611e407684d7020e024c9e99302820f009c265971b1e72063c2148d430bf2107c96440eda996186c10b40eb930a3cfc21993d325f5038e07184a328be10aa071c1070946517c2618233014e04840b890e9254e3c446f8833718664abc6da84f50f121e443c787a10ee2218cae58991026a043c08880ed01d6038c29e819d032206ec3429255101e1f34146848102ee4fd48b24217ab96043439e8d56834b57640e094251aad05c61ab8107025e128ca2f82330c5e0cdc61981712432432490f8e2d0dae00ec6da86ad0f1e15843a54171804e171c251833710ba130ca2f8121020e04bcabb817121ca3c0487586d714422f54a5e831305820a34a34811882e3517c19b8c330986031c0909021020e04bc25182330c5e00ec6da878f10c606940b88aaf10b2085c29b8d0900d64a54187864b0256355a10bd45f09462abc2ee85db046618bc35685e929960c3a0b8c1070c5e08cc261945f09460cdc6198db50f1e218c0d287910ee2009c2e3885d0242029c09785dd0bb605c461c8135022a4a745878405000d069601d8f1309aa3c320b8cdb50f1a217c3c787c910c61e443b8803b18720a944c88505026a043c0b880eb01c606443ba82170c0614f428b81a4842f1ab42b085e90d0a532c10b433789460cdc1db93ca866f0484810822d8e7a35b2090c1070946517c2ee82330c5e469485491a90b26048411695d900ea468a116d45f020e04bc08091a92152128c119862f0d9e4f2c356828d0bda4562090d0a90b2604bc08081fd0f1e218c26a91aa820f041ca2f850b1fd9041e251945f098617742ed873d0bf208b422280c7060e30cc08391a9254e3c449579145204236743c788630606495467c92a10242355a083c0c7083208cc3178303066e469476781070062119435695c1233d0cde6198233004e171c3179021066e33a4178803103fa1e3c3c6886310be145c2f485eb0b064a2c948866d0a31145e35696ed10390cde32b8290845b517c2fc873d0946130c2ee82330c5e403c8268e8520a20cdc018822d0cf64eac2f485770d5a1b3c36b868d1435142e25184ff888a430227dc461215913a601894dc89cf4a6c942842d1e25128e2a8873d066e517c2fc84a289b7171c4ad44a389462c6a265c03b0995135e7b78f5f1fca4c5c2658fd689ab1b5c9ae85610d59132e62287910ee21e244128a65144614d49af44c580b23452261c161010656d401385f900c635f47bf44bf86de31b2251c3370ca657541af44a189f613fa24cc12b179d115679c84292591105e20b933b08aa19248108b1a88ab11142a88368889b43d487484291d55))) (q (ReplayFast.packedGroup 6 0x14ec10a40e981d225321f9d0a91d3210d485a40e9963603a41f043ef8a0a19821dec9af158a0b3456543ad800e09c200ac00f002a004494743a98bf63f120f9c1f3056108c61f3827104ce16d411843618e3e0bf419a40398b8e14740e288ee806f00e401f80371f5100e601c90e08603188430e861f153a582213ac46d08ee3bcc2a88ef683bb001c4f841b58e5e196445c41998e360f8a07fc4771db503a632b85fb1af1011e14385e480131ecc99b8317048a333400480fe807b09d401e804728be03a20a1c271000e04a62cd941a81d309ac42c80e88097101c9d493430df61792023c129008e012c00980210bca141403180270e7a155ca2f80b91abe1172025c1290096011a00dd5c50036012e6519410808f012c023901301d2050c8e384f70ad646820a1c1290ea6004c99e83ac808f04a40b4804703ba4682074c03d1daa470c85783610f221d5c0188f73190e46b2025c143202606d4180804b238642bc1d4918301d24cf48e340e98b1a04a401e8ed501d21a843c788632b7606621d4c14302d2404a180c03d223d09d61d68128836b050c80981291946505a0ccc4e122e5050e01e8ed5005e050c3b78137022645cc270812882871fbc3c78129007a3b548578143238e19a40cc859f06c2470c30b85e50d1a004c20386fb2685066601e8ed52342227c46481b52385050e85787ef0f1e00f476a802f188a3dcc066865f23420c041d441398cbe0332094d1bf007a3b5409491c70cb642bc01885970332404c08a84ef02861e243c8878f104a1dc443184d90272423c281818f0a6a1b3c2a491c08287066480990af0252471c01e8c4504663dcc066865f0285066601e8ed5215e06648e183610332470c09491c7237e00f476a87910fe250a41f791a0833300f476a90af006204a48e391bf033245cc08d83bd224a033413a831702d2460a1dec03d237e04a48e3933b02d2468427583bd215d06668df8129238e4cec8d084eb03324cec8d090af007a0be41dec5ef191e0c0642c8ed08333471c99d91a109d642bc01e8ed5019a0be48c180c704ce25ec2b98af8825306648c191bf007a42bc2f7812920260ef499d91a1060245cc40887890f6630fc18b853f22490ef60239455234104a601e8ed5215e00c40cc85ef230604bc094945f238622f43c88757190e15ac8d64199877a46fc01e8307202613b408a91a10b3e517ca2c91c3033242bc7b98f1c877b00f41de80cd0a7e3dca1dec3f3202651541de91a087e746fc08a803d1daa00bc09b876b0ede1d443c783f323860d8485743f3807a517c20b855d1da90ef685783f9007a323c88f81b5882e3b4201ec16b2a46059c80991a1007a011e1fc81a907f2024458d81b5008e0ef20d4ca510352404a1d6d1a10c4a0e6404841999f0a06641829190828746848df84ed007a050c7689686828700f40a190af027646820a1c859019900f60a191bf075a471c8d084ed00e600f42828499038a1e94281845307e611744888370893346848df8233027642ba1d6c0730b8e0a1c1d68090828705ac8c180730b8e04bc24c859b080e0a1c2b785af0b6257641d685e503821cec0a191c12d6e22dc97f8a62893305ac24c82331062235c58d4499a15e46840b5918307aa46b409788110abe1e242b885b5266e44942ac805722e60c5424c455fa15e468440887910ee2101c8e384f7027646fc61c810d022645cc33a80911b7a18920d4d0af234220443c8858b0abe06a22c5d1c323061d5c857812f1daa09c409495e5223e2dfc4be96b7235a44941cc896c835342bc8d081a9238e04bc2c596b709da46fc3348e0106bd162e8d08c8f1a7a3bf20d4d1c32306468435084f7035234f488f455fa386460c85791a110221e3c4318599007a168c2af91c70d42032427b86810ae7181c8e2455fa15e46842af805f0b7e09a4043801302761d4c8df455fa38642bc8d088110f221fc409791ad19925adc2769211237e4c7c757835e8abb3b449bc91ac8ab71674a0d4559862e46844088789266e015c1ea91ac8a9f19049fb8e348a9b283460182cd1781152e66e81e08a7f16d42034017983e2f444bc833b06863f8c57c81530a0a14fc3e7943102aa1c941728267010601fc00b80290c1e3144149453f82a625e410c821f173a4a3c6288521952e0a4a22dc45b2109146601f8e7a807700f401d87be8a2f463c8c6846123311446424887b089e5a3c92181e08a17030c21845058ade159c24042ed85da22ca27fc27311f9139e54a848089cb11d44fa44d7aa46517c2b58401035e278c1ff44d5897212dc51644cb976e12bc4f9408f811e15fa262c7170aad130e8cd8149056d025604b8095072d116646d930e85b70b6c299845885b70b6c60044a3a6c6586a046c4f5188a1e443b8808c883f407c4ec841e8903178c00385de809301243824455aac62a3a222c85904cd10c60b981ab0fa20daa215c58d24f106c60d88cfd035e10041ff8cd30a22004c2b4925c883f26fc4ff833d13c9106e7ab904908f641ca202c233167e15fa1bec41b06fa101220dc41b1e9a40b423e9030883740b4a61902708ee40c21bec41b204e12a41be441b88da40c220bc5b3080d104648e9348844301cc2e385650ade08821bed031205211d41be44078862001ca3d44058aa240a20fac00703e90df6a618f4c866f52f499d80c6840b) (q (ReplayFast.packedGroup 6 0x18c53181e30156025c00280f1183a2e5c2a48b7d076e0f1a078c0991fc6025c0028bd300e6277c0318a6303c604644f084eb0182184403685b7278502660318a6300e6277c055809900e6277c08c80c10e7a17240038097000a2dc41e18bd30d26018c53181e30b8e0cecb6a86750d0a2f144dc806d16fa186435780f10e561d9c0c040998e7a17240039448812f01cc4ef84b927850016002807313be172416681dd1fc50016002806d0b9219d47f1866500c6298c03989df14ba59145be4005a786018c531807313be172419d8005012e001c33a82692daa108ca9180ab2265025e0028fe300e6277c0318a6303c6297471a8b7d0eba1d8c3d487e31b12520432f83b71fc601cc4ef85c70b921b0460e8285023203ec06280c10c220aa41398182800b172403989df00c6298c2e3833b014e03cc3b187e31b2e2df41db86851fc619940028b13284a0c4c185809701321a2490b4685800e244c44846819956378472a4675800e529207dc07313be172419d806314c602ac2758fe3000e06ec9e1885901f63912275c07313be018c53180ab03c6046406085c90676384425d80f509d61cc439a8bd28ccb01cc4ef82cd0e6a172419d80a70cca046406084bb0cdb13ac6cf466580e6171c19d824314c6277c16685c91d9212ec52e803d16fa0edc65586638aa21bfa32fd419067e2d9a32cc7e5004a1d94a9f46558f5223b415443a5874a24d213bcc3d04ee569482743a5874a4f5222ac45500e606b467e445585260a641cf84551a81194e4528de51f8919060038f170af5118e181815b0531109e14c82910a0a139cb6e86c12a8e586a1a5cc950e6e0d2c37e95010d7e35d40c8c19112e6474c23091b886971cdc2cd86eb09cd0c5e14c87370b361bb42734067ab86050a02cc7531c71003688e9523255e00347f28167005a016409d930d00ce0c5c98a846f084e4c0c96a8ab5091e118c97840679fca4abc2378c8f26060d2c0338efe862f059c01692af00b204ec98683d525aa00347f28425260611e41a5931300cf1434033405982d6491c12491da801b00344608233008230cc039816702c2171c0bf802d00520434653818f1af9015e1468312801b059c02e915700be4b5402c816b19aa548c9238237005a30cc9578db502761e24986933700ae0c5418b800d0cea0ce231fce691cee4e4a316c53d128904b6026812c8c4b187c26084a48c2f02ac2a4461380c614ce2958f9d147a14f457e452b8a5614e4299860f967a2bda295ca3d0a562cf452046039a620fc22fdc33b0beb05144c7422da3b208b480c43238646301a2f4c53d20aa0e4ca8c45e3ace209641268eaa8bbf2a9c2ef4497892e13222efce7324263cfa2eec505286a4ec47f745db994215fa2dfd4c3018d06ce14881b30525164660a8fb885b30b6493944d78952135a1a9c3530c25163621787b08af7001c37444cf895a15ea0a8c151099d15e60398ae6896312e4258457383ae3602082cd0d0209016e039805a82f700c40bd44e9807e13a2110c3510441151e39088cd222d135608090ee85bf4f2416f44b58b8e4a3a1a4c59b0a8d03860f180e08197054c065424586923ffa0c3c4d51e7501ae125806a82b701cc0ad417785ca0cc2092c177048a13dc0924177830e12d41288176848b0df42b98251048a3f9a2b9cff9046e401227fcb8d0d1913e669e8859018d12d68aa911a88ff27d45e540bbab0a02ec06884ff15ba02ec58387350b1a070452281e508fe0f743f284b50a5225142b944b588fe16340e08a450af22bac57d853907f6494469886fe88ff16340e08a450af22b741c68acd29fe16340e08a4515ba0e3456681e515d613fc294854115f62c141fd817500e626fc969847f034204bc25a8761105e02cc33b8b01099a13e225acd9f01ea03cc55880c300da09fc578934b0aa235ea23fc4ff0b1a07045228add071a2b342948afb0a822c1403992d3137e2bac1fd80bb160e1dd43bc88150ec6204c25a8d9f08fe2bc4558843b04fe0ae22bcc0bb076e15e22c6c0bb0af3018c2bc44ff81762c1c57584bd0ae502ee05d8063148902ee01389bf0b1a2c2c2c886210176527498d84ff159916462c68b0b004e063c9698add07261cbc4df8ab11b6e12e4575458d831e2b7401389bf25a616342c88af1018616fc2a08afb160a122c1fd8aea8b7f2b742c88af1004e26fc2c6818f25a61cf42df94491562367c3ae88151b4a2cf458245bf95d62b742c88af1004e063c9698afb0a720fec580859f8ba610244974591804e26fc2c6818f25a61cf426096d52a222ac46cf875f0eee155c2948cd1159a0e9c05a83c08b1b009c4df84af0bf22bc22c5c62111a50b6634c82d881a301cc91d40bb95f6018c522853b15d6009c4df80d915e212cc06880d503ae02ec1fd92d309162c14abb8add07261cbc01389bf03c6188447c928f038e2b3435a8947131a05cc47e87750cee09cc46393b70f860d3c53a832f039115e65858a4500e62c1c56e8a5d137d15ce03989be8abf01b4077455d876e5904aed88b10d3215e203cc4bd00f11566029959681f750a407d83fe8a93181c64e4535a2a245b464192dc881f01cc207437180e60dc2161c29b2919009606081e70e6a5b1c16187dd0b861ea4012826c89d718443ae87650f5221b45d395290c89126605589ea88bb33f42a8939a842b) (ReplayFast.packedGroup 6 0x276c05585fd14e50bb6274936485bf012414c42ab8e6a030433642a781820f7c4a486550fb90a1e2c99280843b075c2628522837300ec7f64129946e0af44cd40dd87ce00f2025c07300960c1406e8128815b07a4133404b880e16bc2ba85050ae21dcc20b8d3100960da42da850503d21794452829104ce02b42ba85710b3608745cd82fb21f102b69d584a109622854919404b809602b4094c1e9025102b62aa8407009613242cd8571084e1a32025c2a7080e16bc2ba85050ae21dcc2da85b10b36001c14380dd05f60a647ee9425009602b41c093532196075c0dc868d00062fbc893808a815b0a9c06e82991a8613041488555080e16bc2d880ad1b220e5a153c4070382484206ec4070b6a037214ad3271e6109be33f8ef484db16d4067848083970ea414940cf876e02cc2b48567019e102c136826105320a447ee961b1caa55640e5426d84da1784186426d881602cc2b485670a12395414c82911fba586c11181cb8396051c4794205840a0edc14c82910a0a02ccb0d42058006081413082191b0e37841db8e54840b000c2f241f59e421b8485d4003804e000c26d40dd850e34c406340b599ba3e6c1cb4003816a0374a2f85050c92009c2e38737000e0d2432380030df63ebc14a40b5816a03761db8662816b0814a2f80070382009c6a188c1018e029c28286490b8e1cdc1a48647000607d4183834b0df61b049ed93970cf6121c05a89ed073a03740ce8eba840b59142da8407000e070432480271a8608bca468d47294e072e1db9096816b001c03981c10e72328c0e5855728be150426e80b5040a350c07688c12b8a4114176853109ee28fa05ac6f5016908164c0826f02ce05a452f80c7085a10cc42c8fa48397001c39c84c10c921544a2f81cb062e1bfc37786f68397174c2a8850500e6171c0e087390222509407693ab0392355c55786470b36000ca1a85a307f619ec70e8eb505220bc401d86132c3624bc4c291410536014c2c9884c81bb1ce430984b915ea14140e580dd0982100c2ab8cdd0a82354c7cd862481bb12e4577840901b9072e57a81cb098215442cf8aee8397517c94a8fa90a824e5c57b8403250e10f457740dd838228f405581e315de183c061861301ba10f42448817103e20f43b38da301ea2b241d7836d0b160f320e4c3a729fd02a60e58c19029a307c00b8099068202a46109585079a018c5488bd11b2e1f843e08073143a1f743d4820502321f943bd826d038e0722136c017015256141e68063152201cc50e80ab0c09072eac28b89183e02a4610872b002e018c5488bd1079a072c13693fd0c0a25045d4429780da5b02136c063152201cc0558a1c8397018c29e8a908153005c1d78bd1079a307c1368bf100c62a4400b809906862fdc3f2876500e628740378e34802f005ca648bd0802f005c60f8733052e1f8443f8c192ade19dc34886ab0b861f040318a9100e60d5c0e580a91842550c1db8372852f1ccc1e78073143a018c54881e317ee41541ed89dd052e3082136c07304da287200bc073002d0a5e6c3930084db12e45f84221815617a20e5c733143a41543f087c10152072c34981d10182030c19281190bce302a0e5d0550fc21f0439980a90442072c0b981751aaa2ea460d82d7073e309a110c733015241543f28a1d03ce0efc0d5814d183102a60548b88802f018c54883cf0676307c00b8fe30e6602a695f8153143a0f3c08c89dd01523084110943102ee0b5c2a342219842365c3ee87a90fca1dec0608203054e09cc110839f039108866108d970fca1dec1c181c9928e2ea2054c0c103ce0edc16c8ba9071a05ccb6387e50fba1dec3b287a90f9602a4605822104060a9c15582730e1a0a5c0e480a72a0214a4668422184424e1ca188b3104da0b7c16b8d3d0c464e3460d40a9818225ac054827304060a5c13680a70abd151e2938ba88a5f1c0c386864480b7010402d80868a3f05ac6c5421d843a551a275d2c71535108e350842f1cf105460a281511272020c490438784e60e1a1b9c2d70619004e328873d00c6009c463969f2892186c2a894c307fe10042b48011002657ac3da8451072e147c1b9818c814b027405284a687e3115414743ef88065b521e1c3d5088907a62f281dd02c2148413180732b6a077428281e92a8e0fba0f4c4c923e1077603981ac822f13246a040fba70e1c642ab40998132018c521409981322b2c57f80bb0d222be40c7958511d603ec19d8abf022e2c0c2979399169204bc584934b076e2ba42f284d12a4625446094117822e561405d8adb0e66063c04c88eb159601cc4de81e315f22cf458481838a7602ac4c6411781762be433b867d16120fc405d8af90cfa2c24ac280fb157e56fc19d818f013223ac5658aff0d222c0c26e9399025e4d2c1db8ae90bca1344a9185470aa2304a07dc0bb2b0a2b6c399818f013223ac5658aff0d222be403989bd03c60f6cade81170fca2c2433b87db07e207a4581409981322c2457f80bb0d222be4ac28adb2b7a0e4c19d8abf1692054c939817716061c7c2de818b126502661d78adb15fe02ec3488073137a078c16c8099157e0bbc078c677016502666c383e6812f287c4fb8343136d001604b800500e6277c0318a6303c6172419d80ab01323f8c0788c1d172e15245be83b701f63b2434094a481f702647f1807313be))))) (q (q (q (ReplayFast.packedGroup 6 0x9845fc417984be0a1c1668263180a0f3c12c825705a205cc0bc8a8917fe0ed42a1920f0a6e49a212fc3cf02a30d5c888414b850e0b341318c050e5e0f3c12c825705a2079c0a8831702960cec14982a107b5052e1e78151062e0a1c1668263180a096412b825f0d6a0b440f3911110f20efc0a58b8104ca524435a8431029a2fe2132c3cf02a20c5c14382cd04c6301412c82570d6a0b4443c80c317ce18aca6387cb24d222345cc854c8297086499c952d06622f9c139814b0a1505461e781512221098614382cd079e444443c814d04c22e02131c3cf03820c5c143911110f2098c13242d1871e0e3460281c115110a86139955c850f018c43c83cf222230744f583570b0a0a1c50583170542029ca128549141e0edc13282f50d1203b418942a1852621e41e79111183a27ac1509645141d05461ab83b502a10a861ab8585079e09cca6987cb0fba276c82a428783ca018c4ce4265876e0d5c186830b17ea32aa131c3cf0a9a0b3443c911104c22e04349944703ce0b0416382d71b0e0edc1ab825702e60e34b1b87e10fba15f43e087cb029a0c841b2879d04e618a4906426186a2161212fc2d7071a05ccac489550fa109661cf899910f1095e5ca82cd174109560f482688483548c138423fab0a0a3c11ec621000e231a109cb9517460cfc5b242058e32355a0fdc6d9050d04960fd81251886031c01382330a3a328c5988bce83f737b409241f99ed2442423e91048397530c00040ff9dae03fc767414180660ff209ec5e32afd04e62e585cf0175047ea148000819b05ec01e40478466000402381391ee5011e00095b502d62942018c03d049608cc7b985ef019a3a2c02594091e660c54193886b04263b8a014d4e70e5100568f69234800704343a9400180064d8c0004003ab0a00f403980030002005419d83c30047008c78b8682802b050400180010bca17e42e940038ca200f431c801500064a5c018803d1f8a00a41198fa9053643843f4878d0f5a0b4c0728f0904be1042018c003252e00547d48627005208cc14d803d21c209c43f4878d0f5a0b4c0008629050208cc03985c7018a0434000805f1f5201cc25a90490156329a00ac01502d64a5c01e8639294a00a6000803d0046026412c8f08802b00f494b921504ae000400186390536438400a9049117a1e343d682d107a249341468628802b438401e9297242a095c61e80030f121e841318147000201cc2e3813d0171000e94b8001000608cc94c858721c200541488299005209c413481fb23e6352c3c482e7062a1ecc8f0830d061630fc63092928053000c28f8000802b005400cd22f1f8900568709299000608cc94b828d22be0054000803d187a1e246608241227900560018001001f2164134400b87360a347e24003800200f478b857f0691000601e800b00024a5c328863901320934870400180161794abb8003069e000c0b58f0902d24124017927b00a6012c9de929b0676170c94c800b002a01cc2e3803d281244f44ad823f0b5a438405d884d2bc60a841608c11156e1b543688000800731242e1929900160054039803d1bbe4854007806d130e55dc9c3913d008e0a3c94d8003087220044028883047a02ec20f8ac30d3a1c5412a82a11549003e063800b002a52340308019001e312461d9409065a485403985c70062159c0148b6e8063031c0058015291a018400c800f189230eca04832d0b6a485403985c705d2160c0e58029817234542fd400b834a005401e958507e207a400a800b014e4eca005c233253243842c9803d1e1200c40fe8789266e00a4003927b00a600540398fa9023e0a348af8c37227a012c94d800b0d9e0eac567400ba5364a64146915f0bda08cc2c9803d1e1200c40fe878d10be1e243d0800700e618240fc82c5076e002a0fcc1f9040a0eac246411f84664a648708f0900524934148811f02830d5c90a411f8b2600f401881fd0f1e1f5c00a83d100964a6c36c839506b603e6282961a805300f494b8f0924f618e445a90e0802b49ec87083810466005494b845510ea3c240148167209100a694b803d0c7222aa00ac3810466438414d927b023e005490a826104ca44f478480510819005687083810ce60d2cab1803d067603e47848267028208643c4804b0f424a6c1318029002a4124a5e8889252629f414d915f26362204aea92868053012c03985c7251e00a2131c29b0502026c1c14029a53643848248889252601cc2e380290256110a07cc0730b8e0104131891d11c203e21c1d15f11024a1a005c28d22be17b4440827b250e002c1c190491112572c653929309ea063caee9294870701cc35b438186960e0c02083810c4229aa1c0d0e1070600f41c09215049202640f486388707438401e8381242a09241a5829b24f63c240188875252e4a642c9896103fa1e2499b8799227a16d4765816c870305ac784929924f600f4870859302f61e2c3a4858d252e0a6c1258789266e1e6489e969306e71cf49be434baac618021a4c639013105060bd811f8b264a6207cd547053601cc2e390e1227a08cc01e921504ce385c93d87990f364cdc3dc87890282412400a811f01f247844bb9292868312bca8a422182e60882192d0fb222a11a47b54317951226741668a7285d71f6442d8857095e370a142c2eb0d820a14062411f823e31f454b9358860f) (ReplayFast.packedGroup 6 0x13b45cf40f781a600940a98027067627cc031873d14e602ac077851d090a0444a91816700c629cc5dc8d570aa214e481540ef80aa009c4f9806314e602ac2608bb702920d043af87770e7a054c9a5812f027e50a40768bb9032a15441ae8539060206840b788ca81a7194419d862f12be17742b2859d0b36033c0598ad1004e00945dc84f90996187c252857b03ae034c19b815511de0492070c859084216ec9c340b380e602cc07080f71419038601280b301c203ba0a6c38b12c6052e199821f01f701cc2e3820c81c31ccc0318073095201540708a0f133a0e4c6cb81e50a7a1f7c43980fb0262282c30386e50a5a1c343508e2881f701cc2548a03095a069450540e180c60cec0a580e100c6054c254852905b6155ca6880fb0e321c6c2588859066a1294270821c829712a425d84af15122a04098c0072d9d03860318073095203841c9896324e631240c340e183ce1ccc19d805507ba1f943bd876501c103be03180730166009419d805501ea03dc1a18aed147219c46cb87e50ef61d9429e80e1815603840d380ef025e0a5a07bcc0700c62a2c2548a5d095e300c3068be8816712a40128739038202cc03981530aae14a42a080f501ee12ec2578c0317d24f141f785051f36152a07bc4a900aa1ccc1a18a39179212ec0558ae927fa4f1402583c1158d03d64d98343141902ce25480250166070439c833b00aa01cc4a58557141a267450385290a82281439981e514121334adf84dd0d0a0edc2ae8a0b13d60e3435c93fd0fa649b486c93cd18dd02ce0e087390952009405985570a5212ecb09833b00aa2a2405593fd0aba2e82059c4a90349009603989db0166009407a84a90e7212ec257944726aa1e5207ac025016603d40e085fc81eb03dc0c780f5004a02cc03989db0b8e3fbc19d8055060e1a14a23961327fa084c6c3814b055604c207bc3b7004903d601280b31fde14a407a83b90bf903d629c8004804b02cc9b580630bfa14f403989db01664dac07a81310182015403185fd1b2e1f943b2877b07263fbc19d802509520c1c52e95a301de511c0b7806d000e236439e8cad0375009603989db016603d409880c100aa018c2fe8d970fca1d941c981e71fde0cec07b806d0cea0094a234131a0ba2d0a07ac063016603d4a23807313b612ec05980f5288e01cc4ed813114ba2a2a098c0b300e60c1c09840f5847a3fba059cfef01662cac07a823d177d03d60598b2b183a01cc4ed80f526d6018c0a48a730c2e084a07ac06301662cac03989db01ea12a425d9511177d03d6039830714e6276c0a480b316562db41bf8fef067601545dd814d02a2074c06180f5176d05460ba8173177a2e542a083a3127903d606c862b00e6171c1db9547147632ac10d815e8167018c7f780b3177e01cc2e3868514e601cc4ed81491fde02cc5df800701822f045b6869306fe01549b5872b2daa2edc30c8151177a001433e853b09960c1c0ea80f5172a1d74365818b0f52205415494f504e610ec1c484e10d8502ce031807313b629cc0bc8b95073e02cc6dc936a82a31acc0ba815082f301541bf807313b62db45e086930e6218440a48a7302e6054435a8bc3076e01cc4ed861117821cc45b6869306fe01540a48a7302e6054435c831917790546060818105121eac18d889c81673fbc19d814b00e6171c34294a51532166c059413180e6276c7f785c70676015419f81310716018c5308393071a4dac5b28685288e052c1558d871621052e03985c707920a14a0a4131867e2494493873300e6276c0f38b8300aa0f746e087e5039a02f405f877b0eca03cc9a083b100c629840028131033d05260f181e714e5037e7b295fd086a1dfa067c055007902b606080c31671015603980552aee0154147823f015a018c06740ad8c425444817804b015a551c9db80df051a198a06fd45f0295033e0a48055019e0a3c28280df0c4208fc1a78c1d12c6520c2fc945f2dc610646118ab91ece121c1468da91d75052602a828f0c42231a06fc16b019f0154147823f019e4edc139827f01be05442bf849b02921604391414980aa08fc06781510afe0a3c9db827304fe037c24d935303ae171c0638149076a33dcaf84151851e0154025823f019e4d4c06a95472782147439183f502ce01046518bcf270e31240a5c5510831037e1478055019e188411f902f28be031c39180412c89033e02a828f047e1cf4a24873d28ca018c2da8ecb290617e420c88d701da05b2056c621205e50d402580ce80ab171cac2828f222230740a881790a9a1cc40a580ad16da0dfc4f9926900c60c5c9b18bbb0ce6053406f83b700aa2474134804b02bd037e5ca817303c62f0c4b186b50cfa14ec5cc8679112e037c0d54055876e09541368055062509561db870719550546ac28150815b5614147911104324afc1a680ac82f3052cac28bbe82970f3c43c9111050e079c166825904ae0b441318c0504be052c3e587dd11161614a23414b84be0a1c16683cf222221e40bc814b04ca416c15782548297171c43c83cf22220a1c166814b04be05e412c825705a2098c602826104cb54b4a2342618d6a09cc14694d306ce2a2416b84c3061505e61e7828704b2095c1668263180a1ad4168887902f20dac139946717ce030c1e7828704b2095c16682d104c630140bc81e70e5e0f6c3f283bf0356)) (q (ReplayFast.packedGroup 6 0xcec028829d27fe2c342d580bb1c9a26aa01bc1a500b500d601e81a525f6184c12582351e62235c8a8403183960064071910880331944018801928ae000200cc031007a06dc00c8035006e194401383f9007e092c076907308c2012c83080cf1a8614348368929191e571451f403f87f200c401a8037004e3a2c27e81f4806300640188650803300dc7f9811f07f200fc1b98018807f00dc7f9811f004e13f4b234035834a00d201bc1a5006e00d601a81b706e100de3288037007e4424018c015006100fe01b803d2212009c0db8d43051a45b432881a500964c0c4358789019a1e8421d8cbd058614d201bc38b006e0a340db80271a8604bc32881a5298600fc063948d0c4252f498d403fa98600042308651009600fc2c9803d025e2a1429481a5001618bc19d80cd22de3ccc96f85ed049605ec06786ad01761e24281850d0e561aa441292f710fa13b426c88730d621b8a066c651298600040138d43133e141406681f50852571495840cd8bf24eaa01fc0271a8604bc5428651213e07bc2f6804b2986442c00080af013600fc067850d019a440a067c5f92769033632d84f707d2012c61985030a2a288c41487ef0ac60ff42d18e591ffa0e5a01fd10b000213dc0978a85034a031c2d485030a1a1e9488140378ca2002423d8031a8be000200ac651002a002401b803f006211ec5a590728063005401a8373006100fe00383f9006a0dcc004803f08f641c478b93a0807f0054004847908f641cc97d93a502760e6497a4037809630b4004401580120054328804b185900560d2865102d20fe401a83730012031c320803708f64e944528abb002a14347c38c8e806f0dcc1fc8035018e3c5c004847b20e100d60138651000e033c28281c52b6a00dc000804b001211ec9d283fb114a30ac2288d5f08a6187cb5692f50a06010c3d2841a8017170c328400980123f44005804b0ca100260048e6f006a3da42cc83f9007e04145c38fcd019a1e443f8814108524e944528fb5181216cc7fe85050a95033601a8f690b320332082c0091cde002c7b4803507f213dc7ab83031f32031c0b788591f6900fe33b800b1f9e18bc01a83f9006e3da47d081fb007e17ac2f684f113023ef47bd88231f95002633b800b004e00d47b4859907f200dc0b58009000e059c28e8ca31eae04146768f69006a0fe427b8c39022a3f246de8fc4807f08040fd878f0ac2229a005c10b1f32002c119803f0531042e085811706760022085c10b03d239ba085cf690016045c08581511ead042e01a8f6907f220ec7e493a507322292005c175022e3f440af80351ed20fe401b8fcf0016080436c878f0fae11847de810b01ba0f3c1ca835b1451002e0ba815f006a0fe47d0810b01ba002c1494175822e05ac2f280099f323da47e68d710011045e08b8c951f31045e01a83f9114a4e9408b81e91f9a3da412881671eae04ec7e486691c01045e01a83f90096045a0b7c4290ab1057e01e829b006a3da42cc83f9006e4d8c7da815f046607f43c493370f323ddc02a8fb5006a0fe421494cd08a9057e01a83f900aa179422a4151800e3f4401a83f91bc23f3ca0b8fc9130225ec3038016807f00d47b483f9114a3f141818f5702760e647e44009806a3f442ca803f18aa094466287890f1e3ed4431815110b23ddc00484e11f2105467e8803507f23f244c08c68822f4d440674035822e3da47e881511f9a00d40674151a8be3ea201ac047023e3d5c62280350f221dc464f8fc902a21384afc8f9082a3170c023811f1eae31143c48fa9006a1e443b88597193e3f240f584f51f962c5c7de8fcf07da17ac0a8952303ed054642c8f7709c2169ca768f90822f34c47d4410587f22292078d61300e6282c05583cf031e01540788117071a438c5d082d9004a25240608104822f03c4b098073141602ac02a8db71b8204165a080c3020a2f9a078d61318060f3c05981e500aa0b3c3f0887f00e6282c05580a917f214e434892632b7a1a9c5d080f1180904160398a0b0156584c02a80a90a724ff4a958ba081ef1ad45cc40f583ce030432c83dc81ab05dc6b5401d82aa009406a8e6b06764d2c670816f025e054c3fe807300aa007405d89b315a228e4571873301ea1574563852b26e503d651c8ad100aa19c410a8aec803b055406a80f5004a4d2c0a38e6b067633840a987fd024a179414d801d1d2e2f841118551030a2fbc53340f580e6049405989f309762efa06ac15500e6009403681c501aa088c25a810500c601cc09280f517822b444f98bbf176e0524a2e40f580e60494012833b00aa02cc07a961303ce054463f80f7071a0f743f28765278e4802082c15500e6071401280d5044612d49f788d7024a179419d805501b218ac0318c2509a205bc38084a50aaa15440828bcb065e06245ac886f061603d4b098539071617c206ac12502aa01cc012833b270e1c9415b80d507ea230406c81170565055619d80250432049413381e9257d0496031802502a6034c003862f12be009c19d8b732b3224346be852081ef2b1c1a18ba281a703dc069802500aa018c0a88125269650a4076939082a328e41a18a8a824b009c07a84a900da015471a875f0eee02ac19d9523098204440a984850a3a071439e80631aae15440b3835d0cae113c78d81250a6614e41a18bf2824b3f4c7ad8cd11f5a) (q (ReplayFast.packedGroup 6 0x2e611185790126154401e83cb1da210cc2f2940d0c52190475a40939db63b3c236803b8aa200f2015c579051a088ca6182f7060a0c0c1d580f101fe00ac29984771e0e3ad4a46850528ce4eac70e824b05e100ae2bc8223298603fc015803b09d63aeca46829b28ce503402a8505021228d49d58e1d197a092c791403b8af2530c11180ff0056015401680b901ce00ec9db862901be0d3cb70403b8af2530c01680b901ce18bc05d803b044617e439e809301be042451a85050bda4eac70e86ad036319f413240e7837a519c11e40b980161794961402d852e12ac25c85f9036100aea618c33044619ec016809b017200ac11a8ff71d1e4024826902303d64d94236824b0bda0fa432e878920de02ec3c380550b8a37fc073907e846b14cc23b8e8504963fb207fc2a501fe420474982351ff50a96989911d1e8e08d6125853281ff530c6e580ff222a480c79f824b054903fea6182230a66490409e94c308be11ac07f8eab1e4e08d42828ebf0f5e4eaa07fc24b2212387486280e7089a25fa078c191012203fc07891db2352474c80d90b70a66267c09e80e71c7903c619580f1202e11dc807432ba35611dc8ea40f181e246948ba897f211a039c7f840f18a6611dc9b4808122e25b8418a80f080e701cc2fb40dd80e60372011c07300450b7e03982de825301cc094410580e6284a062c10501890c9e0398a14812f01cc04b432180e62b3a18fc073092d0c6e082895c825b0414096403980e600e218bc073077908c60398230809301cc024411180e60442183c07306550c0608285c085eb04142fa411d820a047216dc10512310b660398c1085ab041450b42d380e629e2168c07307490b3e0398bb2858701cc1b642b7820a4a3a159c07309350abe0398a10855701cc95642a980e61232153c10527d10a860398b12853b041449b418780e6061a14bc07320f10a560398506851f01cc269428980e6107a121c10504850a1e0828988850b01cc718426d820a2e6a132c0730ad9098e039898a84c301cca53425f80e631ea12cc073111d095e03991b4847f01cc682423d80e60f9a11bc07313b9088e0398d42843f0414486421d80e6509210dc073182d02e603980b881b701cc06d421580e62712109c0731355083603989ac840301cc4ca41fb80e626c20fcc07313dd07de03989e883af01cc4d741d5820a160a0e6c073139d072e0398996838b01cc4e141bb80e627520dbc073138d06c603989b4835f01cc50c41ad80e628120d5c07313e5069e0398a0e834301cc501419f80e627220cac0731441061603989f6830301cc4fe417b80e627320bcc07313a505de03989c082eb01cc4f3417380e628ba0b7c0731335058603989a482bf01cc4ce415180e628aa0a4c073145904ee03989d0826301cc4fc412f80e627fa08fc0731351045e0398a26822b01cc500410b80e627ea082c0730b8d03e60d8850f035d03c632e904b1b9903be31a84e481db45f4854824f1d9d03aeb2a8b32801f0f5400740e380960c42013c0270069034e3288098819f01cc27e40b18162012c1d040b1816215441db8544811f5a7c04740cd82b603aa058c3b70dfe59fc025902e80b7002c02d80272aee0d3c00a80ee80b70d3c02d40ada85223d202dc05b007f054c01f405b8016009c1e780d3002a5b04076942900a3154447a403f802a1ff2013c02705aa0144507803f014e58fc0558a8c807f0b54603803f079e049402a8027141e079c16787e50eca06942548007127603ca028c0072b325a7c01f872f00a2231c5c8860b00b60e2c03181a5095200fc1e78125004e01544ce82a7149d016e00395992d3e2e44b6a8051007e1cbc1e78125004e01541ec87dd0f52016cb1f8293133a293c540827312d5016e00388c70c365664b4f8b91034a5b54028803f0e5e12a401380a72756016c1da899d1b6e293a02dc0552986145a028c055007e365c3ee87cb034a12a400395992d3e0f3c0928027118e2e443058051014e0a64149839f04e6534c24c405180aa233c6cb87dd0f521f940f283930e5e14f42f4862d27fa07344e48a0913d60e1c154403f85aa56a401f8a73004e27cc0558bc30a7a001c02a81a52d3e5664254805107160e7c5ca81732daa2e440568c5880a3001c01f8027078e529201fc2d5076a0a44b1f83570baa254a01bc063029100d60318a892b0a03c45df4031a02a001200cc03524a600640184035a4ea530c01a840107fe0c7c9358b1711b500d6938847d1f4500c693a92650062135c932846d24a500c602a9196803349d423b855124e1005600a80192b6a194200cc01500160f9439e802700324f1430f813100965ab40e28557008214146c183ef2d1a30ac5fd857b08a604940588541097208dc78180968033009c0d6800b0e7a0d74239809f08a2376c8ce856709cd005626095230e7a00640088041002a0d7200cc4c12a46058439e8063004e35f41ae809f002b1144b0485050c9d002e00586510e3a3124b4a800b0ca200541488019172203e200cc00b052209fc0d28027007a0004abb836c802b000400a8bfa8017006400581f90016069400a80470c26002c004801925f611a496c800b06e648ba005c0190716069400580270c5e0a3401e81cb07f200c42cc803508ee45ac01b8295179a05ec3c4878d266e1eb402a8429257a18a478b80c7229a) (ReplayFast.packedGroup 6 0x17e44688ad2820b03c405c8117020100e605c810101e2008c01c82911fba0bec09385a1020a1b1436481d4820f066441940b98bca018c0788fdd0532098401180f10096141402a80b90072041c30f8649001600b40b585d30c29041e02580f105220a64b0d810706220dec99083690c9605f205cd097281100e60788720804703c414c94c30252023c05c82bd01e20b1404c873f0072346407c80550046047c4ab4129811e02e415e82c5002a026208fc08f01720af407882c5013200e408f8d19018e4844115411f811e02e415e82c5013200e4acc969f01e2575c08bc2911fba0416b1688c68073023c05c82bd01e20b1404c8117023e0a440258105061a0c4c0938038823f50e429f8332822f03c41488fdd0a0a0a2a05cc0f127be02e4078823d009638cc082c71d0a0a031ca04948d28725a7205cc0b901e204149ef81fa820b15fc0788fdd1ace0f4ca4782272b6102e604783cf05760e1411e408f820202e407893db05223f7414c808f28ae041408882c31d69023e39e969f0afe231c0478ae50cce54d4111410987a629c2082d48d00c6088c14c4101ab0a08f205cc21301e24f6c11e85f91552030c39e8055017204040e0831901fe4c9455682c30915040607893db01f203c49ed823d0e7a084c02a80b900c64c9407f85f91552030c55280bb02022a8c13282c309162e3c5568941154104060f389a281e30e2c08280bb01e2045c0c781010426078c1d583b7154a03e439993250c26263433e811882030eac07881170212040416083b705b1045e08283ab076a03fa078c3ab020a0e7c0784109820a040416280992aee078c0c780bb0e560b041c58613052a06c44c64101820a0ed41d580ff03f6079405d8733076e03e41cf80f1071604043ee888d2c6e03dc04b410181761f2c0808d990d1e1a4c16b94c1041904161d58259076a0e7c1db810502120b1c52682d9163e17e459680c3022e12cc02a411783c60154055894700de23fa084c105076e0e7c1da838b039606dc0dd821502f20d0c82a87df10e603dc08c4105876e0e7c1da838b05760af416c812903ee04bc39582630d22040444680f704ad040635a83c50f96059414f94d281ff28c451b82c1040103e656f8ab3058205da078cac515460b040eb40df81be0262073c04b061d037e10082cd146d035e82a81ca817312a4259937d26aa2aa204dc09b0c7e11d4788406984465232003c00702ce4cec0b4815d018e02e406b857b0c8201a48fc82b6817325840038167267605a406385b5027e051c473865319c102be66e82d519c1026e31f846f2725025605783e502e602bcabb81490136221c0ba80950d260d640bb85cd212502be04d8887107205d404a8173034e045439980af029202e40d281770ba2389205cc4c1035e52c408b40af8d4a045204dc175012a05cc1c587e707560454b1b81e500c6047a04ac173067e0eac08a4093a1be02ba045c2ad0d8d0226044801b0632568405893db052210fc045967f125a154411e835e8117006c18c8291087e4f6c04495a101620d3c0458307039215441af408b8096070400d83190e72088c10e80891fba0a44049857f0af21a2404a86fd038614a42a880f90115025634586eb0d7a128c18040939a721ca436094e7031a0ab41cb4089838215e411187390096006c1a682911fba09ac12a82dd2c161b0417040778a3213a40dc4071896212b40d04017802e12dc25d81ac80370ed400d402b837a0c9c000401b86ae530c03885e500e201dc00d80890aa200aa044c579001601542828e59005a092c30a81f50af64eaa03bc09b00e301c414680890c52006c03b802d0056154400583ab0479022601594c300e2154422a40778af2006c09e802b298602042368551249501c602a801b8af2006c03b80712a1a0cec5438a3903c60e7c1d583b7158e2b441108aec80e3006c04480770606530c0158579012a01c49dc932b062a0c1404984d4812b15441e54071860a024c8d48ecf00e24482049cc8f06c6405423083992022267c8de4077a98600ac2bc809b01ce026c00d808900963af4181810103fa1e443ab87890f6600ac2bc8223012602541b180b900ee3b3c4cf8edc80ef448c03b409580963af408081fd0f221fc446480951d9d026e11195c4812b07648d540938096406c8078461191e404406f9014811300ac2bc83031fd2024ca2b90a9011215441fb408980960222049c57906063fa4a6183f321520c14044c0932171006e00d8089060a42e2044c30300363fa42bc8089012a041485483f3012725fc0784089803642dc044809b215a515c23090a8811315e400d822300560a3484e83031fd2022485b81052152024c27d80dfadd23262049d0a907d219dc74c80df211642dc2c785ed03de3fa4858865b01261eec3c182091b9a03c617b90a2812742a474c87f10282118485583f704fa42b2044c5c3216e17b4294833b040652343b696e104ba0a6c85183150f3e37343ed87bb0f6e20ac3d1888104f609e4856955b011216a4511850d2161006ea618223060615e40158305051a024ca308363202a3af4129822d00360bb43c487b301be02e4073c5511da1037e1228eb509ee44b205cc2f72dc20c542a8803d08da403c8d5899f1b9a45c2049c2230af23af4049823905da1e243d980b925e652fc040900f23561db4b708d3f22e1)))) (q (q (ReplayFast.packedGroup 6 0x13c8c580491db6406c8d48e3d05c610cc8eb803d216e20ec8e685d3063e12542aa8870809f406c0248edb231642dc1278069009e475c13888bd10ea1e3c8d987c91e2e4cac18a8345079e0072029c0491db646a45bc821d0029013e0248edb0096476cacb804f00a657148d94069a16e3b6c89589830476012c75e405b9a220bdc8bb4049809207745bc4049ab6a00fc0b5918b2b86085c12080ba807f56d42024033800e07a200ac7910fe2406c44f963909da1d4c8e64013a03646a485b8599006601b40fe899f2ce6012c8ed400d851e033c0d98d330121002e80a8e8d04963fd2003c007007e002ca2f835c8017003400585f900250036b4f9599000e00fc00a800d07c1002e01f800b000e3d0ca2f80152b325a7c07f800d9722008a005c007007e0034450855100150036005945f007e001c006855101b50036006800b007e001c00a825b0c2601242a8832480930054006825b0c2634c4a008127000e50a498b856b001618bc0ff878b0e920124429855125990126a2f856b1a62049c0039429262e003412d9401002a012401f862f08d222d495c86a1017501260938007002a01242d28591017501260ff878b0e92001c31780c90856175c2118fba801b001c01f8127010a517c0068969000e04a4755400d807e001c0938085002a517c7928d3101761a8473c800d08d23ca2005c01500161cf409380dd020d002e0058007007e049c8f280c709ae0f94092403f824e016c051803f10b2028c02480690af5028eb6a804880b70124b6a805b00d31304024405b802a01246518505024e187c003873d015e155c0b180b528be337470081e10892144c89f8329025901260038a54807f517c0634007802a044401f8463000e012401f864b0c92515c025801b05220c44031834f02c6154410e82230ae603340f0805b04fe097c2498190800f17e4024803f0a0a5a540348c4917220a44b0d800700960c441bc806302c6088c12f4069803600fa024c03f0036018c024865100d23754463406980c601a4abb80b1002a028c05b80b905e6016c7678edb0dba11840fa85511e4502e6051813d0186236c126808108c23b4a05bc0a3007e018c0349577067602c405c813d016e030e75184611d3d02de058803f067655dc0348063014602e4740815b05da4dc405b40b9802a02ec338828505e6291c56f84b900b638d4a3f8bf6816f18bc09e860911b617ac1268ed2814700fc19d9577069e01a403180b7014602c400a80c3007e55dc0ad806900c601dc05b8e8105da1e443b8833b069e028c07e845b25564bb40ce845701724c3a07ec0b101fa116c95581332e36481c17d931481fb0054061c2530ce2184c21a8437254e02e62a8800a814702c400a88db04a621d405d8671050a0bcc21b805b01861b6405c8a37014628ca061c0b1014e005456f80fd2daa030c57940b98e561b641c98ab70d261a9c442883706e902de01f8063044601a400d834f2aee02c405b857f00c601a4abb80b1002a19c4179805b07e502de00a932b045243cca2494d712c501a601f801b069e55dc05880150e7a018cb6a8223083a51241148eb329860ecc55c405b802a3074011403f802a02e44b09427007e530c0638069002a02e44b094c3018e3c5ca13803f016e1944ac084a90446016c114403f802a00fc65085be817302c46d994690baa015c3108d47028a098205bc0b1002a008c31080b70baa36cc98d40b7802a008c3108d47027e02dc05c413f802a008c3108d4704c2005401194bd00ae51a2094c31d1cc503fe8c58f7d08d2460200ac357002a0eb2028c05101fe00540f44051825203fc8be921b2192093490e863700a2194404c8055001e1152028c1dd00a104a6a9180ff9df603fc776813f1cce04a42348ef108fa3bdc58b826e827f03fca618eec825303fc2008eec81a709c44c980d281ff09d477d40dd82a602bc0b640db91b627d422c846725d903565768a3914ba2b42057c16900c102b66a88ec308a501860318147027e057405685510aa603fc09480af0be615bc2b385771a1a193434d80d500e237942888ce108962fd406d83e501ba018413440d58ade17cc153844710b20352094c96128520d7207fc0ad0aa2258409f8147285214140578fc4815b03fc05689612852059c03183e5025200940028173073e0594282896102ba04fc0a390c10526206c0a0417392c20a62094c2990a0a057409f814705fa0e7c1b0943129821c6439281410bca04a48a58bc6828323ec4b740ff92c20a640a080ff2852059c184805504e2264c3218613261105962ff95b9051105064b0942902ce11744b0942906ba09f445240ff92c2057409f81472852059c07f94170ae215a4240845d09be0a1c28d88a081ff138409f80ff298202b41f28024815b258405641299ad2238c7358c24824f05ac00a411f89ae579208bc5391289032612880c88073338c01c4107a6fa313207bc39101ed04161e780b28203165453f40dd8016037207fc725040900360068f4680cb019401140f98726131a064c589019103c66728ecc80eb093c03a40b9828a0b6a038c32700e200d2050c0a119a9023e315960a80731c8486b402380460d3c05c810100721874463403981e202e408081071a325a7c047822b0afe0e1407c82c1007204144eb8c2701fe2b6404780b902020e1416086510952) (q (ReplayFast.packedGroup 6 0x219c07986070a7a23dc031805a81e701ac054801102a2045411f80f308fa23da061c01100da14dc5dc40a9896e12ec0d540858aa23c34a2f81251e7901ae008806b015200d40b380c902a201bc06181250e5619f497788051106566c0424167897203220afcc290aa22f2a0a8c15100222b7a0a8c1fb01322b4425e812500a6184c30394da8143018c0af409d813a02820a6c69129d102b67488f0f09ee3d1200ac00d07c1004600a8551076e1bfc00880892c8900461db87390dfa1af4a7f80ad127e00441db83191f5e2402056c3b706320edc39c9501015a05446ba814c82a32404056c3b70dfe1a2c39c86fd2a0259fc05681c105320a0435d821d04c20c2ca21849f2a5d053600a82b900e102b61db86ff01120a62008c739002a548ca148d310ad61004301807101ba52f466c8011015a129a08ec5d102c1024e4508163091e117402a402b98a20a8200ac3b70382005404982df0055024e1db87390df21af459e843f077500ae1db8739002a1be40e08fc5043a02bc1888313069e510a00ac1f1167a0704344802b029a3f1410e84e31f8a024c0e082230dd61ce44d3804b023a005466580012c421154b4582b4829b0edc0e082de827f4c6c0f987252955047e0008639234e01d631d80748237012c22a403186760f94b6084e1006104162ec93ea81ff003458d40f58aa2177a05fc06d027e17440a840bd832a02a45ea8b69181901b608f8bc300da04140b380350e6a018c0d38055180e00941a18aed003a2d140a680f480db03fc036811f1786069c01a88bb0fc221fc39a8bfd2952301a036c11f1786069c01a88bb0fca1d943f087c1106a059c39a8063151a259402a80af06fa133c0558e3517fa00bc6cf894900da074405e80bf01ba046c5c24167806a301c0b385cd06ae2bb20b3c05501fe047c5e181a7006a0cec45d87e310d2018c5468b6911aa14bc5f58b4528ce09cc13f8c6f1749046eac386952a86169c1238a6d03da046c280411f806a532457683e5180e1734560874100c62a340d380550156047c1f14165801a06420b1c00d12990576a338070807b00340018049007a00d431a846d234d047e00d8f8a809300f408f80ef28be3b440248c0902d905663038002823b05640ae86eb0de202bc3458689023a4d2c0e1826c82b305740ac811d2d75058609c809882bb1504015c43f2c31001e003802a80e7001c03940eb800e03aa01ac0070069056e00383268153001c0544099800e02620a8c007064505260038320828f001c9fc4145800e0c5a0a0c007046104fe0038c2e8277001c1694133800e0b42096c007059d04a60038de0824f001c0c44125800e2d62086c0070555041e00382a881ff001c0c340fd800e0f32068c00701a103be00396d681bf001c11b40db800e086a069c00703f1033e0038bb0819b001c59940c9800e0602063c00702c1030e0038bdc8183001c5ae40b9800e054205bc007029102d6003813a8163001c59240a3800e295a048c007163102360038b92810b001c5eb4071800e06f2035c00717bd01a60038b5e8077001c5ad400d8006003401d800d28be530c03485870aa215aca918f6306ee00f47c08e650c6603bc26b82ea807711d401d4069a8be0034272803a801b517ca618d3100d63e24238803d08ca3e0c5128f8118e611fc7b18069002605ac7328377085e00347a584f5041d01ae23e90b323a234c4034801300d6003480b406b88fa11d401e886b0f12001c3a296e7144a46bc0de8483082605ac76b4013aa46264c138806b0006004ca618f8a8027004c2a8861323a101ae003899304e2026403a803d29861544042800300e21a840354071800e01c44c98271013201d401e80850aa2530c006808d1efa3e240ef8f4a811b001c4c98271013201d401e855108fa15ac220408584e2264c2a8861323a901d631a800280e3001c038803d216a000c31a80d3006a00fc9a3800f013101c6a6185511ec642cc23e800280d73df423e918680d33e3c23e91d480c3030405e8d60809f013c02dc00700b629ec163816080b70b2c164816e809f001c06f4017800e005a024c96100924cec5bc404980920a6418180608093014c02a933b0096269c024815b088901266198e5900b601242358471009d01260248433084a3c6202dc00120e211dc15f8f2c80a7001c2f2404f9e2201ac94140499e1a01ac93f4015800e01c2006d4290019004e23a803c801b00344d38b78801b25844a640038006012476d4003800650a45bc800d00da04f4001815b134e09c430991d2801b003400190b7002646a40258b7923b6056c4d3918b23a6093c2788c8e80274cec001400d801a46a4a148002801b01b41fc84331c7a00f45bc800307f2154400681908007012476d80032352004c8eb80151c7a10cc2d9803d09020a8c2a88190802b004c8eb90b70006012c8ed91a9133e406a009c0032352406c0248edb05c643dc00990b70bc6014c00a818f021a329a001c049216e517c09e823b23ae406c76d802f03fe000c3c487910f1600f43a287570e92326c2b591b28007406c2a891d329863e340cd829928be000c02784f5060a476a027c049027a42dc11d800300b6406a001c069009e406c0248edb231642dc127808523ae08ec21b803d298615447c691d300ea02340cd91cd23b6000c78e4085800e01242ad8069800e) (ReplayFast.packedGroup 6 0x440168023006a005417c82fb007a06fc021c015297e3d54082900f02e2469a01ac2fb18660be419d801500a6040cac093b90afe02641aa8139003e028405d822d00f22642016c3570021009e00a82f4802f012c0554011815e00041898299052200442ea4007809602ac000c0af05fe001c00d80010013015401a80030022016a000c0150012009c016805307560004013802d002e1544024800707f60a340214049802a000c23b908d1032059200bc027000e00b41da80150092088c10e8017043204a45e74017802a01340a04001804e00b402980010aa2005c2708aae802f001c00085510952015c61980a7002e010e0ae83ab01bd005e00a807703fa1e443b887890f42000c80791591d9e35bc8d28137026a26440cb8193021e01840e94001873e001c02b8027002a000400b8043009b00549a540438d3e4ad48224031865e087a016c0150b4209c404c8031005a005467a84552b0218dc23b85512bfd00c600a82710132047c2a8861300f900b678b932b0b720ba424f4027802a099c029801504ce001ca5e80570562008c0188e74800f0bdc0034021823a0342003c015000e002611980531325001e003800900aa323c0df80fe801300540138c33009a0fec02f843508660024038835d02be124c2488053024623ec01040098012106c0728990804f03d40214007800e015402c80fe800f00540268007004e00042a8835d0126124c029812304ce0a4c9ab8020804f0054016802706de01a202fc04900b315440b1404381364e4a015ca870132018c00880d4802b02bc0b5801480430a641cf8068802b548c01983e500c6008429283710056010c02c807105320e7c5908011002a551c02e822f171a159427f8bce802b008c00a404380be4d8c0ed84208057010c01080330176018c1b883e509a201642a8816300aa04740af402180c60f94019802b081e4f8c007826900fe016403880650042053c03580d915aa410a032c07f011e031405282928057003c03183e5002200cc0a9936700560164032802105ce110c5b5866080cb01c40078083018a0a7404f84a700ca4b2a02cc45500b101ae16e829280d30a4cafd835c802b0a4cafd801480b3015492c8055006a06a405980a880530a4c33385a1061e12fc337849f065e00a2023c233003e092416382c92c7e0a641cf964500e5010e042805d0466021c0218b2102d601a4ac2803f008e014c035815300b203a4124824d042203f2035c08500ba08cc043804302d60044034822f25c215942b88cd50d1a0ce2034c293008f08cc019849c8077291c04c86130976251201bc0c7006e2cd408c8037019a004459b872d036e19f459585cb097a03ac06485370dbe1c2c3868e08806f00dc0318068806f0464035867d007601ec01b8079217e221c03187e701ad00de035867d079e011c056819f00aa00dc031835705de01b43498b1080f70cfc08c806b00760f3c0488025038a018c2e58a490e6a0fac1c9807a81230cec08c806b0cfa00ec1e7806300da0b340998055012221f443980f70dce08544a081cc812300ec08c806b0cfa237c0bd407b8cfa1f843ef887f10e61a8c3858b9880db01b40e580911b2d01b602380ad00f6073c036407b8cfa00ec39a87e10fc621fc4348091149e172c25e807a81231f7c4398047015a03dc036c0c305ca055c07d406b802200ec1e78047015a041c0dd806306ae079c52d806d097a01e419f8b1d016e520408b87e480d3004401d817914b229745b0403b80760044034403b808e02b4035809106a2037403180a3018202c401d81188163011c056807f0d9e018c051839300d6024439780b503ce0f3c07d80c3023205240c1406b818204645c78063014500ee6cb87df10e602d40f3806b01ee2e3c01d80b112820242064c89510d2224c43f85cb097a18f2061c0c3042a02c40088b29018e297458f40c7808e532405640c380c6292a05bc38b008e02b41c6814b1651011e1199585008d02ae0578312810b00cc2bf404780c6004405b801f015a008c023808500d1011e05680c30b9e02dc25e806f0022007c01180030c0e296c05587470686011a061c011016e007c01a8063168a29745274085800600340518d97072602ac29e87e5273a12a4a2d846d01fe10548c6801b010902de01180b5002205640dd40ad80222acc04c802302b102860b080531db10216001846d01d901d614d95fa80e7031c06980b71ac60322035cd970fca1f6c3bd83930a761acc0da81a309de1c2202dc60700d9014616382cd0131011e0bc8a5916c201bc023402780a212a4024802700ea242c008806d004e036c157867d2992055403996bf040e0794050405180aa12a4485815a808f12ec028401f82a20044035804700c6016c0378115030a05bc29d8053025e19f409888df110a21f441b87db10e6007c07b810b03ee062c0e389410bb5016e008806d1772018c5398055035601ac0a88bc10152181c6dc8ef916562eec433801d10fe0532028c6070a9d011e028804707f20494029811102bd0146028805302a205a44c94051824a014c748804707f2018c02880ad09e613b479e8f370aa25ae428681f480a30494029806b002206145dc8a7717aa12f479785510a7a3cf2023c151008e05ac0288053024a548c8738249234d011e03581510152011c04280c30b9e10e440388030ece))) (q (ReplayFast.packedGroup 5 0x9a400981210b420c4c1cf830f005219bc01b401386ae0024009827100ce01ca009c271002601ce0078000806f00dc173807280470a6c0114037811600da00ec01d006d000600090fc80f300041f94077800259b2039c29b05b901c614d80ca80db00047fa406b8002372201cc001007101a695f803680cb551c01b4061800243ca02fcc1d006d016e0008d0280b30004730404d80023d4a024c0012825011e00090b4807b000468e403b8002430a01ac00121a100b615680368057000488c402780023a6200dc001214900560008ea8801b00047fc400b8002446a001c0010db22d5a000c00d005a02bc000800d06160e2c00a800b003652f44c98099076e0ed41d5801f0e6a009c053828d044600ac01b80230006051c08684bd1b6d00ae0058001027d009e005800d00020c2c1db8d31076a0e7c00a8993052609cc159816d24223a2422e401b801a0004013400d8002118c006801b01c600aa006c00b001a008c60e846306760d3c1aa814500760c1464a8291011209cc03180348077002c00f80510c2600049e78311009e0edc04a81e5021a03e2015c00d08c6000400a813d00360a6418895a11e0e11b423b803b1ee5006e006801b07560a4c1398046801b000c0158001002a02bc00682990622530c025803d010211dc01dc55109d5003601580030016006c0068053002a0ddc23d80808057002c1aa801f0006026419d800108c600ec14c8311011219dc08688bb0fc221fc00580bb06aa026419d90bf005500ee0058355003e000c04c833b07160edc1da8b63021a1f94303803a8087007c027805105920e340694035803e04b40278d63028900b600080af01cd009e057830e801702bc1ab80150002050c1874001ab0a0004a61800b05fe0a62005c00b0531005ea2f85510079002e005801f0002517c16b801507160bdc4c980130132034402882430e6a0e7c1db8177040205140f28d990f961f7444683db01ee025a005c0012986002a008cee505b9002e14c800128be00541a340078a4e033a000c0070466014c0008011000e005c1a7800b183a1a7a005c015000e020400080f1002e04f417d85d90db20be461982ed0f1e218c0808233001600d4125824d1e6d005e00a80171325001e01380ef000e009e02480110002009c1a7806305320a4460e802d055a088c34b402d8092009c1aa82fb002a0d3c05782770f124cdc008829b183a1a7c01680fd006b0bec05780350085009e0008011015e0c4c335804d00b2009c14c8c1d043a5aba02cc313044a0a64148828306361752026c0151b6646dc158944b0baa0a62024c015294900b6800895918ca3a32008c02d00a6) (q (ReplayFast.packedGroup 4 0x82000c009000a014c0238001000a058408e8139017201bc029857f0212009a000c003000a0c2417f83ab060a006c000801d004a01c4b604001800a0eac00f8003060a014c00d804702c204e408e857f13260cf401f805d011a038400040038012001c231800b0532530c0058311000e0014029834f001e008c02f869f001a00e419d806100b6013403693b90aa215fc03286ff000605841aa80bc801f003414c800500a6530c03c400d82d6001a005c0070676001402982f7076a0edc1d5801f02d6003c01180d1004204b4027800d0076002c00a802b0cfa1b5c82a802f02261f943ee877b0f961f1c09b8cd129a635943b4400f800a014c03c80472986005c03b8126800f02bc18782d70626001402983b5076e56141cf801f000e008409d800a800f00140298047024e02fc09c811d000d0016057800500960d5c1898005001e0c3c094839f2d8252f4343400f80660016a5283570022570c0098055000a003c08d400583ba48b413480112b86004c02a8299052604841cf85550aa222846fb807500d601a4016800510e20122008c3570052530c149809d05320e7c0228269061e01740188010805305ac014830f04d20d4c009805500ae05fc02080c5006204ac95a806d000a01aa014c26900ba0a4c04e80290aaa154c45240298526) (ReplayFast.packedGroup 2 0x1c00280010046000c0298009060a017c00c9585003e018c0288043009e0e340eb4009800a014c003803d000201540018677006a561400f80d107ae0f44028834300320a2404c830905fe0edc1cf8153066a50c4096814510b21a3c35a96c12b86082c3188058800f001400080552b0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37925 : (runProg 6 (evenMask 217) (s37925,get4 s37925 0) p37925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u76 Z2275 76) 108) 112)
  have u106 := (R u112 (R u108 (R u76 Z2281 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2287 76) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s37925 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,Z7058,(R u1 Z3 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4858,Z7622,(R (R Z889 u22 22) u26 26)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5782 u100 100),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u38 Z2756 38),Z6578,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u76 Z178 76),Z3861,(R Z7168 u118 118),(R u76 Z178 76)⟩,⟨(R u86 Z1052 86),(R Z5149 u100 100),Z7738,(R u86 Z1052 86)⟩,⟨(R u38 Z1947 38),Z6007,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R Z2988 u26 26),Z6736,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z392,Z4322,(R Z7271 u82 82),Z392⟩,⟨(R u90 Z1324 90),(R (R Z5301 u107 107) u124 124),Z7831,(R u90 Z1324 90)⟩,⟨Z2215,(R Z6187 u82 82),Z2215,Z2215⟩,⟨(R Z3229 u118 118),Z6830,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4676 u107 107),(R Z7504 u88 88),(R u79 Z648 79)⟩,⟨Z1494,(R Z5614 u100 100),Z1494,Z1494⟩,⟨(R u113 Z2539 113),(R Z6386 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3462,(R Z6950 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,Z7101,(R u65 Z28 65)⟩,⟨Z952,(R Z4888 u106 106),Z7653,Z952⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5851 u106 106),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u127 Z2841 127),(R Z6622 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3883,(R Z7198 u82 82),(R u65 Z237 65)⟩,⟨Z1136,Z5209,(R Z7757 u118 118),Z1136⟩,⟨(R Z2025 u111 111),Z6054,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3086,(R Z6755 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),Z4368,(R Z7310 u88 88),(R u65 Z441 65)⟩,⟨Z1363,(R Z5444 u100 100),Z1363,Z1363⟩,⟨(R Z2343 u111 111),(R Z6223 u82 82),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3254 127),Z6856,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,(R Z4761 u106 106),(R Z7524 u88 88),Z693⟩,⟨(R u90 Z1532 90),(R Z5669 u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6435,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3517,Z6985,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R Z7126 u118 118),(R u65 Z62 65)⟩,⟨Z977,Z5068,Z7684,Z977⟩,⟨(R u38 Z1880 38),Z5911,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2882,(R Z6666 u118 118),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z308 15),(R Z4028 u107 107),(R Z7221 u82 82),(R u15 Z308 15)⟩,⟨Z1190,(R Z5245 u124 124),(R Z7780 u118 118),Z1190⟩,⟨(R u112 Z2064 112),(R Z6102 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u127 Z3154 127),Z6778,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4516 u100 100),Z7358,(R u90 Z491 90)⟩,⟨Z1403,(R Z5470 u100 100),Z1403,Z1403⟩,⟨(R u112 Z2377 112),Z6270,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6880,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R Z723 u80 80),Z4783,(R Z7548 u88 88),(R Z723 u80 80)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5715 u100 100) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,Z6490,Z2645,Z2645⟩,⟨Z3575,Z7012,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,Z7145,(R u65 Z126 65)⟩,⟨Z1005,(R Z5117 u100 100),Z7708,Z1005⟩,⟨(R u38 Z1930 38),Z5970,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2930 49),Z6713,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z357,Z4188,(R Z7250 u82 82),Z357⟩,⟨(R Z1259 u26 26),(R Z5269 u100 100),Z7804,(R Z1259 u26 26)⟩,⟨(R (R Z2133 u106 106) u107 107),Z6142,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3199,Z6810,Z3199,Z3199⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4580 u100 100),Z7449,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1464,(R Z5508 u124 124),Z1464,Z1464⟩,⟨(R u49 Z2518 49),Z6334,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3394,Z6900,Z3394,Z3394⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4832 u107 107),Z7590,(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z1655 u80 80),(R Z5752 u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2695 u124 124),Z6542,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3616,(R Z7034 u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,Z7078,(R u1 Z9 1)⟩,⟨Z926,(R Z4863 u100 100),Z7631,Z926⟩,⟨Z1770,(R (R Z5817 u106 106) u107 107),Z1770,Z1770⟩,⟨(R Z2775 u22 22),Z6590,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z194,Z3866,(R Z7172 u118 118),Z194⟩,⟨(R u86 Z1059 86),(R Z5154 u100 100),Z7742,(R u86 Z1059 86)⟩,⟨Z1999,Z6019,Z1999,Z1999⟩,⟨(R u90 Z2998 90),Z6740,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4332 u100 100),(R (R Z7276 u82 82) u118 118),(R (R Z404 u80 80) u88 88)⟩,⟨(R u90 Z1333 90),Z5311,Z7839,(R u90 Z1333 90)⟩,⟨Z2318,(R Z6198 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3235 63),Z6841,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4700,(R Z7509 u88 88),(R u79 Z659 79)⟩,⟨Z1499,(R Z5635 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2543 49),(R (R Z6395 u88 88) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,(R Z6955 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,Z7111,(R u65 Z34 65)⟩,⟨Z964,(R Z4896 u124 124),Z7659,Z964⟩,⟨Z1822,(R Z5856 u107 107),Z1822,Z1822⟩,⟨(R u127 Z2850 127),Z6630,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 Z256 38),Z3915,(R (R Z7205 u82 82) u88 88),(R u38 Z256 38)⟩,⟨Z1153,Z5214,Z7765,Z1153⟩,⟨Z2030,Z6067,Z2030,Z2030⟩,⟨(R Z3095 u44 44),(R Z6761 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4444 u106 106),(R Z7317 u88 88),(R u65 Z450 65)⟩,⟨Z1371,Z5453,Z1371,Z1371⟩,⟨Z2348,(R Z6231 u82 82),Z2348,Z2348⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6862,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z697,Z4767,(R (R Z7529 u88 88) u118 118),Z697⟩,⟨Z1536,(R Z5690 u106 106),Z1536,Z1536⟩,⟨(R u49 Z2607 49),Z6454,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3536,Z6994,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7130,(R u65 Z68 65)⟩,⟨Z981,Z5089,Z7688,Z981⟩,⟨Z1912,Z5931,Z1912,Z1912⟩,⟨Z2891,Z6690,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z328 79),Z4048,(R Z7228 u82 82),(R u79 Z328 79)⟩,⟨Z1200,(R Z5251 u106 106),(R Z7785 u118 118),Z1200⟩,⟨(R (R Z2079 u100 100) u102 102),Z6110,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3165 127),Z6790,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4536,Z7367,(R u90 Z502 90)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5486 u124 124),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6283,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3320,(R Z6884 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z730 15),(R Z4803 u100 100),(R Z7553 u88 88),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5729,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2661,Z6502,Z2661,Z2661⟩,⟨Z3585,Z7016,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R Z7150 u118 118),(R u65 Z130 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5128 u100 100),Z7719,(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1934 38),Z5982,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2946 113),Z6721,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z369,Z4210,(R (R Z7255 u82 82) u118 118),Z369⟩,⟨(R u90 Z1265 90),(R Z5274 u100 100),(R Z7813 u118 118),(R u90 Z1265 90)⟩,⟨Z2143,Z6154,Z2143,Z2143⟩,⟨Z3203,(R Z6816 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4624 u106 106),Z7458,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1470,(R Z5596 u124 124),Z1470,Z1470⟩,⟨(R u113 Z2527 113),(R Z6350 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,(R Z6910 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z811,Z4838,Z7599,Z811⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5766 u100 100) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,Z6554,Z2700,Z2700⟩,⟨Z3620,(R (R Z7039 u82 82) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7087 u88 88),(R u65 Z20 65)⟩,⟨Z938,(R Z4876 u106 106),Z7643,Z938⟩,⟨Z1787,(R Z5825 u107 107),Z1787,Z1787⟩,⟨(R u63 Z2815 63),Z6598,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3875,(R Z7178 u82 82),(R u1 Z213 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5175 u106 106),Z7747,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2006,Z6027,Z2006,Z2006⟩,⟨(R u63 Z3024 63),Z6745,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4344 u106 106),(R Z7282 u82 82),(R u1 Z411 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5433 u100 100),Z7850,(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2328,(R Z6206 u82 82),Z2328,Z2328⟩,⟨(R u63 Z3241 63),(R Z6846 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z677,Z4728,(R Z7515 u88 88),Z677⟩,⟨Z1510,(R Z5642 u107 107),Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z6410,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,Z6964,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R Z7116 u118 118),(R u1 Z38 1)⟩,⟨Z969,Z5058,Z7667,Z969⟩,⟨Z1830,Z5875,Z1830,Z1830⟩,⟨Z2863,Z6643,Z2863,Z2863⟩⟩,⟨⟨(R u86 Z281 86),Z3992,(R (R Z7209 u82 82) u88 88),(R u86 Z281 86)⟩,⟨(R Z1176 u88 88),(R Z5220 u124 124),Z7769,(R Z1176 u88 88)⟩,⟨Z2036,Z6086,Z2036,Z2036⟩,⟨(R u63 Z3125 63),Z6767,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z466,(R Z4476 u100 100),Z7333,Z466⟩,⟨Z1388,(R Z5458 u107 107),Z1388,Z1388⟩,⟨(R u38 Z2356 38),Z6246,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3269 63),(R Z6867 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z707,Z4773,(R Z7536 u88 88),Z707⟩,⟨(R u86 Z1541 86),(R Z5705 u124 124),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2622 113),Z6466,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3550,(R Z6999 u118 118),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R Z7135 u118 118),(R u1 Z91 1)⟩,⟨Z985,Z5094,Z7693,Z985⟩,⟨(R Z1920 u102 102),Z5954,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6698,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z4148,(R Z7235 u82 82),(R u79 Z340 79)⟩,⟨(R Z1204 u22 22),(R Z5258 u100 100),(R Z7794 u118 118),(R Z1204 u22 22)⟩,⟨Z2089,Z6122,Z2089,Z2089⟩,⟨Z3182,(R Z6797 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4551,(R Z7381 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1428 76),(R Z5491 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u112 (R u108 Z2491 108) 112),(R Z6294 u88 88),(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3352,Z6891,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z735 15),Z4810,(R Z7561 u88 88),(R u15 Z735 15)⟩,⟨Z1617,(R Z5735 u106 106),Z1617,Z1617⟩,⟨Z2667,(R Z6526 u118 118),Z2667,Z2667⟩,⟨Z3595,Z7021,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3842,Z7155,(R Z162 u12 12)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5136 u124 124),Z7727,(R (R Z1022 u82 82) u88 88)⟩,⟨(R u38 Z1938 38),Z5991,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2955 113),Z6725,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z375,(R Z4228 u106 106),(R Z7261 u82 82),Z375⟩,⟨Z1277,(R Z5290 u124 124),(R Z7817 u118 118),Z1277⟩,⟨Z2153,(R Z6162 u118 118),Z2153,Z2153⟩,⟨Z3215,Z6821,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z619 15),(R Z4644 u124 124),(R Z7491 u88 88),(R u15 Z619 15)⟩,⟨Z1479,(R Z5601 u106 106),Z1479,Z1479⟩,⟨(R u113 Z2531 113),(R Z6362 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,(R Z6916 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4847 u124 124),Z7605,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5771 u100 100) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6561 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,(R Z7045 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R Z7092 u88 88),(R u65 Z24 65)⟩,⟨Z948,Z4882,Z7648,Z948⟩,⟨Z1810,(R (R Z5840 u106 106) u107 107),Z1810,Z1810⟩,⟨(R u63 Z2826 63),Z6607,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R (R Z7186 u82 82) u118 118),(R u65 Z226 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5182 u107 107),(R Z7752 u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2013,Z6038,Z2013,Z2013⟩,⟨(R u127 Z3062 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4358,(R (R Z7290 u82 82) u118 118),(R u1 Z423 1)⟩,⟨Z1345,Z5440,Z1345,Z1345⟩,⟨Z2338,(R Z6218 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3249 127),Z6852,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,Z4755,(R (R Z7520 u88 88) u118 118),Z688⟩,⟨(R (R Z1526 u22 22) u26 26),Z5660,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2551 49),Z6422,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3501,Z6975,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3724,Z7120,(R u1 Z42 1)⟩,⟨Z973,(R Z5063 u100 100),Z7675,Z973⟩,⟨(R Z1844 u44 44),Z5891,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2875,Z6658,Z2875,Z2875⟩⟩,⟨⟨(R Z295 u102 102),Z4008,(R (R Z7214 u82 82) u88 88),(R Z295 u102 102)⟩,⟨Z1181,(R Z5237 u100 100),Z7775,Z1181⟩,⟨(R u38 Z2043 38),(R Z6094 u118 118),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z3140 63),Z6772,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4496,Z7342,(R Z484 u26 26)⟩,⟨Z1393,(R Z5465 u100 100),Z1393,Z1393⟩,⟨(R u38 Z2366 38),Z6262,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6872 u118 118),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4778 u107 107),(R Z7542 u88 88),(R Z718 u80 80)⟩,⟨(R u90 Z1545 90),(R (R Z5710 u100 100) u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2633 113),Z6482,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3559,Z7006,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7141,(R u65 Z115 65)⟩,⟨Z989,(R Z5100 u124 124),Z7698,Z989⟩,⟨(R u38 Z1926 38),(R Z5962 u82 82),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2912,Z6706,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),(R Z4168 u107 107),(R Z7242 u82 82),(R u79 Z346 79)⟩,⟨Z1247,Z5263,Z7799,Z1247⟩,⟨Z2108,Z6134,Z2108,Z2108⟩,⟨Z3195,(R Z6803 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4564 u100 100) u106 106),(R Z7401 u88 88),(R u76 Z593 76)⟩,⟨(R u76 Z1437 76),(R Z5498 u107 107),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u49 Z2509 49),Z6311,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,Z6895,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z749 79),Z4827,(R Z7565 u88 88),(R u79 Z749 79)⟩,⟨Z1628,(R (R Z5741 u107 107) u124 124),Z1628,Z1628⟩,⟨Z2671,Z6535,Z2671,Z2671⟩,⟨Z3604,Z7026,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3854,Z7160,(R Z166 u12 12)⟩,⟨(R Z1045 u22 22),(R Z5142 u107 107),Z7733,(R Z1045 u22 22)⟩,⟨(R u38 Z1942 38),Z5999,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2968,Z6730,Z2968,Z2968⟩⟩,⟨⟨Z379,(R Z4246 u124 124),(R Z7265 u82 82),Z379⟩,⟨(R u90 Z1317 90),(R Z5295 u106 106),Z7827,(R u90 Z1317 90)⟩,⟨(R Z2157 u44 44),(R Z6174 u82 82),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3225 u118 118),Z6826,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4662 u106 106),(R Z7500 u88 88),(R u15 Z634 15)⟩,⟨Z1490,Z5607,Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R Z6374 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3455,(R Z6930 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4853 u107 107),Z7612,(R (R Z885 u22 22) u26 26)⟩,⟨Z1712,(R (R Z5776 u100 100) u107 107),Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z6567,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3645,(R Z7050 u82 82),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,Z7062,(R u1 Z4 1)⟩,⟨Z917,(R Z4860 u100 100),(R Z7628 u118 118),Z917⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5786 u100 100) u124 124),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u38 Z2761 38),Z6579,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u76 Z181 76),Z3862,Z7169,(R u76 Z181 76)⟩,⟨(R u86 Z1053 86),(R (R Z5150 u100 100) u106 106),(R Z7739 u118 118),(R u86 Z1053 86)⟩,⟨Z1977,Z6014,Z1977,Z1977⟩,⟨(R Z2989 u26 26),Z6737,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4324,(R Z7272 u82 82),(R (R Z400 u80 80) u88 88)⟩,⟨(R u90 Z1326 90),Z5304,(R Z7832 u118 118),(R u90 Z1326 90)⟩,⟨Z2295,(R Z6190 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3232 63),Z6836,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4684 u107 107),(R Z7505 u88 88),(R u79 Z656 79)⟩,⟨Z1495,(R (R Z5615 u100 100) u124 124),Z1495,Z1495⟩,⟨(R u113 Z2540 113),(R Z6390 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,(R Z6951 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z7103,(R u65 Z29 65)⟩,⟨Z960,(R Z4889 u107 107),Z7656,Z960⟩,⟨(R Z1817 u107 107),(R (R Z5852 u106 106) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2846 127),(R Z6623 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3884,(R (R Z7202 u82 82) u88 88),(R u65 Z238 65)⟩,⟨Z1141,Z5210,Z7758,Z1141⟩,⟨(R Z2027 u111 111),Z6062,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z3092 u44 44),(R Z6756 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4428,(R Z7311 u88 88),(R u65 Z446 65)⟩,⟨Z1364,(R Z5447 u106 106),Z1364,Z1364⟩,⟨(R Z2344 u111 111),(R (R Z6226 u82 82) u118 118),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3256 127),Z6859,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z694,(R Z4762 u107 107),(R Z7525 u88 88),Z694⟩,⟨(R u90 Z1533 90),(R (R Z5670 u100 100) u124 124),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2594,Z6438,Z2594,Z2594⟩,⟨Z3521,Z6989,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,Z7127,(R u65 Z63 65)⟩,⟨Z978,Z5070,(R Z7685 u118 118),Z978⟩,⟨(R u38 Z1881 38),Z5915,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2883,(R Z6667 u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z309 15),Z4040,(R Z7224 u82 82),(R u15 Z309 15)⟩,⟨Z1191,Z5246,Z7781,Z1191⟩,⟨(R u112 Z2065 112),(R Z6103 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u127 Z3162 127),Z6783,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4524,Z7359,(R u76 Z496 76)⟩,⟨Z1412,(R (R Z5471 u100 100) u124 124),Z1412,Z1412⟩,⟨(R u112 Z2378 112),Z6278,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3317,(R Z6881 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),Z4800,(R Z7549 u88 88),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5716 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,Z6494,Z2647,Z2647⟩,⟨Z3578,Z7013,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,Z7146,(R u65 Z127 65)⟩,⟨Z1006,(R Z5120 u106 106),(R Z7710 u118 118),Z1006⟩,⟨(R u38 Z1931 38),(R Z5974 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2932 49),(R Z6714 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z359,Z4194,(R Z7251 u82 82),Z359⟩,⟨(R Z1260 u26 26),(R (R Z5270 u100 100) u106 106),Z7805,(R Z1260 u26 26)⟩,⟨(R Z2134 u106 106),Z6143,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3200,Z6811,Z3200,Z3200⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4584 u100 100) u124 124),Z7450,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1465,Z5587,Z1465,Z1465⟩,⟨(R u49 Z2524 49),Z6338,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R (R Z6903 u82 82) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z760 15),Z4833,Z7593,(R u15 Z760 15)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5762 u100 100) u107 107),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6543,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3617,Z7035,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R Z7083 u88 88),(R u1 Z12 1)⟩,⟨Z934,(R Z4865 u100 100),(R Z7632 u118 118),Z934⟩,⟨Z1771,(R Z5820 u106 106),Z1771,Z1771⟩,⟨Z2806,Z6591,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R (R Z7174 u82 82) u88 88),(R u1 Z200 1)⟩,⟨Z1075,(R (R Z5155 u100 100) u124 124),Z7744,Z1075⟩,⟨Z2001,(R Z6022 u118 118),Z2001,Z2001⟩,⟨(R u90 Z3009 90),Z6741,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4338,(R Z7277 u82 82),(R (R Z405 u80 80) u88 88)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5312 u124 124),Z7841,(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2319,(R Z6199 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3237 63),Z6842,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4704 u124 124),(R (R Z7510 u88 88) u118 118),(R u79 Z660 79)⟩,⟨Z1500,(R (R Z5636 u106 106) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2544 49),(R Z6398 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,(R Z6956 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3704,Z7112,Z35⟩,⟨Z965,(R Z4901 u124 124),Z7660,Z965⟩,⟨Z1824,(R (R Z5860 u107 107) u124 124),Z1824,Z1824⟩,⟨(R u127 Z2852 127),Z6631,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3930,(R (R Z7206 u82 82) u88 88),(R u38 Z262 38)⟩,⟨Z1154,(R Z5215 u106 106),(R Z7766 u118 118),Z1154⟩,⟨(R u38 Z2031 38),Z6070,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z3096 u44 44),(R (R Z6762 u82 82) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4448 u107 107),(R (R Z7318 u88 88) u118 118),(R u65 Z452 65)⟩,⟨Z1376,(R Z5454 u100 100),Z1376,Z1376⟩,⟨(R u38 Z2353 38),Z6234,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3265 63),Z6863,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z702,Z4769,(R Z7530 u88 88),Z702⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5691 u106 106) u124 124),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2609 49),Z6455,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3543,Z6995,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z7131,(R u65 Z70 65)⟩,⟨Z982,Z5090,Z7689,Z982⟩,⟨Z1917,Z5939,Z1917,Z1917⟩,⟨Z2902,Z6691,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z331 79),Z4130,(R Z7229 u82 82),(R u79 Z331 79)⟩,⟨Z1201,Z5255,Z7791,Z1201⟩,⟨Z2083,(R Z6114 u88 88),Z2083,Z2083⟩,⟨(R u127 Z3166 127),(R Z6794 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,Z4542,Z7370,Z512⟩,⟨(R u90 Z1421 90),Z5487,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6286 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R Z6887 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R Z4806 u106 106),(R Z7554 u88 88),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5730 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2664,Z6510,Z2664,Z2664⟩,⟨Z3589,Z7018,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z7151,Z139⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5131 u106 106),Z7720,(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z1935 38),Z5983,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2947 113),Z6722,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z370,Z4212,(R Z7256 u82 82),Z370⟩,⟨(R u90 Z1267 90),(R (R Z5275 u100 100) u124 124),Z7814,(R u90 Z1267 90)⟩,⟨Z2144,Z6155,Z2144,Z2144⟩,⟨Z3209,Z6817,Z3209,Z3209⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4628 u107 107),Z7470,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1471,Z5597,Z1471,Z1471⟩,⟨(R u113 Z2528 113),(R Z6354 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3413,(R Z6913 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4839 u100 100),Z7601,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5767 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),Z6555,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3632,(R Z7042 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R Z7088 u88 88),(R u65 Z21 65)⟩,⟨Z939,(R Z4877 u107 107),Z7644,Z939⟩,⟨Z1788,(R (R Z5826 u107 107) u124 124),Z1788,Z1788⟩,⟨(R u63 Z2820 63),Z6599,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z218,Z3876,(R Z7181 u82 82),Z218⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z5176 u106 106) u124 124),Z7748,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2007,Z6030,Z2007,Z2007⟩,⟨(R u63 Z3025 63),(R Z6746 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4348 u107 107),(R Z7287 u82 82),(R u1 Z414 1)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5435,(R Z7851 u118 118),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2329,(R Z6207 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3242 63),Z6847,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z678,(R Z4732 u124 124),(R Z7516 u88 88),Z678⟩,⟨Z1516,(R Z5650 u124 124),Z1516,Z1516⟩,⟨(R u49 Z2548 49),Z6411,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,Z6970,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,Z7117,(R u1 Z39 1)⟩,⟨Z970,Z5060,Z7670,Z970⟩,⟨Z1831,Z5879,Z1831,Z1831⟩,⟨Z2866,(R Z6646 u118 118),Z2866,Z2866⟩⟩,⟨⟨(R u86 Z285 86),Z3998,(R (R Z7211 u82 82) u88 88),(R u86 Z285 86)⟩,⟨(R Z1177 u88 88),Z5221,Z7770,(R Z1177 u88 88)⟩,⟨Z2037,Z6087,Z2037,Z2037⟩,⟨(R u63 Z3127 63),Z6768,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4484,Z7336,(R (R Z480 u12 12) u26 26)⟩,⟨Z1389,Z5461,Z1389,Z1389⟩,⟨(R u38 Z2357 38),Z6250,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3271 63),Z6868,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z714,(R Z4774 u100 100),(R (R Z7537 u88 88) u118 118),Z714⟩,⟨Z1542,Z5706,Z1542,Z1542⟩,⟨(R u113 Z2623 113),Z6467,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,Z7000,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,Z7136,(R u1 Z92 1)⟩,⟨Z986,(R Z5095 u106 106),Z7694,Z986⟩,⟨(R Z1922 u102 102),Z5955,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6699,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4152 u100 100),(R (R Z7236 u82 82) u118 118),(R u79 Z341 79)⟩,⟨(R Z1205 u22 22),Z5260,Z7795,(R Z1205 u22 22)⟩,⟨Z2090,Z6126,Z2090,Z2090⟩,⟨Z3187,(R Z6798 u88 88),Z3187,Z3187⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4552,Z7387,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u90 Z1431 90),(R (R Z5492 u106 106) u124 124),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6298,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨Z3353,Z6892,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z741 15),(R Z4811 u124 124),(R (R Z7562 u88 88) u118 118),(R u15 Z741 15)⟩,⟨Z1621,(R (R Z5736 u106 106) u124 124),Z1621,Z1621⟩,⟨Z2668,(R Z6527 u118 118),Z2668,Z2668⟩,⟨Z3596,Z7023,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3847,(R Z7156 u118 118),(R Z163 u12 12)⟩,⟨Z1023,(R Z5138 u100 100),(R Z7728 u118 118),Z1023⟩,⟨(R u38 Z1939 38),Z5994,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2956 113),Z6727,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z376,Z4236,(R Z7262 u82 82),Z376⟩,⟨Z1280,Z5291,Z7820,Z1280⟩,⟨Z2154,(R Z6163 u118 118),Z2154,Z2154⟩,⟨Z3216,Z6822,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z621 15),Z4648,(R Z7494 u88 88),(R u15 Z621 15)⟩,⟨Z1481,(R Z5602 u107 107),Z1481,Z1481⟩,⟨(R u113 Z2532 113),(R Z6363 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,Z6920,Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4849 u100 100),Z7606,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5772 u100 100) u106 106) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6562 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R Z7046 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R (R Z7093 u88 88) u118 118),(R u65 Z25 65)⟩,⟨Z949,(R (R Z4883 u106 106) u107 107),Z7649,Z949⟩,⟨(R (R Z1812 u100 100) u107 107),(R Z5844 u106 106),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨(R u127 Z2834 127),Z6615,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R Z7187 u82 82),(R u65 Z227 65)⟩,⟨Z1129,(R Z5190 u124 124),Z7753,Z1129⟩,⟨Z2015,Z6042,Z2015,Z2015⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6752 u82 82),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4360,(R Z7291 u82 82),(R u1 Z426 1)⟩,⟨Z1349,(R Z5441 u124 124),Z1349,Z1349⟩,⟨Z2339,(R Z6219 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3250 127),Z6853,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,Z4757,(R Z7521 u88 88),Z689⟩,⟨(R u86 Z1528 86),(R Z5661 u124 124),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2569 113),Z6423,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3503,Z6978,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,Z7121,(R u1 Z43 1)⟩,⟨Z974,Z5065,Z7677,Z974⟩,⟨Z1871,Z5895,Z1871,Z1871⟩,⟨Z2878,Z6659,Z2878,Z2878⟩⟩,⟨⟨Z300,(R Z4012 u100 100),(R Z7218 u82 82),Z300⟩,⟨Z1187,(R Z5240 u106 106),Z7776,Z1187⟩,⟨(R u38 Z2046 38),(R Z6095 u118 118),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3151 127),Z6775,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4504,Z7350,(R (R Z485 u12 12) u26 26)⟩,⟨Z1394,(R (R Z5466 u100 100) u106 106),Z1394,Z1394⟩,⟨Z2367,Z6263,Z2367,Z2367⟩,⟨(R u127 Z3294 127),Z6873,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4779,(R (R Z7544 u88 88) u118 118),(R Z719 u80 80)⟩,⟨(R u86 Z1546 86),(R (R Z5711 u100 100) u107 107),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2634 113),Z6483,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,Z7008,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,Z7142,(R u65 Z116 65)⟩,⟨Z990,Z5101,Z7701,Z990⟩,⟨(R u38 Z1927 38),(R Z5963 u82 82),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2920 49),Z6707,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z4172,(R Z7245 u82 82),Z349⟩,⟨Z1248,Z5265,Z7800,Z1248⟩,⟨Z2109,Z6135,Z2109,Z2109⟩,⟨Z3196,(R (R Z6804 u88 88) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4568 u100 100) u107 107),Z7422,(R u76 Z594 76)⟩,⟨Z1447,Z5500,Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6314,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3366,Z6897,Z3366,Z3366⟩⟩,⟨⟨(R u79 Z751 79),(R Z4828 u100 100),(R (R Z7566 u88 88) u118 118),(R u79 Z751 79)⟩,⟨Z1629,(R Z5742 u107 107),Z1629,Z1629⟩,⟨Z2680,Z6538,Z2680,Z2680⟩,⟨Z3613,Z7031,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3858,(R Z7161 u118 118),(R Z167 u12 12)⟩,⟨(R Z1046 u22 22),Z5145,Z7734,(R Z1046 u22 22)⟩,⟨(R u38 Z1943 38),Z6002,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2976,(R Z6731 u82 82),Z2976,Z2976⟩⟩,⟨⟨Z380,(R Z4247 u124 124),(R Z7268 u82 82),Z380⟩,⟨(R u90 Z1318 90),(R (R Z5296 u106 106) u124 124),(R Z7828 u118 118),(R u90 Z1318 90)⟩,⟨(R Z2210 u44 44),(R (R Z6178 u82 82) u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3226,(R Z6827 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z645 79),(R Z4664 u106 106),(R Z7501 u88 88),(R u79 Z645 79)⟩,⟨Z1491,(R Z5609 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2536 113),(R Z6375 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,Z6939,Z3456,Z3456⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4854,(R Z7616 u118 118),(R (R Z886 u22 22) u26 26)⟩,⟨(R u38 Z1723 38),(R (R (R Z5777 u100 100) u107 107) u124 124),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2745 113),Z6570,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3647,(R (R Z7051 u82 82) u118 118),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,Z7065,(R u1 Z5 1)⟩,⟨Z922,(R (R Z4861 u100 100) u106 106),Z7629,Z922⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5787 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u38 Z2765 38),Z6586,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u76 Z184 76),Z3863,(R Z7170 u118 118),(R u76 Z184 76)⟩,⟨(R u86 Z1057 86),(R (R Z5151 u100 100) u107 107),Z7740,(R u86 Z1057 86)⟩,⟨Z1978,Z6015,Z1978,Z1978⟩,⟨(R Z2990 u26 26),Z6738,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z401 u80 80),Z4326,(R Z7274 u82 82),(R Z401 u80 80)⟩,⟨(R u90 Z1327 90),(R Z5305 u124 124),Z7837,(R u90 Z1327 90)⟩,⟨Z2300,(R Z6194 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3233 63),Z6839,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4688 u107 107) u124 124),(R Z7506 u88 88),(R u79 Z657 79)⟩,⟨Z1496,(R Z5616 u100 100),Z1496,Z1496⟩,⟨Z2541,(R Z6391 u88 88),Z2541,Z2541⟩,⟨Z3464,(R Z6952 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,Z7106,(R u65 Z30 65)⟩,⟨Z961,(R (R Z4892 u107 107) u124 124),Z7657,Z961⟩,⟨Z1819,(R Z5854 u107 107),Z1819,Z1819⟩,⟨(R u127 Z2847 127),Z6626,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R (R Z7203 u82 82) u88 88),(R u65 Z239 65)⟩,⟨Z1142,Z5211,Z7763,Z1142⟩,⟨(R Z2028 u111 111),Z6063,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3093,(R Z6757 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),(R Z4429 u100 100),(R Z7313 u88 88),(R u65 Z447 65)⟩,⟨Z1366,Z5451,Z1366,Z1366⟩,⟨(R Z2345 u111 111),(R (R Z6227 u82 82) u118 118),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3257 127),Z6860,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,Z4765,(R Z7527 u88 88),Z695⟩,⟨(R u86 Z1534 86),(R Z5671 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2597 49),(R Z6442 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3524,Z6992,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3742,Z7128,(R u65 Z65 65)⟩,⟨Z979,(R Z5071 u124 124),Z7686,Z979⟩,⟨Z1897,Z5923,Z1897,Z1897⟩,⟨Z2884,Z6670,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z314 15),(R Z4042 u124 124),(R (R Z7225 u82 82) u118 118),(R u15 Z314 15)⟩,⟨Z1192,Z5247,Z7783,Z1192⟩,⟨Z2066,Z6106,Z2066,Z2066⟩,⟨(R u127 Z3163 127),Z6784,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4528 u106 106),(R Z7360 u118 118),(R u90 (R u76 Z497 76) 90)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z5472 u100 100),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2384,Z6279,Z2384,Z2384⟩,⟨Z3318,Z6882,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),Z4801,(R (R Z7550 u88 88) u118 118),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5725 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2655,Z6495,Z2655,Z2655⟩,⟨Z3579,(R Z7014 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,Z7148,(R u65 Z128 65)⟩,⟨Z1016,(R Z5121 u107 107),Z7715,Z1016⟩,⟨(R u38 Z1932 38),Z5978,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2940 113),(R Z6717 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z365,Z4196,(R Z7253 u82 82),Z365⟩,⟨(R u90 Z1262 90),(R (R Z5271 u100 100) u107 107),Z7807,(R u90 Z1262 90)⟩,⟨Z2141,Z6146,Z2141,Z2141⟩,⟨Z3201,Z6812,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z605 76),(R Z4587 u100 100),(R Z7451 u118 118),(R u76 Z605 76)⟩,⟨Z1468,(R Z5588 u100 100),Z1468,Z1468⟩,⟨(R u113 Z2525 113),(R Z6342 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R Z6907 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z761 15),(R Z4836 u124 124),(R Z7595 u118 118),(R u15 Z761 15)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5763 u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6546,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3618,(R Z7036 u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R Z7084 u88 88),(R u1 Z18 1)⟩,⟨Z935,(R (R Z4866 u100 100) u124 124),Z7634,Z935⟩,⟨Z1772,(R Z5822 u106 106),Z1772,Z1772⟩,⟨(R u63 Z2811 63),(R Z6594 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3873,(R Z7176 u82 82),(R u1 Z201 1)⟩,⟨(R u86 Z1110 86),(R Z5156 u100 100),Z7745,(R u86 Z1110 86)⟩,⟨Z2002,(R Z6023 u118 118),Z2002,Z2002⟩,⟨(R (R Z3012 u106 106) u124 124),Z6742,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z406,Z4340,(R Z7279 u82 82),Z406⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5431,(R Z7842 u118 118),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2326,(R Z6202 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3238 63),Z6844,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,Z4708,(R Z7512 u88 88),Z669⟩,⟨Z1503,(R Z5637 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2545 49),Z6402,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,(R (R Z6957 u88 88) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,Z7114,(R u1 Z36 1)⟩,⟨Z966,Z4902,Z7663,Z966⟩,⟨Z1825,(R Z5861 u107 107),Z1825,Z1825⟩,⟨Z2855,Z6639,Z2855,Z2855⟩⟩,⟨⟨(R u38 Z265 38),Z3980,(R (R Z7207 u82 82) u88 88),(R u38 Z265 38)⟩,⟨Z1167,Z5217,Z7767,Z1167⟩,⟨(R u38 Z2033 38),Z6075,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3097 u44 44),(R Z6763 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z455,Z4452,(R Z7319 u88 88),Z455⟩,⟨Z1381,Z5456,Z1381,Z1381⟩,⟨Z2354,(R Z6238 u88 88),Z2354,Z2354⟩,⟨(R u63 Z3266 63),Z6865,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z705,Z4771,(R Z7532 u88 88),Z705⟩,⟨(R u90 Z1538 90),(R Z5692 u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2610 49),Z6458,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3547,Z6997,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3765,Z7133,(R Z87 u82 82)⟩,⟨Z983,Z5091,Z7690,Z983⟩,⟨(R Z1918 u102 102),Z5943,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2906 u118 118),(R Z6694 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z4132,(R Z7231 u82 82),(R u79 Z334 79)⟩,⟨Z1202,(R Z5256 u124 124),(R Z7792 u118 118),Z1202⟩,⟨Z2084,Z6118,Z2084,Z2084⟩,⟨Z3175,(R Z6795 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),Z4544,Z7379,(R u15 Z531 15)⟩,⟨(R u90 Z1422 90),(R (R Z5488 u106 106) u107 107),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6287 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,Z6889,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R Z4807 u107 107),(R (R Z7555 u88 88) u118 118),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5731,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,Z6518,Z2665,Z2665⟩,⟨Z3591,Z7019,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3831,Z7152,Z141⟩,⟨(R Z1020 u82 82),(R Z5132 u107 107),(R Z7721 u118 118),(R Z1020 u82 82)⟩,⟨(R u38 Z1936 38),Z5986,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2952 113),Z6723,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z372,(R Z4214 u100 100),(R Z7257 u82 82),Z372⟩,⟨(R u90 Z1268 90),(R Z5276 u100 100),(R Z7815 u118 118),(R u90 Z1268 90)⟩,⟨Z2145,Z6158,Z2145,Z2145⟩,⟨Z3210,Z6819,Z3210,Z3210⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4632,(R Z7472 u118 118),(R (R u76 Z612 76) u80 80)⟩,⟨Z1473,(R Z5598 u100 100),Z1473,Z1473⟩,⟨(R u113 Z2529 113),(R Z6358 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3415,(R Z6914 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4842 u106 106),(R Z7603 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5768 u100 100) u106 106) u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),Z6558,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3633,(R Z7043 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R Z7089 u88 88),(R u65 Z22 65)⟩,⟨Z940,Z4880,Z7645,Z940⟩,⟨Z1789,(R Z5827 u107 107),Z1789,Z1789⟩,⟨(R u63 Z2823 63),Z6603,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R Z7184 u82 82),(R u65 Z221 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5177 u106 106),Z7750,(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2009,(R Z6034 u82 82),Z2009,Z2009⟩,⟨(R u63 Z3037 63),Z6747,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4350,(R (R Z7288 u82 82) u118 118),(R u1 Z415 1)⟩,⟨Z1341,(R Z5436 u106 106),(R Z7852 u118 118),Z1341⟩,⟨Z2330,(R Z6210 u82 82),Z2330,Z2330⟩,⟨(R u63 Z3247 63),Z6849,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z683,Z4751,(R Z7518 u88 88),Z683⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5653 u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2549 49),Z6414,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,Z6972,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,Z7118,(R u1 Z40 1)⟩,⟨Z971,Z5061,(R Z7671 u118 118),Z971⟩,⟨Z1834,Z5883,Z1834,Z1834⟩,⟨Z2871,(R Z6647 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u86 Z287 86),Z4000,(R (R Z7212 u82 82) u88 88),(R u86 Z287 86)⟩,⟨(R Z1179 u88 88),Z5235,Z7772,(R Z1179 u88 88)⟩,⟨Z2040,Z6090,Z2040,Z2040⟩,⟨(R u63 Z3128 63),Z6769,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4488 u106 106),Z7340,(R (R Z482 u12 12) u26 26)⟩,⟨Z1390,(R Z5462 u124 124),Z1390,Z1390⟩,⟨Z2358,Z6254,Z2358,Z2358⟩,⟨(R u63 Z3273 63),Z6870,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z715,Z4776,(R Z7538 u88 88),Z715⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5707 u124 124),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2624 113),Z6470,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3555,Z7002,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,Z7137,(R u1 Z102 1)⟩,⟨Z987,(R Z5096 u107 107),(R Z7695 u118 118),Z987⟩,⟨Z1923,Z5958,Z1923,Z1923⟩,⟨(R Z2910 u88 88),(R Z6702 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z343 79),Z4160,(R Z7237 u82 82),(R u79 Z343 79)⟩,⟨(R Z1208 u22 22),(R Z5261 u106 106),(R Z7796 u118 118),(R Z1208 u22 22)⟩,⟨Z2104,Z6130,Z2104,Z2104⟩,⟨Z3188,(R Z6799 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z550 79),(R Z4560 u100 100),Z7396,(R u79 Z550 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5493 u106 106),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6302,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3355,Z6893,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z747 79),Z4812,(R Z7563 u88 88),(R u79 Z747 79)⟩,⟨Z1623,(R Z5737 u106 106),Z1623,Z1623⟩,⟨Z2669,Z6530,Z2669,Z2669⟩,⟨Z3601,Z7024,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z164,Z3848,Z7157,Z164⟩,⟨Z1037,Z5140,(R Z7730 u118 118),Z1037⟩,⟨(R u38 Z1940 38),Z5995,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2958 113),Z6728,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z377,Z4242,(R (R Z7263 u82 82) u118 118),Z377⟩,⟨Z1287,(R (R Z5292 u106 106) u107 107),(R Z7821 u118 118),Z1287⟩,⟨Z2155,Z6166,Z2155,Z2155⟩,⟨Z3222,Z6823,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4652 u106 106) u107 107),(R Z7497 u88 88),(R u15 Z622 15)⟩,⟨Z1482,Z5605,Z1482,Z1482⟩,⟨(R u113 Z2533 113),(R Z6366 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,Z6922,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4851,(R Z7610 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5773 u100 100) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6563 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3642,(R Z7047 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R Z7094 u88 88),(R u65 Z26 65)⟩,⟨Z950,(R Z4886 u106 106),(R Z7650 u118 118),Z950⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5846 u106 106),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u127 Z2837 127),Z6618,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R (R Z7188 u82 82) u88 88),(R u65 Z232 65)⟩,⟨Z1130,Z5191,Z7755,Z1130⟩,⟨Z2016,(R Z6046 u88 88),Z2016,Z2016⟩,⟨Z3075,(R Z6753 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z434 65),(R Z4362 u124 124),(R (R Z7292 u82 82) u118 118),(R u65 Z434 65)⟩,⟨Z1355,Z5442,Z1355,Z1355⟩,⟨Z2341,(R Z6221 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3252 127),(R Z6854 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z690,(R Z4758 u100 100),(R Z7522 u88 88),Z690⟩,⟨Z1529,Z5662,Z1529,Z1529⟩,⟨(R u113 Z2570 113),Z6426,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3505,Z6979,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z7124,(R u1 Z44 1)⟩,⟨Z975,(R Z5066 u106 106),Z7682,Z975⟩,⟨(R u38 Z1873 38),Z5903,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2880,Z6662,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z302 15),Z4020,(R Z7219 u82 82),(R u15 Z302 15)⟩,⟨Z1188,(R Z5241 u107 107),Z7778,Z1188⟩,⟨Z2049,Z6098,Z2049,Z2049⟩,⟨(R u127 Z3152 127),Z6776,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4512,Z7355,(R u76 Z486 76)⟩,⟨Z1399,(R (R Z5467 u100 100) u107 107),Z1399,Z1399⟩,⟨(R u38 Z2368 38),Z6266,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6878,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4781,(R Z7545 u88 88),(R Z720 u80 80)⟩,⟨Z1553,(R Z5712 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2635 113),(R Z6486 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3561,Z7009,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R Z7143 u118 118),(R u65 Z117 65)⟩,⟨Z992,Z5115,Z7702,Z992⟩,⟨(R u38 Z1928 38),Z5966,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2921 49),(R Z6710 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z4180,(R Z7248 u82 82),Z353⟩,⟨Z1254,(R Z5266 u124 124),(R Z7801 u118 118),Z1254⟩,⟨(R (R Z2130 u106 106) u107 107),Z6138,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨Z3197,(R Z6805 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4572 u100 100),Z7444,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1452,(R Z5506 u124 124),Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6318,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,Z6898,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z752 79),Z4830,Z7577,(R u79 Z752 79)⟩,⟨Z1630,(R Z5750 u124 124),Z1630,Z1630⟩,⟨Z2686,Z6539,Z2686,Z2686⟩,⟨Z3614,(R Z7032 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3859,Z7162,(R u76 Z172 76)⟩,⟨(R Z1048 u22 22),(R Z5146 u124 124),Z7735,(R Z1048 u22 22)⟩,⟨(R u38 Z1944 38),Z6003,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2977,(R Z6734 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z383,Z4318,(R Z7269 u82 82),Z383⟩,⟨(R u90 Z1320 90),(R Z5297 u106 106),Z7829,(R u90 Z1320 90)⟩,⟨(R Z2212 u44 44),(R Z6182 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3227 u118 118),Z6828,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4668 u106 106) u124 124),(R Z7502 u88 88),(R u79 Z646 79)⟩,⟨Z1492,(R (R Z5610 u100 100) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2537 113),(R Z6378 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,(R Z6947 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R Z887 u22 22),Z4856,Z7617,(R Z887 u22 22)⟩,⟨Z1736,(R (R Z5778 u100 100) u107 107),Z1736,Z1736⟩,⟨(R Z2750 u118 118),Z6571,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3649,(R Z7052 u82 82),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3660,Z7067,(R u1 Z8 1)⟩,⟨Z924,(R (R Z4862 u100 100) u107 107),(R Z7630 u118 118),Z924⟩,⟨Z1765,(R (R Z5788 u100 100) u124 124),Z1765,Z1765⟩,⟨(R u38 Z2767 38),Z6587,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R Z190 u100 100),Z3864,Z7171,(R Z190 u100 100)⟩,⟨(R u86 Z1058 86),(R Z5152 u100 100),Z7741,(R u86 Z1058 86)⟩,⟨Z1983,Z6018,Z1983,Z1983⟩,⟨(R Z2991 u26 26),Z6739,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4328,(R Z7275 u82 82),(R (R Z403 u80 80) u88 88)⟩,⟨(R u90 Z1330 90),(R Z5310 u124 124),(R Z7838 u118 118),(R u90 Z1330 90)⟩,⟨Z2312,(R Z6195 u82 82),Z2312,Z2312⟩,⟨(R u63 Z3234 63),Z6840,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4692 u107 107),(R Z7508 u88 88),(R u79 Z658 79)⟩,⟨Z1497,(R Z5626 u107 107),Z1497,Z1497⟩,⟨(R u49 Z2542 49),(R (R Z6394 u88 88) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3465,(R Z6953 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3699,Z7108,(R u65 Z32 65)⟩,⟨Z963,(R Z4893 u107 107),(R Z7658 u118 118),Z963⟩,⟨Z1821,(R (R Z5855 u107 107) u124 124),Z1821,Z1821⟩,⟨(R u127 Z2849 127),Z6627,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,Z3886,(R (R Z7204 u82 82) u88 88),Z247⟩,⟨Z1150,(R Z5212 u100 100),(R Z7764 u118 118),Z1150⟩,⟨(R Z2029 u111 111),Z6066,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3094 u44 44),(R Z6760 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4431 u100 100),(R Z7316 u88 88),(R u65 Z449 65)⟩,⟨Z1369,(R Z5452 u124 124),Z1369,Z1369⟩,⟨(R Z2347 u111 111),(R Z6230 u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3261 127),(R Z6861 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,(R Z4766 u124 124),(R Z7528 u88 88),Z696⟩,⟨(R u86 Z1535 86),(R Z5688 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2598 49),Z6446,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3525,Z6993,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3749,Z7129,(R u65 Z66 65)⟩,⟨Z980,Z5072,(R Z7687 u118 118),Z980⟩,⟨Z1911,Z5927,Z1911,Z1911⟩,⟨Z2885,Z6671,Z2885,Z2885⟩⟩,⟨⟨(R u15 Z320 15),(R Z4044 u124 124),(R Z7226 u82 82),(R u15 Z320 15)⟩,⟨Z1199,(R Z5248 u100 100),Z7784,Z1199⟩,⟨(R u112 Z2076 112),Z6107,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u127 Z3164 127),Z6789,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4532 u107 107),Z7361,(R u90 (R u76 Z499 76) 90)⟩,⟨(R Z1416 u26 26),(R Z5481 u106 106),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u112 Z2390 112),Z6282,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3319,(R Z6883 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z728 15),Z4802,(R Z7551 u88 88),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5726 u107 107),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2656,Z6498,Z2656,Z2656⟩,⟨Z3582,Z7015,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,Z7149,(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5125 u124 124),(R Z7716 u118 118),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z1933 38),Z5979,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2943 113),Z6719,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z366,Z4202,(R Z7254 u82 82),Z366⟩,⟨(R u90 Z1264 90),(R Z5272 u100 100),Z7812,(R u90 Z1264 90)⟩,⟨Z2142,Z6147,Z2142,Z2142⟩,⟨Z3202,Z6814,Z3202,Z3202⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4588 u100 100),Z7457,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1469,(R Z5591 u106 106),Z1469,Z1469⟩,⟨(R u113 Z2526 113),Z6346,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R Z6908 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z766 15),Z4837,Z7596,(R u15 Z766 15)⟩,⟨Z1659,(R Z5765 u100 100),Z1659,Z1659⟩,⟨(R (R Z2699 u100 100) u124 124),Z6547,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3619,(R Z7037 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R Z7085 u88 88),(R u65 Z19 65)⟩,⟨Z936,(R Z4867 u100 100),Z7639,Z936⟩,⟨Z1786,(R Z5823 u107 107),Z1786,Z1786⟩,⟨(R u63 Z2814 63),(R Z6595 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3874,(R Z7177 u82 82),(R u1 Z211 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5166 u107 107),(R Z7746 u118 118),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2004,Z6026,Z2004,Z2004⟩,⟨Z3018,Z6744,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),(R Z4343 u106 106),(R (R Z7281 u82 82) u118 118),(R u1 Z408 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5432,(R Z7849 u118 118),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2327,(R Z6203 u82 82),Z2327,Z2327⟩,⟨(R u63 Z3239 63),Z6845,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z671,(R Z4724 u124 124),(R Z7514 u88 88),Z671⟩,⟨Z1504,(R Z5640 u107 107),Z1504,Z1504⟩,⟨(R u49 Z2546 49),Z6406,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,(R Z6958 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,Z7115,(R u1 Z37 1)⟩,⟨Z967,(R Z4903 u124 124),(R Z7665 u118 118),Z967⟩,⟨Z1828,(R Z5872 u124 124),Z1828,Z1828⟩,⟨Z2859,Z6642,Z2859,Z2859⟩⟩,⟨⟨(R u86 Z276 86),Z3990,(R (R Z7208 u82 82) u88 88),(R u86 Z276 86)⟩,⟨Z1168,Z5219,(R Z7768 u118 118),Z1168⟩,⟨(R u38 Z2034 38),Z6078,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3124,(R Z6765 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z459,Z4472,Z7331,Z459⟩,⟨Z1382,(R Z5457 u106 106),Z1382,Z1382⟩,⟨Z2355,Z6242,Z2355,Z2355⟩,⟨(R u63 Z3268 63),Z6866,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z706,Z4772,(R Z7535 u88 88),Z706⟩,⟨(R u90 Z1539 90),(R Z5697 u107 107),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2621 113),Z6459,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3548,Z6998,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z7134,Z88⟩,⟨Z984,(R Z5092 u100 100),Z7691,Z984⟩,⟨(R Z1919 u102 102),(R Z5947 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6695 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z4140,(R Z7234 u82 82),(R u79 Z335 79)⟩,⟨(R Z1203 u22 22),Z5257,Z7793,(R Z1203 u22 22)⟩,⟨Z2086,Z6119,Z2086,Z2086⟩,⟨Z3177,(R Z6796 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4548 u124 124),Z7380,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5489 u106 106),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6290,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,Z6890,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z734 15),Z4808,(R Z7556 u88 88),(R u15 Z734 15)⟩,⟨Z1606,(R (R Z5732 u106 106) u107 107),Z1606,Z1606⟩,⟨Z2666,Z6522,Z2666,Z2666⟩,⟨Z3593,(R Z7020 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z160,Z3832,Z7154,Z160⟩,⟨(R Z1021 u88 88),Z5135,Z7722,(R Z1021 u88 88)⟩,⟨(R u38 Z1937 38),Z5990,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2953 113),Z6724,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z374,(R Z4216 u100 100),(R Z7258 u82 82),Z374⟩,⟨(R u90 Z1271 90),(R Z5285 u106 106),Z7816,(R u90 Z1271 90)⟩,⟨Z2146,Z6159,Z2146,Z2146⟩,⟨Z3213,Z6820,Z3213,Z3213⟩⟩,⟨⟨Z618,Z4640,Z7473,Z618⟩,⟨Z1478,Z5600,Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R Z6361 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,(R (R Z6915 u82 82) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4846,Z7604,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5769 u100 100) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2713 49),Z6559,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3637,(R Z7044 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,(R Z7091 u88 88),(R u65 Z23 65)⟩,⟨Z941,(R Z4881 u124 124),Z7646,Z941⟩,⟨Z1791,(R Z5835 u124 124),Z1791,Z1791⟩,⟨(R u63 Z2824 63),Z6606,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3878,(R Z7185 u82 82),(R u65 Z225 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5180 u107 107),Z7751,(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2010,(R Z6035 u82 82),Z2010,Z2010⟩,⟨(R u127 Z3057 127),(R Z6748 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4352,(R Z7289 u82 82),(R u1 Z420 1)⟩,⟨Z1343,(R Z5437 u107 107),Z1343,Z1343⟩,⟨Z2331,(R Z6211 u82 82),Z2331,Z2331⟩,⟨(R u127 Z3248 127),Z6850,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z684,Z4753,(R Z7519 u88 88),Z684⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5656 u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2550 49),Z6418,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3500,Z6974,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,Z7119,(R u1 Z41 1)⟩,⟨Z972,Z5062,Z7672,Z972⟩,⟨Z1837,(R Z5887 u82 82),Z1837,Z1837⟩,⟨Z2872,Z6651,Z2872,Z2872⟩⟩,⟨⟨(R u86 Z290 86),Z4006,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u86 Z290 86)⟩,⟨(R Z1180 u88 88),Z5236,(R Z7774 u118 118),(R Z1180 u88 88)⟩,⟨(R u38 Z2042 38),Z6091,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z3137 63),Z6770,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4492 u107 107),(R Z7341 u118 118),(R (R Z483 u12 12) u26 26)⟩,⟨Z1392,Z5463,Z1392,Z1392⟩,⟨(R u38 Z2365 38),Z6255,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3292 127),Z6871,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z717,(R Z4777 u106 106),(R Z7539 u88 88),Z717⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5709 u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2632 113),Z6478,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3557,Z7005,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,Z7138,(R u1 Z104 1)⟩,⟨Z988,Z5099,Z7696,Z988⟩,⟨(R u38 Z1925 38),Z5959,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6703 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4164 u106 106),(R Z7238 u82 82),(R u79 Z344 79)⟩,⟨Z1235,(R Z5262 u107 107),Z7797,Z1235⟩,⟨Z2105,Z6131,Z2105,Z2105⟩,⟨Z3194,(R Z6802 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4561 u100 100) u106 106),(R Z7397 u118 118),(R u79 Z555 79)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R (R Z5497 u107 107) u124 124),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),Z6310,(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,⟨Z3357,Z6894,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),Z4826,(R (R Z7564 u88 88) u118 118),(R u79 Z748 79)⟩,⟨Z1624,(R Z5740 u107 107),Z1624,Z1624⟩,⟨Z2670,Z6534,Z2670,Z2670⟩,⟨Z3602,(R Z7025 u118 118),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3849,Z7159,(R Z165 u12 12)⟩,⟨(R Z1044 u22 22),(R Z5141 u106 106),Z7731,(R Z1044 u22 22)⟩,⟨(R u38 Z1941 38),Z5998,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2965,(R Z6729 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z378,Z4244,(R Z7264 u82 82),Z378⟩,⟨(R u90 Z1315 90),(R Z5293 u106 106),Z7822,(R u90 Z1315 90)⟩,⟨Z2156,(R Z6170 u82 82),Z2156,Z2156⟩,⟨(R Z3224 u118 118),Z6825,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4656 u106 106),(R (R Z7499 u88 88) u118 118),(R u15 Z630 15)⟩,⟨Z1483,(R Z5606 u124 124),Z1483,Z1483⟩,⟨(R u113 Z2534 113),(R Z6370 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,Z6925,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4852 u106 106),Z7611,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5774 u100 100) u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z6566,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,(R Z7049 u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z7100,(R u65 Z27 65)⟩,⟨Z951,(R (R Z4887 u106 106) u124 124),Z7651,Z951⟩,⟨(R Z1814 u100 100),(R (R Z5850 u106 106) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2840 127),Z6619,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R Z7195 u82 82),(R u65 Z233 65)⟩,⟨Z1133,(R Z5192 u124 124),Z7756,Z1133⟩,⟨(R Z2024 u111 111),Z6050,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3084,(R Z6754 u82 82),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z440 65),Z4366,(R Z7308 u88 88),(R u65 Z440 65)⟩,⟨Z1356,Z5443,Z1356,Z1356⟩,⟨(R Z2342 u111 111),(R Z6222 u82 82),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3253 127),Z6855,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,Z4760,(R Z7523 u88 88),Z692⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5665 u100 100) u106 106),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2575 113),Z6434,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3514,(R Z6980 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,Z7125,(R u1 Z45 1)⟩,⟨Z976,(R Z5067 u107 107),(R Z7683 u118 118),Z976⟩,⟨(R u38 Z1874 38),Z5907,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2881,Z6663,Z2881,Z2881⟩⟩,⟨⟨(R u15 Z305 15),(R Z4024 u106 106),(R Z7220 u82 82),(R u15 Z305 15)⟩,⟨Z1189,Z5244,Z7779,Z1189⟩,⟨(R Z2055 u48 48),Z6099,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u127 Z3153 127),(R Z6777 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4514 u100 100),Z7356,(R u90 (R u76 Z488 76) 90)⟩,⟨Z1401,(R Z5468 u100 100),Z1401,Z1401⟩,⟨(R Z2371 u48 48),Z6267,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3299 127),(R Z6879 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4782 u124 124),(R Z7546 u88 88),(R Z721 u80 80)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5714 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6487 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3572,Z7010,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,Z7144,(R u65 Z118 65)⟩,⟨Z1004,Z5116,Z7705,Z1004⟩,⟨(R u38 Z1929 38),Z5967,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2927 49),(R Z6711 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z356,(R Z4184 u124 124),(R Z7249 u82 82),Z356⟩,⟨(R Z1256 u26 26),Z5267,Z7802,(R Z1256 u26 26)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6139,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3198,Z6808,Z3198,Z3198⟩⟩,⟨⟨(R u76 Z599 76),(R Z4578 u100 100),Z7446,(R u76 Z599 76)⟩,⟨Z1453,Z5507,Z1453,Z1453⟩,⟨(R u49 Z2515 49),Z6326,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R Z6899 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z754 79),(R Z4831 u106 106),Z7587,(R u79 Z754 79)⟩,⟨Z1631,Z5751,Z1631,Z1631⟩,⟨(R (R Z2694 u100 100) u124 124),Z6541,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3615,Z7033,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3860,Z7167,(R u76 Z175 76)⟩,⟨(R u86 Z1051 86),Z5147,Z7737,(R u86 Z1051 86)⟩,⟨(R u38 Z1946 38),Z6006,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2987 u26 26),Z6735,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z386,Z4320,(R (R Z7270 u82 82) u118 118),Z386⟩,⟨(R u90 Z1321 90),(R Z5300 u107 107),(R Z7830 u118 118),(R u90 Z1321 90)⟩,⟨(R Z2214 u44 44),(R Z6186 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3228 u118 118),Z6829,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4672 u106 106),(R Z7503 u88 88),(R u79 Z647 79)⟩,⟨Z1493,(R (R Z5611 u100 100) u107 107),Z1493,Z1493⟩,⟨(R u113 Z2538 113),(R Z6379 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,(R Z6949 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z888 u26 26),(R Z4857 u124 124),Z7620,(R Z888 u26 26)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5780 u100 100),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2755,Z6575,Z2755,Z2755⟩,⟨Z3651,(R Z7054 u88 88),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37925 ok37925)
