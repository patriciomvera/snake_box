import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s26310 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 1044950569250865212) (lf 57349)) (node (lf 100617059360903) (lf 963883575726948376) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906463885) (lf 1004393985764278284) (lf 15906463885) (lf 15906463885)) (node (lf 16980484325) (lf 738665109706276872) (lf 16980484325) (lf 16980484325))) (node (node (lf 79174032212100) (lf 1335363) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538930286643) (lf 8855446047466539712540) (lf 33538930286643) (lf 33538930286643)) (node (lf 7852499013) (lf 90166329311268) (lf 7852499013) (lf 7852499013)) (node (lf 9298276040563618513076) (lf 8117333081340843999244) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1220629) (lf 102265520603180) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 900822184887795756) (lf 136901614297269) (lf 136901614297269)) (node (lf 12839492374438441861148) (lf 945860937054306354) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067245789) (lf 8560117993903508357140) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572181645) (lf 1135043458626453624) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 9298086864632337252424) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1062958376529264710) (lf 16443547813) (lf 16443547813)) (node (lf 3178765) (lf 9003001990056021557284) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3342685) (lf 9002956971651933814852) (lf 1597575)) (node (lf 1053937981793255562) (lf 117658213859356) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893198023) (lf 1004418175020449804) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 8707691939896383438856) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 119859854393368) (lf 13624369291) (lf 13624369291)) (node (lf 33538661720085) (lf 109963242962996) (lf 33538661720085) (lf 33538661720085)) (node (lf 712777) (lf 1062972118612672548) (lf 712777) (lf 712777)) (node (lf 16577650871) (lf 1098955282677465100) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 1135006073083625524) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 981897974504865836) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843423) (lf 1098983324787834936) (lf 1843423) (lf 1843423)) (node (lf 1007711) (lf 9002893894868871446548) (lf 1007711) (lf 1007711))) (node (node (lf 1826977) (lf 864776894657298456) (lf 1826977) (lf 1826977)) (node (lf 127008023060679) (lf 9298140915524447191126) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 1098989372571549770) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 891806189405831210) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 6715425576528734748700) (lf 11745452199) (lf 11745452199)) (node (lf 1974497) (lf 1004400583371014164) (lf 1974497) (lf 1974497)) (node (lf 1974509) (lf 9002902895471056437256) (lf 1974509) (lf 1974509))) (node (node (lf 11745222795) (lf 981874339434151964) (lf 11745222795) (lf 11745222795)) (node (lf 828761849185206420) (lf 109964048269376) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510157849) (lf 1004418176765280294) (lf 6510157849) (lf 6510157849)) (node (lf 9445854497302812360888) (lf 738671706776043540) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959660571) (lf 900825489529700416) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 9297996781644673400884) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 129757338239036) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 7748380198661611896868) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830161) (lf 16643981336) (lf 6509830161) (lf 6509830161)) (node (lf 57729259970569) (lf 1004393985495842824) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 1098999263142862940) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359023) (lf 882803388063383602) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 16107700368) (lf 8265006121918684200988) (lf 16107700368) (lf 16107700368)) (node (lf 761939) (lf 990873288258060308) (lf 761939) (lf 761939)) (node (lf 16846315731) (lf 9002677717688710758412) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187977) (lf 13825761358) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925158) (lf 131956025983066) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 1004418177033715754) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 8117333085738890510356) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129505521677) (lf 1117010366271782998) (lf 51129505521677) (lf 51129505521677)) (node (lf 516143) (lf 9298023806540972556346) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1044942872669577284) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 882795691481989156) (lf 17248952513) (lf 17248952513))) (node (node (lf 1351717) (lf 864791188308672536) (lf 1351717) (lf 1351717)) (node (lf 12175328513094792527882) (lf 990896930509520904) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 8707493781512778776584) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 1062950674377441336) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548869) (lf 3260747) (lf 1098999263142838332) (lf 548869)) (node (lf 1035927981531652258) (lf 1008923970718318616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1941725) (lf 1004403881369075724) (lf 1941725) (lf 1941725)) (node (lf 7584210991) (lf 9002749773083725561864) (lf 7584210991) (lf 7584210991))) (node (node (lf 109960827576454) (lf 89619861700624) (lf 109960827576454) (lf 109960827576454)) (node (lf 33538661834789) (lf 12080021548) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 1004410480049553444) (lf 1761367) (lf 1761367)) (node (lf 1135043461982748852) (lf 801717703512834060) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1946361877) (lf 113260637044780) (lf 1946361877) (lf 1946361877)) (node (lf 1116998273120780468) (lf 1135009369000722476) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980353243) (lf 1062954527366152242) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653533) (lf 891794094777925652) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990879889489084556) (lf 98965710602256) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1728707) (lf 8265123239698251857992) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1098987168514957382) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 9002812839971183280166) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335443) (lf 3473761) (lf 9003056050843736145988) (lf 1335443)) (node (lf 24741897609229) (lf 136349911810076) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695945) (lf 1044940126306500620) (lf 1695945) (lf 1695945)) (node (lf 1657395039200723048) (lf 945830694041911304) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 24740957921293) (lf 136350381572120) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337364) (lf 131953475846196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120967255) (lf 860285396503117862) (lf 8120967255) (lf 8120967255)) (node (lf 8121131113) (lf 8560172032700990390284) (lf 8121131113) (lf 8121131113))) (node (node (lf 5838921751) (lf 1135007172595253302) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078618) (lf 1008926169741606956) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 122608700391484) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 8707773011286746021908) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 1008892084880637976) (lf 1826971) (lf 1826971)) (node (lf 8486430125394151096454) (lf 9150593986731289870426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 1004423677276291154) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 1098971775351881770) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 8855247889082935050268) (lf 16040452263) (lf 16040452263)) (node (lf 16175079569) (lf 81370236289044) (lf 16175079569) (lf 16175079569)) (node (lf 2105585) (lf 8707854069482969071624) (lf 2105585) (lf 2105585))) (node (node (lf 1187857) (lf 1335340) (lf 1187857) (lf 1187857)) (node (lf 1098979476296204436) (lf 131954281152576) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1794139) (lf 1062954526560845862) (lf 1794139) (lf 1794139)) (node (lf 1153058410180968632) (lf 9002749779680795328532) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537361547) (lf 1135012670153392192) (lf 10537361547) (lf 10537361547)) (node (lf 35738221912093) (lf 9298059832039456702516) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892547) (lf 891820484734795844) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 7748398213060121411620) (lf 8658034785) (lf 8658034785))) (node (node (lf 15100813469) (lf 117653515894808) (lf 15100813469) (lf 15100813469)) (node (lf 110514274869385) (lf 1004403881100640264) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 1099005860212703327) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227955) (lf 1098976173398392882) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 63225878437907) (lf 7896107269240841109532) (lf 63225878437907) (lf 63225878437907)) (node (lf 6241804357) (lf 1062930883168428052) (lf 6241804357) (lf 6241804357)) (node (lf 8389599349) (lf 738667308729532428) (lf 8389599349) (lf 8389599349))) (node (node (lf 5570207763) (lf 14631329882) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 138553498501216) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1062972119015325738) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 6789203541226405904404) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 1080983770423492698) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 8265105217603160948794) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 1062972120760156228) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 1044925280483246116) (lf 3195139) (lf 3195139))) (node (node (lf 10773348927598900822020) (lf 864793387331960856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15772377291) (lf 1044909887320743944) (lf 15772377291) (lf 15772377291)) (node (lf 15772246187) (lf 6567707497755597504520) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 9002893914660080746552) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 7748524331441874059332) (lf 1106053)) (node (lf 1400875) (lf 1135026961187029016) (lf 1400875) (lf 1400875)) (node (lf 14832672909) (lf 1004410478438940684) (lf 14832672909) (lf 14832672909)) (node (lf 16175194319) (lf 7305676339897124077576) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033385995) (lf 1335320) (lf 5033385995) (lf 5033385995)) (node (lf 64324987412517) (lf 15033172012) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 909817291058266148) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 8117396131735627300876) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339626131) (lf 131952334995500) (lf 99516339626131) (lf 99516339626131)) (node (lf 136352328261812) (lf 981890277923356716) (lf 136352328261812) (lf 136352328261812)) (node (lf 15101304989) (lf 122607895019576) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606975708) (lf 1062930883168141332) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778273) (lf 136349106503696) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 9298276015816687157320) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 990902981514461258) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 9002893904764476096550) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3162467) (lf 9003002015344788996178) (lf 872488965)) (node (lf 59926403964941) (lf 837755296490553372) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101190345) (lf 1098955282677751820) (lf 15101190345) (lf 15101190345)) (node (lf 16175194349) (lf 1098953083654209544) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537246859) (lf 10940022812) (lf 10537246859) (lf 10537246859)) (node (lf 134702591025331) (lf 113261912113206) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120885273) (lf 105014501015590) (lf 8120885273) (lf 8120885273)) (node (lf 136905775554793) (lf 8707754992490189996044) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642887) (lf 927843788759089210) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 1135030259721961516) (lf 35738222026797) (lf 35738222026797)) (node (lf 876645) (lf 115455096930364) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 9002956945263654748180) (lf 2056439) (lf 2056439))) (node (node (lf 2214830105) (lf 12214255640) (lf 2214830105) (lf 2214830105)) (node (lf 4899528773) (lf 107764958093380) (lf 4899528773) (lf 4899528773)) (node (lf 13282196226605860044900) (lf 1062972121699680338) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 8707746001783609655338) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 16174817455) (lf 7084387479601361141788) (lf 16174817455) (lf 16174817455)) (node (lf 7718264915) (lf 891817739512496148) (lf 7718264915) (lf 7718264915)) (node (lf 7986896947) (lf 9003074032256896827400) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971784712) (lf 13087703092) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 138551887888456) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 1099000915765919782) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 7748380189865518874644) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 1008916280780783688) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810925) (lf 9150449851752004452406) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925283) (lf 1004413780731969604) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 6789203550022498926628) (lf 8657838145) (lf 8657838145))) (node (node (lf 303139) (lf 138546786959384) (lf 303139) (lf 303139)) (node (lf 15638012101) (lf 882780300131205128) (lf 15638012101) (lf 15638012101)) (node (lf 1925227) (lf 5460866824533992112136) (lf 1925227) (lf 1925227)) (node (lf 3473719) (lf 9003001997752602951730) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 102816619602099) (lf 9298059818845317169180) (lf 102816619602099) (lf 102816619602099)) (node (lf 5570600981) (lf 860278799299035172) (lf 5570600981) (lf 5570600981)) (node (lf 112434676557187077582389300) (lf 8707601870102859120652) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10403094675) (lf 16107724912) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 837768490630152236) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 122607492366386) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 8707664924895688933396) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663780156267462668) (lf 1080987068958376032) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601568) (lf 8265069192104676802624) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906709733) (lf 909835982755938374) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 8117450188125295378468) (lf 3293443) (lf 3293443))) (node (node (lf 125355399856260) (lf 1135009369000722456) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663173) (lf 1099000913752653832) (lf 1663173) (lf 1663173)) (node (lf 68727060930605) (lf 7305577260705321746440) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 891820483057057852) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3293529) (lf 9002920942854914785348) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 10469343260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 909832137485139980) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 8560090965708674318344) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 109964249595928) (lf 11476770955) (lf 11476770955)) (node (lf 64325524332597) (lf 98967723868206) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 990882084351082532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880279) (lf 945832893065166860) (lf 16577880279) (lf 16577880279))) (node (node (lf 98966516703378) (lf 837768497676632116) (lf 98966516703378) (lf 98966516703378)) (node (lf 94905178124558541550665754) (lf 927851479636181036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 909828286174543928) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 7748515297854340235284) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 10469212184) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 8265123242996786741326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 1044946171204460618) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 9002812842170206535722) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 9003056064037875679324) (lf 1409392645)) (node (lf 59927477723149) (lf 981870486713892892) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174932113) (lf 860278798225293332) (lf 16174932113) (lf 16174932113)) (node (lf 16175177961) (lf 8560172030501967134728) (lf 16175177961) (lf 16175177961))) (node (node (lf 3154255887) (lf 837759151358033948) (lf 3154255887) (lf 3154255887)) (node (lf 101716973625493) (lf 136351656640566) (lf 101716973625493) (lf 101716973625493)) (node (lf 991305) (lf 1004411579695415334) (lf 991305) (lf 991305)) (node (lf 141303956283577) (lf 9003074034455920082956) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3825410069) (lf 1080966176089964602) (lf 3825410069) (lf 3825410069)) (node (lf 33539064504349) (lf 7084369478396991160372) (lf 33539064504349) (lf 33539064504349)) (node (lf 106994141370981130044981282) (lf 122610311200828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 9003056024455457079316) (lf 2023663) (lf 2023663))) (node (node (lf 2214797329) (lf 13825064984) (lf 2214797329) (lf 2214797329)) (node (lf 4899528713) (lf 666607518017028104) (lf 4899528713) (lf 4899528713)) (node (lf 13282196226605860028488) (lf 1044957723861254236) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326247) (lf 8707908131370195288106) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 16107700398) (lf 9150422815860589019164) (lf 16107700398) (lf 16107700398)) (node (lf 981902380672499858) (lf 909808494965243924) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662547) (lf 666609714691473420) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940489) (lf 12886237248) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 123159664394326) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139035) (lf 1004410480452206634) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599003) (lf 6789167512429386874900) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 1117005970372755534) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 7379562422871689527354) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 990899682979577924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 8560090981101837107236) (lf 17249050817) (lf 17249050817))) (node (node (lf 1351843) (lf 1008905279020367896) (lf 1351843) (lf 1351843)) (node (lf 1044945627757707400) (lf 1004411577682149384) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7181262891) (lf 7231754255613330292744) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 882806686598266936) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8929043885775664726162) (lf 8265105201110486532124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761877) (lf 1004400584444756004) (lf 761877) (lf 761877)) (node (lf 139104933028021) (lf 6789167508031340363788) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161207443) (lf 16913031292) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 1135006070465789996) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389402717) (lf 891817741525762098) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672121417788) (lf 7305739396888977145876) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230797) (lf 1117024662070427760) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 9298167925027583557696) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443613413) (lf 990900776048754758) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 8117513238520078680100) (lf 3211529) (lf 3211529))) (node (node (lf 30239724199943) (lf 1135012667535654936) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832722117) (lf 738667311078342668) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091627) (lf 8707529810309797806088) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162439) (lf 1062957271447273532) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 1098993765584617532) (lf 90117)) (node (lf 127005875364007) (lf 981897974504865816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810629) (lf 860280996711710732) (lf 1810629) (lf 1810629)) (node (lf 1135039063399416036) (lf 7231862342004387381256) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 900799099506311300) (lf 89619861536784) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579237) (lf 9150593952646429409308) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241689621) (lf 122606552842276) (lf 6241689621) (lf 6241689621)) (node (lf 1135043461982863540) (lf 8560054939110678544396) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 15944596496403) (lf 105564055535660) (lf 15944596496403) (lf 15944596496403)) (node (lf 136902151184567) (lf 927843783054671916) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 990896933328093234) (lf 15101305051) (lf 15101305051)) (node (lf 139105067180253) (lf 8707691946493453205524) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 720662262378037388) (lf 9663873040) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1614019) (lf 8043744296414825070664) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1062958370959122502) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 8707908128071660404772) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3318163) (lf 8560280149878373056580) (lf 1204363)) (node (lf 1053944578863022218) (lf 119857237147676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16040714439) (lf 990896930777956364) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323242088) (lf 882780298319200264) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624500363) (lf 123156241842200) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299813) (lf 113261777895476) (lf 64325524299813) (lf 64325524299813)) (node (lf 991319) (lf 1098968476817285156) (lf 991319) (lf 991319)) (node (lf 2039929) (lf 7305793435686459179020) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 1135014320561684532) (lf 3691192343) (lf 3691192343)) (node (lf 138001260044443) (lf 1008919572671741996) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827035) (lf 1099000916973879352) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 8560181044298291658772) (lf 909407) (lf 909407))) (node (node (lf 1269911) (lf 927827290380009496) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 9150593984532266614870) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 1098989367538212938) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 990885382684377130) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 11745452175) (lf 6862999529118679597084) (lf 11745452175) (lf 11745452175)) (node (lf 1843345) (lf 828743699524943892) (lf 1843345) (lf 1843345)) (node (lf 17248952553) (lf 8560199052099731406856) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222791) (lf 1008895937198424092) (lf 11745222791) (lf 11745222791)) (node (lf 1098979476296319140) (lf 113262583201856) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120967193) (lf 990896932522786854) (lf 8120967193) (lf 8120967193)) (node (lf 1153058410315284664) (lf 7231862348601457147924) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6107144219) (lf 927847087293972544) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977645) (lf 8265006135112823734324) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876131) (lf 134148203995196) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 8117315080136474017828) (lf 8658067553) (lf 8658067553))) (node (node (lf 6510092321) (lf 16912449560) (lf 6510092321) (lf 6510092321)) (node (lf 7047028745) (lf 860280996443275272) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803273) (lf 1099000919389798492) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457327) (lf 990889780730888242) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 9150449837458353291292) (lf 1466419) (lf 1466419)) (node (lf 680005) (lf 1004423673115541524) (lf 680005) (lf 680005)) (node (lf 16846315699) (lf 6125057699778824273932) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 13826023502) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 138553095848026) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 1004423674591936554) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 8560054943508725055508) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 1117010368419266646) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 7896134307331279798330) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 1044957722250641476) (lf 7047258149) (lf 7047258149)) (node (lf 17248821441) (lf 891802890870947876) (lf 17248821441) (lf 17248821441))) (node (node (lf 10773132750418740527108) (lf 963870381587218456) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175328519691862294538) (lf 990866691188293640) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943787) (lf 9002641686692668473352) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 1098979471933276216) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 90119) (lf 3293515) (lf 1062977062656868412) (lf 90119)) (node (lf 1035923583015338118) (lf 1117010363385823256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1810573) (lf 122604942229516) (lf 1810573) (lf 1810573)) (node (lf 7449731119) (lf 6789167505832317108232) (lf 7449731119) (lf 7449731119))) (node (node (lf 109960827576452) (lf 837759150552727568) (lf 109960827576452) (lf 109960827576452)) (node (lf 33538661834773) (lf 12885426220) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839151175) (lf 891817740586237988) (lf 5839151175) (lf 5839151175)) (node (lf 2023543) (lf 8707664920497642422284) (lf 2023543) (lf 2023543))) (node (node (lf 3556974613) (lf 117658683621420) (lf 3556974613) (lf 3556974613)) (node (lf 1116998273120780468) (lf 900825483422728236) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832853149) (lf 1062972119552196658) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527069) (lf 909808493555843092) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990878240020267148) (lf 109960827043856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 9150593976835685220424) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1099000917913403462) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 1044926379994873894) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597587) (lf 3490145) (lf 9003074065242245660740) (lf 1597587)) (node (lf 59926403964965) (lf 138548935098396) (lf 59926403964965) (lf 59926403964965)) (node (lf 1843407) (lf 1044912086343999500) (lf 1843407) (lf 1843407)) (node (lf 1657395039200706664) (lf 990866690986704904) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887580933094851559428) (lf 136352529055768) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93091568025198314593222676) (lf 136351522422836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510272537) (lf 1004400584578973734) (lf 6510272537) (lf 6510272537)) (node (lf 66528306077753) (lf 8707745985290935238668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998013082) (lf 1135026961187029036) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12987084341976450695200) (lf 122608834625596) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 9002920916466635718676) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 1134992876326060056) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 9298167939321234718810) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 1044950569250971730) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227941) (lf 7305793452179133595690) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3260781) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971407) (lf 9297969746852769595420) (lf 131403384971407) (lf 131403384971407)) (node (lf 1080987069697294480) (lf 122605479100436) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1990771) (lf 9003001974662858768392) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 1597484) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 1062972118746890278) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 6789149498030877360148) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 927851485340483656) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311917) (lf 8265069185507607035956) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892515) (lf 1004411581708681284) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 8117333094534983532580) (lf 8658034753) (lf 8658034753))) (node (node (lf 12953329809) (lf 119852807585816) (lf 12953329809) (lf 12953329809)) (node (lf 15638012103) (lf 105012487749640) (lf 15638012103) (lf 15638012103)) (node (lf 1117020816129425608) (lf 1099005867393450088) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277107) (lf 9002893911361545863218) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 92487031319406406334308386) (lf 8043681221830785957916) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7852499027) (lf 1062972117538930708) (lf 7852499027) (lf 7852499027)) (node (lf 68727597867061) (lf 7231862344203410636812) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570256915) (lf 15033720928) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558581) (lf 138554572243056) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 860288695843356722) (lf 1810525) (lf 1810525)) (node (lf 70926889492573) (lf 801722101559345172) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85837127537679366701088780) (lf 1117012567442522202) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 8265123232001670463546) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1098986069003329604) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 1062939679261163556) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414894044026257412) (lf 900822184887795736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14698504331) (lf 1062954524547579912) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 6789068426640514777096) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 8117513249515194957880) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 8117459212916736180292) (lf 1138821)) (node (lf 32438747504683) (lf 1117015860944044056) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906414733) (lf 891817738975625228) (lf 15906414733) (lf 15906414733)) (node (lf 16175194287) (lf 8560054936911655288840) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 1597464) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412501) (lf 16107044908) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 1004413778584485924) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 8707691942095406694412) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626117) (lf 138549404860460) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 1008911876090232876) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 882806688410271800) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606910172) (lf 1098959680723976212) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 221199) (lf 864770297587662864) (lf 221199) (lf 221199)) (node (lf 47834058006599) (lf 8043744299713359953998) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 990902975072010314) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 9002956955159259398182) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 9003056058540317540434) (lf 1409359877)) (node (lf 33538124849165) (lf 864776894657429532) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174932169) (lf 1099000914021089292) (lf 16174932169) (lf 16174932169)) (node (lf 16175194345) (lf 7305793433487435923464) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537279629) (lf 13087506460) (lf 10537279629) (lf 10537279629)) (node (lf 99517816152213) (lf 117659958689846) (lf 99517816152213) (lf 99517816152213)) (node (lf 794697) (lf 882810541465698342) (lf 794697) (lf 794697)) (node (lf 136905775554745) (lf 9002956940865608237068) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429905047) (lf 963872585778118714) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 1135043453861691436) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 122609640030268) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 8707854076080038838292) (lf 2056431) (lf 2056431))) (node (node (lf 2214830097) (lf 12482723864) (lf 2214830097) (lf 2214830097)) (node (lf 57729259987013) (lf 860264503768612872) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 1099000918718709842) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211559) (lf 9002893906963499352106) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 16174669969) (lf 7379535384781250838556) (lf 16174669969) (lf 16174669969)) (node (lf 63227757748243) (lf 891794096455729172) (lf 63227757748243) (lf 63227757748243)) (node (lf 7718199347) (lf 6272559594774731063308) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971768328) (lf 12215148598) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 65424633258007) (lf 123159127523406) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733439179) (lf 860285396771553322) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 8707610881700160389140) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 1117002671837872200) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 8265069186607118663734) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990851) (lf 945863686705791044) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 801730897652367396) (lf 17249050873) (lf 17249050873))) (node (node (lf 319523) (lf 819754091852234776) (lf 319523) (lf 319523)) (node (lf 13490495625) (lf 1004410478170505224) (lf 13490495625) (lf 13490495625)) (node (lf 7315742795) (lf 6051162634893771505672) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 8707908135768241799218) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 133603213615283) (lf 7896134290838605381660) (lf 133603213615283) (lf 133603213615283)) (node (lf 7852417045) (lf 1004393987374891044) (lf 7852417045) (lf 7852417045)) (node (lf 139104933028083) (lf 6272640659568023879692) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013707411) (lf 16644333688) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 864790088797028396) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369947) (lf 882810542271004722) (lf 8389369947) (lf 8389369947)) (node (lf 68726792364093) (lf 9002812830075578630164) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736230924) (lf 1117015863829921888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705568800) (lf 9298086860234290741312) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443580645) (lf 1004413780866187334) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 8560172045895129923620) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682161262724) (lf 963875879145439256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1810635) (lf 666609717040283660) (lf 1810635) (lf 1810635)) (node (lf 13429788193594314408036) (lf 7748299118475156291592) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260741) (lf 945863679390810172) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 8117513256112264724548) (lf 1138823)) (node (lf 129205167055019) (lf 98966515908636) (lf 129205167055019) (lf 129205167055019)) (node (lf 43435743043599) (lf 909804096918732812) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 8707664918298619166728) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 113262784528408) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 100067638165556) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 1004423674189283364) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880247) (lf 990868890009960460) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966046916740) (lf 927848737702264884) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558541550600218) (lf 1008916274136809516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 1004418177973239864) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 8117450179329202356244) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 810733698323546136) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 9150593980134220103758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1062960575552520266) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 828755793951522858) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 9003074078436385194076) (lf 2483134469)) (node (lf 1433647) (lf 1008892084880769052) (lf 1433647) (lf 1433647)) (node (lf 1843401) (lf 1004393986301149204) (lf 1843401) (lf 1843401)) (node (lf 16175177961) (lf 8707745983091911983112) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301739535) (lf 864780749122306076) (lf 5301739535) (lf 5301739535)) (node (lf 134702591025317) (lf 138550679928886) (lf 134702591025317) (lf 134702591025317)) (node (lf 598041) (lf 909832139229970470) (lf 598041) (lf 598041)) (node (lf 136905641238713) (lf 6272631656766815633428) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3825475609) (lf 1080971125435793466) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 8264961099116549947444) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892581) (lf 127550328660028) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 9003074038853966594068) (lf 2023647) (lf 2023647))) (node (node (lf 4362346521) (lf 14362001432) (lf 4362346521) (lf 4362346521)) (node (lf 57729259986953) (lf 1004384089891045384) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803303) (lf 1062970471157170268) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162411) (lf 9003074050948594499626) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1543577607) (lf 3506545) (lf 1543577607) (lf 1543577607)) (node (lf 16107552912) (lf 9297996768450533867548) (lf 16107552912) (lf 16107552912)) (node (lf 1089988771729391762) (lf 1004413777510744084) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 7231790286609372577804) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940489) (lf 13087801408) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669491) (lf 131955757547606) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 891817740988891178) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 765693304540315668) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 1135020368882270286) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 7600923351756606799930) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 990899676537126980) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 9002812838871671652388) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368227) (lf 1080962874132037656) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 909832137216704520) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 7305541231908302716936) (lf 16040960235) (lf 16040960235)) (node (lf 3326269) (lf 891813885987225656) (lf 3326269) (lf 3326269)))) (node (node (node (lf 9740205138888510980100) (lf 3408255) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929061900174174208146) (lf 8265123215508996046876) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 958533) (lf 860288694903832612) (lf 958533) (lf 958533)) (node (lf 136905641205941) (lf 765688906493804556) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013756563) (lf 98966985670700) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 864791188308672556) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321693) (lf 891810589130145842) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 7453313349478921994260) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88521223348365) (lf 1135039058432458864) (lf 88521223348365) (lf 88521223348365)) (node (lf 565315) (lf 7896134315027861192776) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1004423676470984774) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 9002956954059747770404) (lf 3227913) (lf 3227913))) (node (node (lf 10846928735012479320070) (lf 963880277192015896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906463941) (lf 1004392886252634124) (lf 15906463941) (lf 15906463941)) (node (lf 16980484331) (lf 9002677715489687502856) (lf 16980484331) (lf 16980484331)) (node (lf 3211591) (lf 1098986069003108412) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 1044956066809086012) (lf 155653)) (node (lf 127005338427527) (lf 1008919572671741976) (lf 127005338427527) (lf 127005338427527)) (node (lf 1941701) (lf 860285394758287372) (lf 1941701) (lf 1941701)) (node (lf 1957999) (lf 8560027915313891016712) (lf 1957999) (lf 1957999))) (node (node (lf 900799099506311300) (lf 10939924496) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579221) (lf 9298167905236374257692) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852498965) (lf 882810541331480612) (lf 7852498965) (lf 7852498965)) (node (lf 1117027414004498612) (lf 8707628891700623392780) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 29139004465171) (lf 109962102112300) (lf 29139004465171) (lf 29139004465171)) (node (lf 136902151184565) (lf 1008908577555300396) (lf 136902151184565) (lf 136902151184565)) (node (lf 139103322218715) (lf 1004423675128807474) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719085) (lf 9002839851673342902292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117288054694580748428) (lf 85771570872336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 8265105225299742343240) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1062972120894373958) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 9003074047650059616292) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3375457) (lf 9003002007648207601732) (lf 1335435)) (node (lf 8633913991695749628042) (lf 123155772080156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893165199) (lf 990868890211549196) (lf 13893165199) (lf 13893165199)) (node (lf 1657386792662171752) (lf 891787497708158984) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7453250302387237781643) (lf 123158389325848) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299797) (lf 117659824472116) (lf 64325524299797) (lf 64325524299797)) (node (lf 712729) (lf 1099000915631702052) (lf 712729) (lf 712729)) (node (lf 8121147497) (lf 7748515293456293724172) (lf 8121147497) (lf 8121147497))) (node (node (lf 5838675991) (lf 837769597188259894) (lf 5838675991) (lf 5838675991)) (node (lf 855786745484361882) (lf 1008923970718318636) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827031) (lf 107764957872188) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 9002902902068126203924) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 963856087935844376) (lf 1269903) (lf 1269903)) (node (lf 8486466157489772093634) (lf 9298167937122211463254) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870068535266164902) (lf 1099000918181838922) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 1044928579018129450) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 7084360458003596869660) (lf 16040452267) (lf 16040452267)) (node (lf 1974417) (lf 1004403881905946644) (lf 1974417) (lf 1974417)) (node (lf 17248952553) (lf 8117513223126915891208) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892968591) (lf 1080953531236483100) (lf 13892968591) (lf 13892968591)) (node (lf 1098979476296319124) (lf 117660629778496) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120770585) (lf 1004423674323501094) (lf 8120770585) (lf 8120770585)) (node (lf 1121531563521933496) (lf 8560027921910960783380) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6107389979) (lf 1008911880586788928) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977629) (lf 9150449850652492824628) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 134155384815676) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 765702100633337892) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805813393) (lf 98959536521240) (lf 10805813393) (lf 10805813393)) (node (lf 13490512069) (lf 860285394489851912) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063176) (lf 1062977068226936936) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506479) (lf 1044932977064640562) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3277175) (lf 10134560903) (lf 10134560903)) (node (lf 32439284441139) (lf 9298023790048298139676) (lf 32439284441139) (lf 32439284441139)) (node (lf 958547) (lf 1044916484390510612) (lf 958547) (lf 958547)) (node (lf 16309182643) (lf 6272631652368769122316) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 14362632278) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 131956428636256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 1044940128319766570) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 8707628896098669903892) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 1008926174237950042) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 8265069188806141919290) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 1062957277017636932) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 945846087204700196) (lf 3162371) (lf 3162371))) (node (node (lf 10773348927599370608674) (lf 1008906378532012056) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 99740291233317385788735498) (lf 1004423672310235144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 6051198663690790535176) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 7748515317645549535288) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 1099005860212703292) (lf 155659)) (node (lf 1035927981061849222) (lf 1135024762163740696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1941645) (lf 882810539720867852) (lf 1941645) (lf 1941645)) (node (lf 16175194347) (lf 765686707470549000) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 864780748316999696) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299827) (lf 13422362668) (lf 64325524299827) (lf 64325524299827)) (node (lf 7986667591) (lf 891802892548751396) (lf 7986667591) (lf 7986667591)) (node (lf 8121147447) (lf 9002812825677532119052) (lf 8121147447) (lf 8121147447))) (node (node (lf 3557007381) (lf 119857706909740) (lf 3557007381) (lf 3557007381)) (node (lf 136351858475188) (lf 927847081589604396) (lf 136351858475188) (lf 136351858475188)) (node (lf 139103053766813) (lf 1098983324385181746) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 990873288056471572) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990879889489035404) (lf 123154966773776) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940559313576148996) (lf 9298167929425630068808) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274535) (lf 945866978798223434) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 1062940778772791334) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 9003056051943247773766) (lf 7158066364012550996100)) (node (lf 33538124898317) (lf 810733698323677212) (lf 33538124898317) (lf 33538124898317)) (node (lf 1974479) (lf 1062954524816015372) (lf 1974479) (lf 1974479)) (node (lf 132507192107241) (lf 1044909887320457224) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887652990688889487364) (lf 138549404860440) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716973740197) (lf 138550545711156) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120885321) (lf 860288695038050342) (lf 8120885321) (lf 8120885321)) (node (lf 8121131065) (lf 9002893890470824935436) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429642899) (lf 864793393975787578) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 1080987063388209196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 111057050353724) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 8117513229723985657876) (lf 2105567) (lf 2105567))) (node (node (lf 1826967) (lf 360472) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 9298276025712291807322) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 1044957723190165586) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 7748515309948968140842) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 7084369465202851627036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 882786897200971796) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 8707908112678497615880) (lf 7852679251) (lf 7852679251))) (node (node (lf 18143082815497) (lf 11678277678) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772796967) (lf 123158724870216) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 1098983323579875366) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615723) (lf 747678906030800916) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698127515) (lf 963880284506996808) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 8265123228703135580212) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 909834889686761540) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 8560054952304818077732) (lf 8657969249) (lf 8657969249))) (node (node (lf 15101075617) (lf 123151745122328) (lf 15101075617) (lf 15101075617)) (node (lf 13490512009) (lf 122604673794056) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664621465800) (lf 1099008059235991647) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3424565) (lf 9002920932959310135346) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 8265042150715703230492) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241804309) (lf 1098983322371915796) (lf 6241804309) (lf 6241804309)) (node (lf 8121131061) (lf 8117306059743079727116) (lf 8121131061) (lf 8121131061))) (node (node (lf 5570453523) (lf 15033983072) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813337) (lf 864786790262095916) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321755) (lf 1004403883919212594) (lf 6510321755) (lf 6510321755)) (node (lf 68727329366109) (lf 7231925398996240449556) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280084) (lf 1135026965952036954) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 9298167921729048674362) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 1099000917779185732) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 1098968476816998436) (lf 3227907) (lf 3227907))) (node (node (lf 98967120789636) (lf 963872580610506776) (lf 98967120789636) (lf 98967120789636)) (node (lf 129207314800843) (lf 1062972116733624328) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722712109) (lf 666607515668217864) (lf 62129722712109) (lf 62129722712109)) (node (lf 3178821) (lf 9002956965054864048184) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 8560181070686570725444) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1135030259721961496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906611341) (lf 891789698409218060) (lf 15906611341) (lf 15906611341)) (node (lf 16040943823) (lf 8707628889501600137224) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 107214597963800) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286629) (lf 16643981356) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 1004418176631062564) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130775) (lf 882782497342455820) (lf 16712130775) (lf 16712130775))) (node (node (lf 810733704834072708) (lf 1008913530592428078) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064487979) (lf 1116998268757737516) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 1004410481391730744) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703836) (lf 7305793440084505690132) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 778267) (lf 9150485859658302554128) (lf 778267) (lf 778267)) (node (lf 98531217821735768226848834) (lf 8265105228598277226574) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577798375) (lf 1004423676739420234) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 801734196187250730) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 9003074072938827055186) (lf 2483101701)) (node (lf 59927477723173) (lf 900805692213264412) (lf 59927477723173) (lf 59927477723173)) (node (lf 16175079631) (lf 738671709124853780) (lf 16175079631) (lf 16175079631)) (node (lf 16175194345) (lf 7748515291257270468616) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537246853) (lf 89620667007004) (lf 10537246853) (lf 10537246853)) (node (lf 134702322573477) (lf 123157516910646) (lf 134702322573477) (lf 134702322573477)) (node (lf 991329) (lf 882796792805621798) (lf 991329) (lf 991329)) (node (lf 136905775456441) (lf 8560280119092047478796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963870385950048390) (lf 981886984287633466) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311931) (lf 6715425586424339398702) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 120959097602108) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 9003001981259928535060) (lf 2056415) (lf 2056415))) (node (node (lf 4362346525) (lf 12885426200) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 630578720997998600) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 1044956072647655516) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260711) (lf 8560181056392919564330) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 16174817425) (lf 7600896313666168111132) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020456222074355730) (lf 1004411578487455764) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896691) (lf 6567707499954620760076) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956877) (lf 12483584058) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 138552290541646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 882810541734133802) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 9002758786880050085908) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 1008919579315667022) (lf 14698111115) (lf 14698111115)) (node (lf 68723570745373) (lf 9298086854736732602422) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990819) (lf 945863680263340100) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 7231925407792333471780) (lf 17249050865) (lf 17249050865))) (node (node (lf 352291) (lf 864790088797028376) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 891817738707189768) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 6272523563778688778248) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 9003056040948131495986) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 6863008549520194945170) (lf 8265069172313467502620) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 761925) (lf 860280998322323492) (lf 761925) (lf 761925)) (node (lf 139104664576181) (lf 747674507984289804) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161191059) (lf 16644595832) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 900818886352863276) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869853) (lf 882803389875388466) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419772) (lf 828743699323617300) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86322065875085) (lf 1117015865977405536) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526433) (lf 8265105220901695832128) (lf 12953526433) (lf 12953526433)) (node (lf 15638241477) (lf 1004418178912763974) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 8707745998485074772004) (lf 3326211) (lf 3326211))) (node (node (lf 1026919682161262724) (lf 1008911876090232856) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1941707) (lf 1004384090159480844) (lf 1941707) (lf 1941707)) (node (lf 13429734148749317144620) (lf 8117233999950018412552) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293509) (lf 990899676335603772) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 8560235113882099269700) (lf 1204359)) (node (lf 837765199679471754) (lf 109961632350236) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339945998) (lf 945860934504169484) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040714415) (lf 9002812823478508863496) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 117658683621400) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 102266661453876) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 1044940127917113380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 1044912086343712780) (lf 16577781975) (lf 16577781975))) (node (node (lf 810733704834072708) (lf 1008913530995081268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816351084699) (lf 1117002666804314156) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 1004423675531460664) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 8560172037099036901396) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 819740897712504856) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 9298167932724164952142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 1062960569982378058) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 8707691958588081111082) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 9003074085033454960744) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 1116978477548273692) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1974473) (lf 765693306889125908) (lf 1974473) (lf 1974473)) (node (lf 17248952557) (lf 9002893888271801679880) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 927831143905607708) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025301) (lf 109963645616186) (lf 134702591025301) (lf 134702591025301)) (node (lf 991257) (lf 909818390569893926) (lf 991257) (lf 991257)) (node (lf 141303956185273) (lf 6567779561946705330196) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3825410057) (lf 1135009371618508858) (lf 3825410057) (lf 3825410057)) (node (lf 33539064438813) (lf 9150404814656219037748) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 129755190755388) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 6272640672762163413028) (lf 2023615) (lf 2023615))) (node (node (lf 6509830169) (lf 15033171992) (lf 6509830169) (lf 6509830169)) (node (lf 7047028805) (lf 860277697908342792) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 1062970465587028060) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244331) (lf 828760191998033970) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3539313) (lf 2617319431) (lf 2617319431)) (node (lf 131954281660560) (lf 7379562406379015110684) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970752647314) (lf 945837291984273428) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880275) (lf 7748299120674179547148) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715085) (lf 13423108168) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 138552827412566) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 1004411579963850794) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 7231889370199221420052) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 1008923975214694486) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 8265006138411358617658) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 1004423676336767044) (lf 7315726437) (lf 7315726437)) (node (lf 17249018081) (lf 828752495416639524) (lf 17249018081) (lf 17249018081))) (node (node (lf 1400995) (lf 1116991671687872536) (lf 1400995) (lf 1400995)) (node (lf 12175328519692063694914) (lf 909801897895477256) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 8117197971152999383048) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 990893079265771576) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 3473791) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8929061901273685835922) (lf 9150566931048665137180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 565269) (lf 1004403882979688484) (lf 565269) (lf 565269)) (node (lf 139104664461493) (lf 7231889365801174908940) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161240211) (lf 107214463729708) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 1116992771199516716) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057693) (lf 1004411580500721714) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 7748461254658811691028) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506840682645) (lf 1135039060579942512) (lf 121506840682645) (lf 121506840682645)) (node (lf 581699) (lf 8043708267617806041160) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1044943978019749958) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 8560280132286187012132) (lf 3293449) (lf 3293449))) (node (node (lf 10847144907794593103878) (lf 1008916274136809496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624713357) (lf 860278797688422412) (lf 13624713357) (lf 13624713357)) (node (lf 139104396091621) (lf 6272631650169745866760) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227975) (lf 1044943972181000252) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 1062970465587003452) (lf 286725)) (node (lf 819750800901554310) (lf 1135020364117164056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613965) (lf 1004400582834143244) (lf 1613965) (lf 1613965)) (node (lf 7584211023) (lf 8707601867903835865096) (lf 7584211023) (lf 7584211023))) (node (node (lf 109960357789828) (lf 13087408144) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864371) (lf 9298275991627431346204) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852302357) (lf 882795693293994020) (lf 7852302357) (lf 7852302357)) (node (lf 1135041812513980596) (lf 9002776796880513089548) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29139004497941) (lf 109964249595948) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565532897460) (lf 1116994970222805036) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709890977949) (lf 1044940128856637490) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719069) (lf 882786895388966932) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489084564) (lf 9664036880) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663171) (lf 9150548940839411433544) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1098987173548294214) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 765703200144965670) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3408225) (lf 8707908145663846449220) (lf 1597579)) (node (lf 33538124898341) (lf 131951865233436) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 1004423672578670604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723052) (lf 909801896486076424) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1155085) (lf 131954482479128) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 123157382692916) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510272585) (lf 860280998456541222) (lf 6510272585) (lf 6510272585)) (node (lf 70926621122665) (lf 8117450174931155845132) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838659603) (lf 1116999922186387510) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998078634) (lf 1117010363385823276) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827023) (lf 107758515421244) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 8560199058696801173524) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 981870486713761816) (lf 1564827) (lf 1564827)) (node (lf 7896134315035445444742) (lf 8855446081551400173658) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 990907373118521426) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 1062942977796046890) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (node (lf 11745419407) (lf 8264952078723155656732) (lf 11745419407) (lf 11745419407)) (node (lf 16175079625) (lf 81368088805396) (lf 16175079625) (lf 16175079625)) (node (lf 1974505) (lf 9002956938666584981512) (lf 1974505) (lf 1974505))) (node (node (lf 7600842263877932630150) (lf 1116999920441557020) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098977826827436180) (lf 123158187999296) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691900407449786056728) (lf 1044940128051331110) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 1153058410315186360) (lf 8707601874500905631764) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537361555) (lf 1080969474624847936) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311925) (lf 9298023803242437673012) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 891820491177246788) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 7231889378995314442276) (lf 8658034801) (lf 8658034801))) (node (node (lf 12953329821) (lf 109955994976280) (lf 12953329821) (lf 12953329821)) (node (lf 128106595147973) (lf 1004400582565707784) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621465828) (lf 1062977062656868447) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162419) (lf 1062947375842558002) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 63225610018867) (lf 7600959364060951412764) (lf 63225610018867) (lf 63225610018867)) (node (lf 679957) (lf 1044957719029415956) (lf 679957) (lf 679957)) (node (lf 2007157) (lf 6567779557548658819084) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 14631067738) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 136354475212896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 1062954526829281322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 9002776801278559600660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 1008926176385433690) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 9298086856935755857978) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 1062957271447494724) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 990882084149493796) (lf 3187075) (lf 3187075))) (node (node (lf 10773348923200854310916) (lf 1116992771199516696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698537163) (lf 1044940126038065160) (lf 14698537163) (lf 14698537163)) (node (lf 16846250155) (lf 6124985639985762959368) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 8117450199120411656248) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 1099008059235991612) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1008926169741606936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906611397) (lf 882782499154460684) (lf 15906611397) (lf 15906611397)) (node (lf 16175194343) (lf 7231889363602151653384) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 900809545336029200) (lf 5033271307) (lf 5033271307)) (node (lf 29140480991253) (lf 14362001452) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 1004411579561197604) (lf 65426781003799) (lf 65426781003799)) (node (lf 113038991888536552793096246) (lf 828739301277106188) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 83417800140907063963435012) (lf 123156241842220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136352328261814) (lf 963875879145439276) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980386013) (lf 1099000916571226162) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606975724) (lf 1044916484390223892) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 270363) (lf 131951059927056) (lf 270363) (lf 270363)) (node (lf 1026930679425286276) (lf 9150666034429723279432) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798663) (lf 1004418179181199434) (lf 7986798663) (lf 7986798663)) (node (lf 3490065) (lf 7748515307749944885286) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3539297) (lf 8560280157574954451026) (lf 1089541)) (node (lf 59927477723179) (lf 819740897712635932) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695889) (lf 1062926485121916940) (lf 1695889) (lf 1695889)) (node (lf 16175194349) (lf 1062924286098374664) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887652997285959254020) (lf 138551552344088) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101716973740181) (lf 105565330604086) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839069209) (lf 1004403883113906214) (lf 5839069209) (lf 5839069209)) (node (lf 8121032761) (lf 8560181039900245147660) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282159239) (lf 900822190994817082) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026805) (lf 1117015860944044076) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 115461539381308) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 8560235087493820203028) (lf 2105535) (lf 2105535))) (node (node (lf 8191210140627507527822) (lf 12080021528) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1646665) (lf 9298276029010826690656) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 1062964973599031378) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326245) (lf 8560172049193664806954) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3342701) (lf 11074117765) (lf 11074117765)) (node (lf 12953444497) (lf 7600878299267658596380) (lf 12953444497) (lf 12953444497)) (node (lf 6107619411) (lf 1004410478975811604) (lf 6107619411) (lf 6107619411)) (node (lf 7852679219) (lf 9003056017858387312648) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784716) (lf 12080930868) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 30239992635415) (lf 136352864600136) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 1098969576328912934) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 7231871355800711905300) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 1008916278633300040) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 8265006136212335362102) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925315) (lf 909834883244310596) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 8707628904894762926116) (lf 8657969217) (lf 8657969217))) (node (node (lf 1335331) (lf 136347495268376) (lf 1335331) (lf 1335331)) (node (lf 128106595147913) (lf 882810539452432392) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621449416) (lf 1099008066416705644) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522869) (lf 9002956961756329164850) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 92487031319405306755432466) (lf 9150485866255372320796) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852417093) (lf 1099000914557960212) (lf 7852417093) (lf 7852417093)) (node (lf 8389566517) (lf 8560027917512914272268) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 16107462768) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 819754091852234796) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 105015306321970) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 8560090972305744085012) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280076) (lf 1080987066810892384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 7896134310629814681664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 909835989198389318) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 7748515306650433257508) (lf 3285391) (lf 3285391))) (node (node (lf 125356406513826) (lf 1008908577555300376) (lf 125356406513826) (lf 125356406513826)) (node (lf 8634058124478159274122) (lf 1098953083654496264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722662957) (lf 7231790284410349322248) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195205) (lf 9003056044246666379320) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 9002902928456405270596) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 1135043453861691416) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1062970471896088716) (lf 1004411577950584844) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943791) (lf 9002776794681489833992) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 105564055535640) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286613) (lf 16912449580) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 990896932388569124) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130743) (lf 909804095509331980) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771907383428) (lf 1116999921649516590) (lf 85771907383428) (lf 85771907383428)) (node (lf 67624059232307) (lf 1135012667535654956) (lf 67624059232307) (lf 67624059232307)) (node (lf 1135030266232520860) (lf 1004411580903374904) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609204256988) (lf 7453367392674450538516) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 86441664369572614215221262) (lf 8265069165716397735952) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98530627489893313900199942) (lf 9298122896727891165262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257863) (lf 1044946177043005514) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 8707664936990316838954) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3260771) (lf 8707908158857985982556) (lf 4630585349)) (node (lf 59926403915789) (lf 927827290380140572) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101190289) (lf 1004392886789505044) (lf 15101190289) (lf 15101190289)) (node (lf 1974511) (lf 8117450172732132589576) (lf 1974511) (lf 1974511))) (node (node (lf 702640716170477700) (lf 810737553593761820) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702322573461) (lf 131953610063926) (lf 134702322573461) (lf 134702322573461)) (node (lf 794649) (lf 1004410480183771174) (lf 794649) (lf 794649)) (node (lf 141303956283625) (lf 8707908114877520871436) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1677893641) (lf 1008908582051905594) (lf 1677893641) (lf 1677893641)) (node (lf 33539064504365) (lf 6863008549512073887796) (lf 33539064504365) (lf 33539064504365)) (node (lf 942187) (lf 120952655151164) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 8707908119275567382548) (lf 2056383) (lf 2056383))) (node (node (lf 6509830173) (lf 13422362648) (lf 6509830173) (lf 6509830173)) (node (lf 7047028807) (lf 1004379691844468744) (lf 7047028807) (lf 7047028807)) (node (lf 13282196226605860044872) (lf 1044956066809110620) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3309863) (lf 8707854088174666743850) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 12886327440) (lf 8264979100320919928860) (lf 12886327440) (lf 12886327440)) (node (lf 1089990970954113218) (lf 909832138022010900) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846332147) (lf 6789068428839538032652) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187983) (lf 13087752250) (lf 1187983) (lf 1187983)) (node (lf 101717107957927) (lf 119861129461846) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 882798991828877354) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 6567806583544469602324) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 1080977173353726030) (lf 14698373275) (lf 14698373275)) (node (lf 95507501207548606221221916) (lf 9298276005921082507318) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1597603) (lf 1004418178778546244) (lf 1597603) (lf 1597603)) (node (lf 17249050849) (lf 7748434241857140441124) (lf 17249050849) (lf 17249050849))) (node (node (lf 417827) (lf 963869282075574296) (lf 417827) (lf 417827)) (node (lf 15638012041) (lf 891787499385962504) (lf 15638012041) (lf 15638012041)) (node (lf 8255266891) (lf 630578718649188360) (lf 8255266891) (lf 8255266891)) (node (lf 3473723) (lf 9003074055346641010738) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929061901273753084066) (lf 9298086840443081441308) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 958557) (lf 860285396368900132) (lf 958557) (lf 958557)) (node (lf 139104933028069) (lf 8707610877302113878028) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 1008905279020367916) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 1004410480989077554) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 7231952420594004721684) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 1135030264486920288) (lf 121506572230805) (lf 121506572230805)) (node (lf 17248559289) (lf 8265123235300205346880) (lf 17248559289) (lf 17248559289)) (node (lf 15638241445) (lf 990900782491205702) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 9002893903664964468772) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 1116998268757737496) (lf 1368103) (lf 1368103)) (node (lf 1663117) (lf 860277698176778252) (lf 1663117) (lf 1663117)) (node (lf 13429788191944845590572) (lf 8559955857719852957704) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3342661) (lf 1044942872669356092) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 8707809066472044118084) (lf 1335431)) (node (lf 1053944579064422562) (lf 113260167282716) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339913230) (lf 945832893937762316) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855513644349823500462) (lf 828737102253850632) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 117660831105048) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864341) (lf 105565196386356) (lf 64325255864341) (lf 64325255864341)) (node (lf 794711) (lf 1062954526426628132) (lf 794711) (lf 794711)) (node (lf 16577781943) (lf 1062926485121630220) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966516703364) (lf 1080971125033140276) (lf 98966516703364) (lf 98966516703364)) (node (lf 138001260109995) (lf 1135017065582231596) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 1062972119954849848) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 8707745989688981749780) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 837755296490422296) (lf 1564833) (lf 1564833)) (node (lf 118211393167559) (lf 8265123247394833252438) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 1062972121162809418) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 882798990016872490) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 1134992876326191132) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1646737) (lf 1004396185324437524) (lf 1646737) (lf 1646737)) (node (lf 17248952557) (lf 8560181037701221892104) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745239183) (lf 963877533110681628) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 123157785346106) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120967241) (lf 945860936248999974) (lf 8120967241) (lf 8120967241)) (node (lf 1153058410315284712) (lf 6789140490831622602772) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1269787) (lf 1135014320964337722) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 7084387492795500675124) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 129749620613180) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 7231871364596804927524) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346513) (lf 16107044888) (lf 4362346513) (lf 4362346513)) (node (lf 4899512329) (lf 1004392885984198664) (lf 4899512329) (lf 4899512329)) (node (lf 136905372803301) (lf 1062972122370768988) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309867) (lf 9002839868166017318962) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 4764803079) (lf 4764803079)) (node (lf 131954281660560) (lf 7600923335263932383260) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 1004418175557320724) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 8707529812508821061644) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187981) (lf 13423370312) (lf 1187981) (lf 1187981)) (node (lf 135802102669479) (lf 123159932829786) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407790235) (lf 909832139498405930) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 7453250299084138692628) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143888187405) (lf 1008923977362178134) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 9150449853951027707962) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 1044942878508122180) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 9002839860469435924516) (lf 17249018049) (lf 17249018049))) (node (node (lf 1466531) (lf 1135006070465789976) (lf 1466531) (lf 1466531)) (node (lf 12175256455500754599946) (lf 1004418174752014344) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726091) (lf 8559919828922833928200) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 1044936275599523896) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110510650499207) (lf 3506559) (lf 110510650499207) (lf 110510650499207)) (node (lf 1482805) (lf 9298140883638609985564) (lf 1482805) (lf 1482805)) (node (lf 958485) (lf 105014366797860) (lf 958485) (lf 958485)) (node (lf 1135043461982863588) (lf 7305676342096147333132) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 100066497314860) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719541) (lf 864793387331960876) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369885) (lf 909832140035276850) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245805) (lf 8117396136133673811988) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506840682637) (lf 1135043456478969976) (lf 121506840682637) (lf 121506840682637)) (node (lf 614467) (lf 8265069196502723313736) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1044943972181205062) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 8707854084876131860516) (lf 3326217) (lf 3326217))) (node (node (lf 10847144912192639614982) (lf 1117002666804314136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906611403) (lf 747674510333100044) (lf 15906611403) (lf 15906611403)) (node (lf 16980517101) (lf 6789140484234552836104) (lf 16980517101) (lf 16980517101)) (node (lf 3293511) (lf 1044946171204288572) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p26310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e4e0a581829da33b447c9515984860274110515780e6168c1d640c383be1b6c36a827c8183030c060802ca2ab00642a081f09f1f119423f847b1e31116e1c4845a9da3455476884871f1d4556239846f1d9d454e0ec8049225614ec0f8515183b2166483480110419453e0a0816ca29b11cc80d514b890e11cc80e482f836e20bc0b6879d8fd61e728a4c6db064d0e3e025838ea28b12f425a84a31411183e307860d0ab10bf617e89b505e626c217ec2fd05ea2aba6fad1451bea059c0b48dd09beb37d40b18ddca28f16642e351459bda375c0b28e2aa287019c8a0c047010144fe2be81f0a27b092431a82589c8b160c7224b079e42119c8104ab99e6a4094238903094c71ca4398870c88b7199422d4a599572270251ecb0714c629641988a3ca277149434e83a109353e4e76a8f9308e23e425afcc6f1b6611c46b6445b81fe116a583cb5f162a0ccc5835139809a022a89bc54900420832194c36506512b2e024806701012ae656582f1157144d607a845ca26700640108080a263011c08b912f803a0202896cc9b08c23252895c067041944a6291852508ad449e2d0859d0e7d09b60eb826c96bf0cf41a48b5ea24b0e2407a845aa2471b6c19450d18eaa43421bcc75906f144861c4845aa23f162c02f85b500fa4476421877d90461df288dc1db0b32082283ec6290f8341f43e05119817208fa88bc1c50a2a444a195c365065544561b286db0655444e0a58188a22317a40518222a09f15842da4e0b8c36185c2ac4b4583aa023410b4b3da09e0f6259cc4c51709277625884ab095e2e2a4e9ce0b026e3b6217cc2f913a6277459c82fd1679277617882f51689274e17c89dd13a60bcc4ea510f8e621c9c3634e4b83aa024c10b47f590461fd20f9c58300ae07ca3c9c8230f2507b602781ec9c8b015c0f84e379c8a392c2378e36a21b14f429f86e693cf168c4f3510b8ae2166487147378e6e1ccc398820305ce06ac126510986c61d8c0e68378a20f1d6438951058c120d8405c823c90ab21bc438885486e31d0c1ad81c306960dc2881c6090be2189a880c74506dd43fe28c874d0a5543c60ec82bf21e141b62b2906ca1fb41d43d350fba1c61d4c39f50f9870a149c29283aca1ef1ad435e873ea1eb024c10a47c790d21f1a879c1d9057243c602981f2a1df43bc2b68569205543be7ba85651eed43b607f845e85ab0d7c16a47798ef21fba869c35b21a543ae01b838ca1d321e43e0416b8a3214ac0b590e7904e1e5e4388796a1cb41f440750e38dae1b542ac420b83b6082a4f3c1db13cd43861b18378a1bf15cc35d85c6a1bb1b642868712a1b7182431450d98a32070c869852b0fce20ae416882aa1af15dc86ac04f03e1434e0e1837286331b4c0a28318a1a3183439f50cf8a460d94372873e831b199407f82788317062c0cc818ca17714e485d85f6a19b158c0f450cb8b2201841cd50c980f621ae3d4877990d61de2042c0db07ae0212863c2a3046a07aa862c23b0192096a364c6db0e7d1b1636487290d89430e42487aaa183056c08a50bf8dda17da85ec5410a760f341d450bb908e21a441850b983a200ec11b81eaa16f174c2fa50b583a20a8c11381eaa167175411885f4a163038404050af81b60202856c0b702ea05ec0d750ab871a17dc854c7f11093218c42450a7845641123b9c7f50ee61eb4822509b808a426a852c6a102660b8a851c0e1010942863d390449007200c43487eca13f006c0098084a13b200c43487a683cf00f40ea82290ade079a84dc0db010542660c08116a12f198c372827aa12b1a840998498a127200c4348780a1231ac435b873e823f15dc0f74119823e005408c408b813202da044c08b00220222847d077022942362e985f6a1173c4c15d8ef4a1131b8c1935071800e00148385087813209041105085822a008c83b80dd016d41de07880ef035d1ec683b87b0a107149c30e84268e2f08bc7a547158e2a1c9c38b5081885226e2826c1df056e4132838c64f04d91ee611790708eef1ddc3dc507f8f6e1ffe41187fea0c3090412d47bba0c21eea83ec87910a51fe643488028ecf1d9c3fc507b81e6046a83cc007000216340fe507790d220f283ac8690f7541ce1178f60a0e3001c00185d5042920fe2c583988ed71dac41f506f81ea045a836c6ef0bed1f2e01181168edf1dbc3e547fb8ed61fea835c1d9057207b240ac80710c62052834c57703e1419e1c1838e9017202c3df506587060f441c750638bee200c830c869108d417e3a086288f6721ac3d9505d8c8e172282dc1d903d94166079811c90171dcc40541f183b207c282bc8690f611ef643187bc83eb07640fa50558b1a16d2069c0d316a320a43c6c8590f1927de0968131005904ae097812b0059279e039820c93c30d6c1b84689813a090c1124683855e03cc13c42fb8d1214fc34142f985f2279c17d82ef13c1279e17c8b5105da27da17cc2f905d60bdc4f35053896e12d424f8a0aa0a3118423a8fe4a09f0eac21483aca09b03cc32d8278a097066c0d18188a08f06740d28188a08b07440f34f519ea2411c82250499d1239a41488ea0a08f411c7b682831f913d467a8829905020a547ad5047850e0a747a95045a08a3d46823828d05463d42823cf5f05123efa822cf5d1f7a0a447f15043809a0472820c46308ea3cb281fc1c306dd) (q (ReplayFast.packedGroup 6 0x14ec2e74b51a3322d4406751bf8e9a07048df51b7a36e033a900c045016d47fe2bc8680a3fb01740ff51fb836e46628b1c6cf0df121e6023808290eb02e48b188788f9f1f3c43a51f990b6189a8fbc0f304e947d6099849aa3e713e48b651f1a2061bda8f7c389070e138a1f5c14b030d05561f5815509cd47b63a081b30be247ae05490cca3d31e740b7516d8be245b28f3c79d0ded479602680b6a3c7050c26851e1815a477e3c387f6a3bb16d48edc76b0fdd476602390eb0059475e02391d5a1d602028e9c14d0a0e06228e8c53d0a9a1a128e7c58103dd473682d81ef002614f411051cb8dae088a8e4c5730d09471e4f0816f238b1e6c3f351c38176033a8e0c62104bd46fe30380bb219946f62bb85caa32b05048ca51bb828e05240165195868246528dcc14d031146de3c6879ea36b214c31351b3829644528d8c7290e621c4a8d7c6db0e2546b607a811aa3571a6439f441d8c16107232fc65f0e7d46a6305823ca34f071c88951a580a607d28d1c5b50ed61ea28d0c03d015d141636c85050e25467e05c8609219945e61a69178a33b4584067519b8e7209328ccc4fd0e8614aa8cbc141232b1b4418d51938bc2087a8c8c57f20cd1a3e3478538a31f278437c918d90a21f828c5c7af0fed46268748788a30f04ac172518589fa439a8c1c6e509d1439e0db80a921fe439c41481930f1a033a8c0c0bb083e0eec314517f8a7e09e28b5c0b913c245ac067517d8fd2189a3cec79d10e945ee033820aa2f31d144f051778afa07ba8bac14d09cd45ce2d183aaa2e3430c2fb50e7836e439a8b6c74122da43fa38dc1570dca139a315c10902d91896315871b0c4945b6413882910a2215c8b6516f8e9e27828b6c6f90e3e189a8b5c78f0fcd45a63a889e0a2cf01240fa50e7a1fe439c0b7485d90ae18a21c9c6070726107a3f4c7e910b94596415885aa2c71e440685161901e1e228afc0e1011145762cc912aa23f034488cc7910c51442e36784d090ab215437c510390a2209a880c7e7105614aa87ac0530aee07d2875c06300ca06ba86cc5710b8d034e06990fea1a3065c41c50cd819e189c3c8c79110b942fe02280b7216b006c04050ad81760342855c04920b5421e07f866504f54216008801d023940fe0269084960f01348564a5986f642aa43fc1db22b921f61dd911e82d706dc0b5487b9f1e2c1a43cc741220521de2b290be90e30d6c86c486f8dae4342434c36122310bf617e8a5890cf076c885486586b64402431c37b21d521662ec90f4907f0df441f482d8ada42d2411c1d12199021602280849023077484341e383a2078a1b9c35b06e508f61b0823c842f075410b421983aa086210ac1d504290f961bf83e48a571464295439586fa0e521cdc37d073507fe0e981fe83fb074c0fe41fb83a607ea11fc361047d0f861bf83e083d307440f441e583a207920f5c1d103d509be0eb826e84d7075c13547eb86b640fa1b7c35b06dd0db61ad836c871b0dec1c6439786fa0e5a1ccc37d07310e761be839c88ab0e0422a441d8a3e10723f4c7eb0fd11f3e3f587ce8f231fac3c84197905a065a3cdc82d0f351f7641688108f1f20b43c7400f8fba003a3edc7dd0fb51ebe3ee87ae8f0f1f743c3477f8fba1dfa3b8c8230ee1206641188188f0b208c3c2485790b2215a3e1c8590f851f3643387cc90a321c4437481d90e220723eac8710fa920de43c88368eeb21e43ba481b90f2206a407c879101d1f4e43c87d28d1f2144347486190a2218240fc851103d205e4288816900f218c403478390c61e0a418c86910611d9643487648e4b21f4392483b90f61c9241cc87f0e4920de43b87248d1f21943474539906e14e241ac8350a7120ce4198538906320c429c47a5907614e23d1c8390a71065e3d281968f3f1e8c0cb47758f3e065a007c775001d1dc63b8800e8edb1db400747698ed2003a3b2c765001d431e0e88565218d0c6e1ae831a89a3146c268441f8a3e107a1efc37f07bd0f8e1bf83e287bb0dfc1ee504188fa41028acc1dd22b145261b29148871f0e0c1c7437986c60de2895c1db2255448e1b29122a22f02cc88b5135871244d20f6c1d903d943fe0e090fea1a71d448694e4b8bb2392a876c66521d942e62b490b8a17b01a485e509783be425a18cc35d0631047e0ec811ea1970df4865508986ca4222835c05320d509361b4824c83df07640f744278a4e109a10ec1dd043908860ee8220843f077410f44e18a4613821f7c38707dd1a0e0ef868285c30d9c17042e586ce0b92173c36705cd115e1c48456865b0d94196432786ca0c9a192c365064908360ed820c8413076c104420f83b6083a111c1dd04451a260ee868884eb077c13a427983be09e222fc38908bd11661c48458840f076c10343ab870a0eaa24ec5250939126e292849a8933149424c42e386ce0b8a13ec1df04f909de0ef827684f7077c13d422583ba08921d6c38507590ea61c283a8874b0e141d243a7870a0e9a22ec38908b912562928494892f149424b452d8a4214b2274c52309d1139629184e489c7148c27144e78a46139a8abc38522ad44de2be90d4a2530e24894511183ba44422abc557226d43c62c090f083e707640f950958a4a42520c6c1df031942961b390a4822b011c8978114a2bb279c106859907b11e863d08196a2b715cc2e385470d01) (ReplayFast.packedGroup 6 0x7a48c5838c9b0f010c01b8bbc9a4b02340478cd5198e3532661c36706d2330a5eac3b307822f52690c581057e07d2661ccc306ce0da4103801103e1341e31085f4833f0d941b38369043e067c10e4d019a02158c2b08c849a03357c2b78c9c99df48b40874ceb86ca0d9c079827c98f715e4385867e85fb0d9c1b182fd061e31ea54dd23b1535325e02f807c8d0315343404c7f84fe490c63f8c851a4a33ca63fc27f248633ac63b8c7f18f648dc675827f0af2361c3858475192d31fe1408c7e99d709fc6758cef05120a0c68085791a0e34826c3c36706d2493c3434d35802234be00e811a9a43118c34386591a5d341e38584751a692f2e9168bca9a0348dc6904cefa4862bbc6868d8719de341a5e2d22d178933be67780431a024112677d24b19a6089c6774d018af21ea43b58b350d461a1417d86590e1634042348d0299d709fc921866705220a74675923786ce0d8c91b4d3d8f5a1ea43be8d3ca4a70d941b38369040e007413e924f8a8e0822853caef06ce0da46798cf918ee3424103924f0a8a010c1b283690036019c1128bc519a6446c853524f86ce0da4104524386ca0d9c1b4827704ea151c00e820e9b0f0d941b38cf92492361a8e0c3b307824702906c08d015947c69168bcea38348b45ea51a3a45a2f0a88dc3bb0f5a1fd44314d258512349284cc0350b160eec02f836906c61fdc3f7877f1a7b1dac03d91c10b65332641182891a79331e1b283690bd2028c1124cc38a7608222e8c5d1021d32ee2ec83e098a3304c62881651aed32ce2b191a3104531c6435904497fb157c354887c95df0d9c1b485a300e6083a2e8c36706d2446a0cfc5450036083a087ccc71966043c661819f18e242645fe803b15de1e9c3d687ab0ff21e14424840507e2332465d85690ba208dc84691c5811e48340574aef833e31c484c8bfd198e32cc577827f2172490a84cccc7080e32ca666c0df04b9331e08784751985043e66384eb021e33340cf8c7115de09fc201840908160fcc6598cc917fa32ec2b780430ba242e404787a70f5a1eac3fc878510920f8c05785f7028606d41a69179238a05b2656c13d00f932a604787ad0f0a02ba58ac58b07291e4e0269098821f32a40cf8c71007e2bbc13f8b15195a330c2418cb323e21eb43c9810f02ca101c5fe4cb1812617641f14cad99522bbc13f8b15033e31c401f924f0f5a1e4c087847d196610446564b15833e31c401f810919622c5423c847d198632cc92784110f5a2ff41fc87851976494604780aea49f331c0cf8c71007e2bbc13f81eb0ade15a4659840f199147c60cf8c7115de09fc66391f0a49b15fc1e9838e999b331c1b18a8a998f2c546584cbf830610440c34cad97fa058c6584ca981d2039c65f8ca9194f0d941b38c3981fe199413e45d18baa17446534b15833e31c411a8227249d2bf64298628833f49340cf4a3d8b0207c2517c6ef16650bce1b2836923ed067e5fe9251195a2bbc1b2819f034e0d9c1b18cb1162a2bf415f8c390306058c5178a3114660bcc19a8a3d0cf228fa57ecbfd19622c540cf81a715fa30e40c1816314312bf66668bfd162a4944656872f0e7a014c8348cc70d821aac57e89ce962b08e4116924e95fb0d9c1b18b1505e22bf2928caef05760ae46668c39090e3914659524f9992492c653524d86d20d8c06f8256a4970d941b49192a493196c13b5247811a02ba2e8c36506d217442e98225014632ea91ac3150baa2d12919c7830f5548be0c09042a3ef026410e4b378776162c02f839a966b0ecc2c5904e95df0d9c91a8aef195248bc54d4aefa3ee31c41b3836324660d9c1b49235166a0d9459b91f718e22bbc1098ca7043e08742f08099199208dc5fe52458a2a1c4a8fbd1cf03e632cc66691f7090e30e291cc01503e947de666836506ce0d8c8fb8053247232a40fa82870aee32b491bd2370611490e2028cc8a4830f54920523586ce0d8c1839234a38303248e05235a46a0d8c91d8caca48315d41c7523f8c8e097a91ec659226948ee4d782f1153d48e6666836706c6014c0fa8577198e48dc55583090d5632b291bc72f06ce1cf41b183070d8148ce1419232a46b48bc654923518e20a246585235a45e32a41b38363246a33341439232a46b48bc654836706c643c461c828524670c1c6565231809216040fa522f86ca0d9c13b827523ee14fc32d8015187207d466682a718e148b61b3836900ce081a915c6090c4d197e331865e8df31b4437c51f1807e078a20ec0bd0839466627786cf0e8606dc8cc835323e148a605981c50311489e0ab86e509c948963ae86c2a4471d7490f52218d3e0b9a90fc1c90a59470e0e091c2a32f0d541099196a207270c2f889be9673440c37e4a098c0e189a4eec8570f3112b64ee8a1313fa12b450449dd93ba2ce45d15213896a12cc4ff40fd81fa484a90ed21b165613c451f521b89de13f451c40fd898203f290cc607106d485e099849ca42b13bc4d55213a4262e1c26189faa42712a425589fe81fb12fc2538a0a81f303f407c81ae810f0f4c0258086a423062488981490445483e0238116a41b13dc1f1436f83760d1c3a282f706dd482e1b2814b035d48260a5832aa34b0acc8d247d58faa1f82903c099240947768ee838ca40b17841105169838645a2901c14b224546d632d86848b9f20dc8da45cd8b9a))) (q (q (ReplayFast.packedGroup 6 0x9a45de8563176600d410780eb024a490c13f88230f5a1fd463a8c0d17ee0242092c0eb041e04941348bbd0ac607840878c05081a429a075c20f176604941348bbd0ac6043c57780eb044a331c0938cf919e6334c88d81e6824f03ac11283f5198e083c1348bb3006a01d45de856303a2043c5778ca7248609fc41187a70f5a1d9c3fa8c751a8e0bf491a8d251aca354c66a837d0b160e6c3b885d5024d08961078269176600d40928bbd0ac6043c6a68cff0782218c92187f704fe1ebc41140eb841e09a45d98035024a2ef42b1810f15de023c075822519f23424679911b06b308dc822422586fe083c1348bb3006a01d45de856303a2043c5778ca7248609fc41187a70f5a1d9c3fa8c751a8e0bf491a8d651aa6162c1cd87650ba6049e229883081d7023c1bf820f04d22ecc01a8075024a2ef42b181e103a217440878aef06b217ac63f88230f4e1eb43d487670efa1fd43b58c7519e6351c5d882fd246a329c2c5839b0732325c3b2807b0b6616d46a981270c0e106c0dc80eb0e8e065c8fc420f84d22ecc01a8125177a158c202840707e2100c1078d09180a33fc68182370ba6023c82287a70f5a1eac3fc878510922f82107c40307e2101c2028269176600d45de81d1021e2bbc1b2836706d2329c921827f10461e9c3d687f90f0a21dc675827d01c6008c00e820f0a8a08945f58c13046e2f2c1bf808f0ee202bc02f8c50979709a4202840707e2100c6538bb3006a2ef4087924304fe208c3d387f906ca0d9c43b827d00460da400e820f0a8a08945f58c13046e33ac3d6878519be36445e58c5690ef09a45d98035177a043c921827f10461eac42487a70ff2329c20183f1080e10141b2836706d2151c325854d0cb6083c00d822517d6304c11b8c0319be36446d085d510ed304e6d78d9b1b76339c04785d9179d300e13482370f5621243d687850f4e1fe45d98035177a158c0e8810f15de0dfc2e9808f07c617dc41880af09ee162c6bb4beb985a307460c8c231806174c0498bcf89960f8a5e5c165248d2f161e0838c9767043c0928bc524a6043a0cfd0c30be9049609284071796067c0928bcf04d22ef42b1810f15de0fc4201904517661e9c3d687ab182635bc6bb87f90f0a21246144be187c62f6e05784f721192ece087922d1796067c5e78269177a158c8228beb17661eac42487ad0f0a1e9c3fc812508060fc40cf8bcf04d22ef42b18be117b630a684685d323892fae0cf8269179e2ef42b190450f521dac3d6877d0f4e1d9c5f3c58b0776017c6424bcb9796067c5e78269177a158c0878aef06d20d8c6c0858b245a2fac1dd805f1a7a41125e5c4050249067e0928269021e067c5e58be7045208dc2028ce697cf043c0cf8269180608ac2028c2c9797101c092c10f024a2f2c6148be7021e067c1348229234530a613481251796043c0cf8c8b177a158c6148c74991730341148cd497972f3c1348bbd0ac6043c5778bcb00ea41143d387ad0f521d9c3be87f50ed631d46a382fd246a162c642cc9707362f5625885b497972f3c1348bbd0ac6043c5e58bcf04d22ef42b1810f15de1eb43fa8bd523e2043a5e1c6af0b6904965e7810f178632148f88091977a043c5778d470b162ec405382690ac60d641dd805f208a1e9c3d687670ff21df41cd8399192e01ec0dc8125017610341fb840b1aca35346ac91b70ba6133c04883e2990b2f0c5e78269177a158c642877318e932165e18bcf04d22ef42b1810f190a2f2e0f58289179532161348bbd0ac6043c57787ad0fea2f568e0838c9787043c9168bcf17ee043c0cf8269177a158c5778bd5071a30a45e1822b081a2faa614c7f70f5e043c0cf8bcf04d22ef42b181e10ba22bbc84c882319b631fc1158cc897ef043c0cf826919aa08ac2068d64979f043c9168269006a00ec0218bcf080e2eca5f3d22d17652ef6087922d0ba22fdc5de840d1b892ef613485d1021e2ef41158c9c977b17445f38bf7185232146af8c750fe221245de836906c617d43108ccc990b101c5fb4c2984d207842e88d010ad2104c6e24bf78ba22fdc6e28c8b0ba230a464282690ba2043c1148c9d833e3392645c5d104d207842028d00990b17445fb8dc504d22f9c01a90450ba21eb43fa8c75080a357a63ac269006a32125fbc5d1185209a45f380350ad208dc5de8bf71b2e023c63a87a70f5a1eac3fc87850fea21241f180af0bee13dc6da84031abe32166be838c98eb09a411b8569006a41125fbc5d11852331c67285d104d22f9c01a82370ad22ef4822808d0f4e1eb43d590750f0a212410a80ad0bea17dc304874120fa21a25dec5d50ba633946638d9684d3043c9168c7504d2330c5de803117ed31d66618c7498ef160c86a4c7599de09a46c3840719092af62c585b285fb2f3c02f8d4684d30bf46618c85080a0d941b4810f06ce08242a282070036089417e8cc318ea01642e88c9d15de322c642922d177a0eec2038bf7011a494c63b81d706fa161464f855d0baa08c491d8621087a17d41348abca46b2f3c1dd8d468f7f48d43df8785248d09a6423876504d220c255ec3651579330e661810e85fb174408782fd1986327217ec10f19860da40878367041216142b08aef245a2f541c687ef0ed648ec31085af0d460bf291dc36906c609626bec5d1021e2bbc1e083b51af9341e2e98d06a46f) (ReplayFast.packedGroup 6 0x357c1f983f11927338c66c846919b633825d8c237045233a2517c3f5000d0586076826e80f314842918cca800f01e40b090a721862ec45178d0b000e023c2e98c670aba366c37485f7109a1fd46498d871b1d366e03c8161214e430c5178bb118ce15740038d0b011e174c6498d870a42148c28b815b015e1e1c3fb8d8f8806043c6444c938a42148c3d687ab0f0a324a6c3cc671762001c2ae83589a9b011c897811a9a17336c6c7846308063542675c3c110c528be03c8161214e430c5d88cdb080628bc8788ceb1b1e11bc6d24ceb80f2058485390c31762174c0478403145e001c633855d0a42148c6e58ccb8fee1fc43c38c93909202bc2fb815b1a9928be63387350e5a1cec8788d6d20d6345436086ab0e1e28bc6944bc58b1a01740fe4007807a00ec0038c931c8a3542003c03b007a2ec4003800988063222003c5d30012001c633855d19b6100c6d68d5721e235b432690bb0dde34a25d8cd9f17622f1401e803b1ad207cc6504bc599d62fb46658d9f1762023c1bf8c67178a1fb43fb87870f5e34bc65080531a1604740ad80ae9a17038c079876503ae342a5e2cceb17da367c5d88c671b0e2f146504d8780a6361a5e2c563178a42826c3c1f503e6156c6e58d68978b332c047837f03a2158c3b280e3023601545e28d6899d733ac6cf4d2f8ac64112675c047176234bc6754bb1811e0dfc66d8db118ce09fc5d882b9055e328468581d10076361c07687a70eca01646658ceb17d9332e292852700be01746c2915719952ec613f8cdb1b62319c0d6873b1a3e43e415f82b71a8232841718d0b03a2158c01d8d8701da194c5d887a70eca0c543e3805919d209b41668d9b199543e666d90f91b61430e853816119b6430c6d88d41046632840298d2121f311946e750c380f2100c11b823902c2336c64180531a4234a4699846f1a89429e2048078a13336cc3558d1aa0fb1784111506380a644fa6cbc2a31b2d372e0878c669b8b31cc8ab8c8e9b77196c15b88769b73477c1c6416180f2316c0b08403189e00f4633856107660e342048c6b011e1fc442485210a4636e40ad85170dd236ea6dcc40918d6313c01e8c670ac20ecc1c687f70f0e36e4057416180f2058403c8c5b18aa319c0538521034206a42918561007a2f541c6840918d6371437481830a2d37163f888490ac236ee8468db98472312a5eac5250a4e0ebc1e083a700d22eea0b0c403189d01e603c816117aa318a6dac5250a4e16342c58c3b22ae31525eac47718dd058603c8bd519b6118423b8db2815700f40b080cd015536be009822288a715842294dad8a4a149c2c6858b1b4332dc8ab8d4a9b3709041034d8b99b6355a267c4cf099a4342668c5250a4e33448ab8d8a99cf14942918ce69b2f0a446784bd580f22f526c0c5831b012f566e18cdb08ca36a25e7c46f1b5120ce29285270b1a162c3bdccc522ae35ea03cccdf1b2e01e43bd8da908c635723bdc46119be11d46ab44518bc2180a03cccdf18ce15fc02a9067075e10141e983c5087a01e46c784611b2901e666f845108c236c45ef8d750aba00c402f858b0ef61ff403c839a8ef7201c41940798ef621045ea807890671e0c5e74451811e0dfc66f8da91b7e2f946bd855d0ba6017c2c5848b07361ff43fd880707c636a4228883303a243c48964d9799be318c2308c5e9b231bcc6254d878ac600ec0f54bcf90922f3a5edc65b01e60adc13d4bcf811e174c5e783e317b608dc8788c9497b7023c5ed4d7da09a342a6b1c6410c052fae2b78bea98cf35f46b184031b72319c66f84611b5936061e990669afb319c66f84631b590e6603085910731319e6e58d7d08fe319a6becdcb19b611946d64d778a7a088a6b7c06921f1359602e87649abf148c2938d59814617a41f74d538cb609ea6a6c6e90a2d351e00d80b69a7b14942918cd49a4b14942918527074a0e9c2a2801b07dd284639a872d0e25269e4d38d25141e13f45084d2589e213dc50a4d09817a46a2681c40d0e2533e60db8cf90a552e86292852309da2e820b5c14302d534063a78607037e217642e837299ff1d3487f8cf9a2ca18a242ec85d0fc901e6290852700fa01e41d780c9089533966728cf388c6336c6104cef80ce33ae02390b099cf03d422f4ce588fa2fd266dc5250a46336a66fc6592251336e07a845899ab0e248764cd3809244fa666c2a703d1305e60b91571801332603483a68a271d5c289921e998f1b940ab832a93d30d341a089e899871d14367918e994f01cc8b949a7934e48544d44c9f8eb61b1a364c7550d9132768ed85b299170ef42b08bc2990b01840fe4bcf811e2f3a63fc597075131d636c84e098af09049024c518a8a082a616c08f01590f8604783e09853162c1dd805f07310f862e983e0968b17541188b4498470b5c1064c1d8db61c3a60cc58d23f9304e16b8278981b0ec41c64c058cfa1c3a601c6a1242d2fde0468229042e43f45f5c04303d52f8604785d320c60f825e5c03b006a37625d8c0ed051209bc5d881ea977b0adc8da4bb389a644d25d8c7c70f4d2bbe0da91c690ef1c2c3a5c5790d0d174609b807c801b00341374453878216d220dc5d50bed0bf619a8af284d31d2c1b942258a7a083e2a6867e83cf1ddc3fb412787961712092c5d50be9043e1de838c810701a404140eb86d20d8c12f4091821e)) (q (ReplayFast.packedGroup 6 0x30fe61f8cdf08f211fc6e14c3f88f2119c6d44c178e1e145a5fac4051b7d2f0615d81f4909f14942938dc48137026c4274bbd8a4a149c6d0484f8b4e001c5fa86ed0a4a149c66d8c5b109e455c5de8d4b08d2102c6bd4bbd8b4e3302427c5a70dda336c62d800717ea213c65b846908163312427c41108c2331204dc09b178204dc290852507fb26f424f89ba81372ef41fe8c8f0136345c5fa43fd977a32e4136c0e11595026e04d85a7109e337c692409b84da152466883fd01362ef61e68ae287fb1494291864d0c9e316c8768c6a81370ff464781d1197233442af826d0a8e151441985a7177a348400386ed17ea339c04d8c5b1ae60e0441885d9102233725dec55f0f4e33f401f8ccc87fb33442d3847f00f109b62d38d6f04da31ac69e8c5b07fa323c03c8c3f08e633421fec26d18d6332c60b8d6f19ca09b46358ccb0ac6074469e8c5b070235bc41985a71aea33746c28d4b1b0e2fd41fe8d730bb235043768bbd19a2193441887a71a56089c0f24bbd8e5a1cec2bf86c71779361e1368c6b1a7a316c2d38467109d36161368c6b1a7a118c62d4d7584da31ac69e8c5b1ade32e403381db0b4e350400386ed17ea011c0798099005a0e0c2318d4a9a8309b46358d3d1a4b119c62d426d9ade32e403381ad0e76098c13682e3041909b66b78cb9225645ec67e826d191e14dc690c47f19a114de15d923084db33f401f828f0ac608ec65c8d1717ea090466e8229011a07ac3d390750f8e085429b826c9a2f32e4685c067008a42ba67eccb90b4e001c37687a317e9332e6b78cca99d30b5c13c801d184531ae292852718d5339614a8d2a84db0b2c16b8cfd01ce09b2665ccb900ce308a660c007080e2fd2657c7f1109217ca655c2bd1927060408c48338b1616346498cd119be20cc62d84631b59324e2c5858d0b4e119423f8c9318b520ce2c5858d0b4e337c62d846708c2001c419841117e9324e66d86ec98d733f48ab8caa98b714942938cc122ae35d261fc581056a459a5e0c5250a4e2f648ab8bc0982f14942938d1722ae32ba5fac5250a4e305a5eac2af20f52ec6026811a96af190412d4b2b81320882571c5250a4e3322534ca6905060a546784a699a220a24676464b800e103432547a381b2450a376c00717ea1bb42068c6a8ddb001c5fa8ae318ce001c5fa86ed17aa2caa376c079186e07445d88a6918de1bb46338db50ac60dfc3d187f516ae313c619c04307192d5e003840717e929a60038bf518ce29a45ea8b570afe313a04dc5230a4e026c1f74bb18ba6175462d8d5f187d2d5e1d78bd5189e2cce028906694d301e461b800717ea319c5348b2b880e313a571c3f718b529a62b18043071a1fdc3d79045046a312a376c5250a4619343278c5f19aa310203cc07908161bb20b5c0070a4214942918b8714d22e0c5c2874902d51bb603c80070dda2fd2069c1c101a51bb68788c3319b63084201846f182101e639a872d00f21c4c595807915c6014c69086ed1b9e2ec46e146ed96661bb43788d40966736fc3778d3895c72cac0298079000e319c396873b1a4241ac3608ae3184e36fc6e18d1d0d562ccc5ab90d50a7a2044671822f1a712d5e68e81ad0e760b946628b57059a341407982b322fe4692571c72d0e76014c690906b0d82319c2908c9315c6336c665909909da2eba665c4cb08d60fdc6d24ae38a462b8a649c521034206a42918c33181206243558baf175a13c45434bf79b3e132c6d84b2b98c601e46358bf718de1bb439a872d0e1a001c5fa804f18c631ac0038bf5034206a40c38c4b165608bc61f80df01152cae2908523165628fa5fbc00717ea28be0278a3c8c9733942028c1080f3001c831913717e9001e00383f500f10fe61168169015d01e60038c67145e192c5fb8d5f187e15741fc8c4f007a2f5403c838c97ef319c517864b000e357c61f8c6319961754118855d007a2f546c88a588c97213c003864b07e6326c5fb83f119112fde66d84691929192e517800707e6192a5e7c32b17b501e62ea8231011a00f403c4a11a3b6413a325c3f11abe192c6494835877a4772325c3f118ce336c5e7864b21e235b2325cc6707e2336c5e78ce90baa08c42ae837b007a2fdc41a864b142211a46d94a118b020afc508868699d3319c2c6858b21e2334241ac03d06f6175411881d5106a42ec3c184ff248d2fde0ea805318ce148c29388331b86160415f8a110d0e192c2a6883507de1e0c0118bf6979f33a42408bce99d3175411881d50aba355c6d68d5d07021bb432690ba99c316048794bb18de63512517c007109e31ac6508cdb1b6228bc1fc8dbf21e211ac6e74a2f98d632846b48cdb1b6243c42378dce909f001c6338a2f109e158c6af8bb119c200ec82287ad0fea0e341f88d6899c30ebc69283b71b09332e1f88c4e97ab2f541d98c5497ef4304923484f9996001c6af8a2f176200ec6338563109e056c5fb484f9996001c6af8a2f176200ec6338563109e2fde92387850f5a0d62427c007145e332c4278d5f17621cd439685210a460fcc3898d3917ee2cae59884f116552fde290852309ee486c594484f8baa357c5d88c670ac61cd439681a906560fc41f9871319c205a44278d5d0bee0d4c1a08bf699c300ec9238a31147e1e1419d87ad2171213e423884f20ea1ebc5a283392171332e0038d5f187e) (ReplayFast.packedGroup 6 0x40d601a90c903d13ec67ba8fb1044e3fe280fd0352056119480f503588c611ec81a4b59846e45c2585c66524d92c062b481e894bb159c8774a359c5e402c7b58ff9006e33ac8c58822941728d452e8b0b067a2d62251ca0b094506f693b81bc94a71ccc3958712946b28d41a48333160128d651a833114a549960a08aee837b06f49324e9f9d3a08dc7b44b879d3e3e9c1148f6a8947128c25e84a5170d4a2e39c859b245a499a944c1bb11454a1e796846f1e354a162b19178a4af43b492b89fd0972284a1b9c74f06e54a0e2b78772a5031d3c313527f876a3aba311c74f0c4549f633c86c2a4f71d3c31187e922dd45e6114917882a745240a99122a4f30e141c183d8a4ef06f40dd81b513512db65b68335069a295a5b6cb6d06662a1293ac27d058d463e2cd918ea4e701840ff462b89fe18aa938c19b0a591f463e187d0a4df102c668526d81fe117292cc27124b20ca28c2c061230931c6638807ca4af12f492b41618c9e05825aeca6116ba0d045bc4b6786662d9a935c65b04f106f60e181b7037a26824ffc9ff077a0f0c71149ff9fee0efc71644a393f6128c4ff4a0b897612e42508a0aa4d335cc07e52678b360e927dec28b1f7d12b67f18ef505263ef207ec0fd0959484e90d9212a4cb27d40d88a60a4c7159c03d5261812e02540d7405180a202da92fc5e30441497604f81aea4b726a408689d8a4b3068c1715257896e12ec5c5525580360ea28fec5e3043d022e027808a938f09cc6e74907896e12cc4e34905920e24142ac401f803e0ea2597c0f3245d187e2a3854d0c3d0cbe1978a2d06662bc2197c345065e28c20a9c15304411e7627f879c939f47f44e784b7165d494e2ed8602a49f076c0ef82e0a4871ccc395870e9077207441d46158c32185291dc353146548d691a8b1d0976273a91ac4bd0972271a919c04d022d48b624c849502620ea290dc389070a125290bc1df071219942ac44d18da6051426852158b5a2a4a909c9f7093547f625e84b5139947e628484e6a36b126c8da8494a3eb02741104b49972219b45a4479d8dee1e740b651f18cde2aaa8f4c34d1475477e2c18581205505c60848170a2eb14348ba51db8046007406351d384e242928e3c13305cd2ce627e91fb06a62ce2524c10902162922417c82f0a55471618186c09c3338141488e18a38335cc18751b5825a11728d4c2712245469613891232203068c173415189ce13840a891208fd71d4488087eaa347162c659518f873e187a8c2c5910739053e0ab814f08b9460609982e48ee7010c3b94c858b223212860d0c1164d45ee0da834d10c91dce3b98c32a2f300ec90692332089063e0a191e922c505ce84e83e282e305c40c78172807f00fc8224c058e661cac602517380de08328b5cf831c0e0f047ba5167a10e0b9a8b2caa1136e041c50e512d937e44a625b8ae4a23701cc10550af80de42ba87cc05d00f539067208e4f076638f2876c4b72425434622e849ca1871a3409190d09a8f00446a349c9939a12a44e450c1898612c45924b27939e2cbc2558b26a15f0b7410650a781e609e2850c023016d426607c845ea0a72a444d684ab151d01ee01b807a879f0f3c0348c7ea09f0f5c0444fd3898226b203dc07b0ef31de44314dcf82960ca26e5c3151fa52c266e58347065e2c226e5caff06762c5a6e2c23b178936d603483a8993b32741c641e799d6079c5e24db18036088241ac56110691efe11c87be94b3159c52c43f9811a0fe2087c03d021d303601e8c0c9b5b06fc8b54d178b26345a5d1d14517450d6601d83588d930d943644c8b8b1a322a5d0c4f9174136962b3908c9b430d548c24c338ade30ca10ac2310429367e01a8d2e9797010c5e54d9b836a45e26c8c1c923a521660ea88588fd71d443f54d8f809241a26c3c10100f133ae2b08cea842b02342ea82149b0b15846bac04303d135ce35091f48b2b164c2ca873e9adf196c158868485ab1a3416a4d41829a1392692c071074d34860d1819b0309345e2ed85710ab133fe2cd83a899fb01b40d74cf38b1a07f2673caa709662a824b9c65f04f5227e0ed83850b46438a44ec89d113e15624b0c961095625ca4eacce7021a04244ea4ce79342042c5224ba3a0a6284c82984a51745339613282a881a3181c05d87e70fca1e3c3ee88572302034230ac6150ab121c63a8887099bb17c43a08626883f02ec303841e99a307343b1852c999702641114c8f8ea61afa600c1c721c11e8e3038cfe8b5f0a9c1498c7882d71e8c2d7816b0b4e300408080070806309a600c5a7187e1bb23d1c4610b5e337c2d38c8f184116be203816b8b4e30fc3768007199633cc2d38c3f0dda336c04d8ccb18020e440b587a307b105ae2d3807901360edc66e85a70ac2010c1c687ef0ed616bc35186ed08ea3344251818102d533762318c948b5f158441985af0c42148429380df0895334623184751b5133361588278999730fc04d85a7000e01e43768c111912336c6ab848b0ac6026c1db8c010722148429285a71a162f4c1ec8035170a12dc25a887c998b160415d81ee978316045e04cc185420a6c6884cb98132090410e4cb78fda0e32600ccc1196e32e4600840b08ea3312660ccb9080e300265cc5a7191f001c61fcc3f18d731ac23e847f1ad931ae2338c3f19be11f46ab4c3f880630fa62dc7ff0f59)))) (q (q (q (ReplayFast.packedGroup 6 0x148429380db07ae4c52056c4591aba02b41f88d94815b11646ae80ad0ad22fd2056cc2703a22f9422c8d5d007634e482287ad0f561e144248c3f011e1484293800707aa02b406484050896341c6df44598702370c66f84631b510e06243846f2622318a0e8cc27007634e40e885250a461db41c08dc30ada1dc46ca8d5f19c6023482287a707e235741bd876508de038c22c8da88ef7478443147718702370c2b68c27011e0dfc3b6803b1a7207442908527208a1dcc3d387ad1aba1d943c280e9000e02b4064931287030e043b6c5250a4e017402f877a8703309c39a81a9179e36546af8ce3011a1dcc6ae8cdf1b520e043b680e901da1dc46314bcf984e0dfc04787731aba1db407490648ee32f3c682476d807634e40e885210a4e1dc43b687ad0f06367c05680c918ce4c4e32383d1089541962bf8c2718c6001c02a90648ee734e42b793130ee54c56323844aa6270ebc292852707820ed463393051af54c4666d8da89a7334e41198235184e10346df52cd8ae218ec30140e981d2039c966464d8c9e1934966cd051a7a36a21b6c7450be24b341b6530f8ade0efc3b9530d838e061a8f1c4f523c54c2e34a8494a6130c14870530786d2186c39f53058b2e0e92981cd371a4e120c6245301856a0ca22efc6dd0bbe139a97fc30318010fb636e855907da139a6a0c6570cb2350297dc1570dc2116c97d52fd82ae4bee37283288c570d3431551e78a86155433f462b89fe479c31545df870e15e42ef5183808e41ba370c15723051b7636e86e10ab14be602a9066a5ef1ebc1ac52f5802e00a408b47cb80261f2a979c24112c14bc602780b6a5c3147c28d92e0a5df068c24c45df8bbe156283dc7fb1629200e01e92dd10060e32318c6310e7d0ace159907aa5db147c28d80930bb20f92975c75b0d2a1afa1e4c01d022d012e02583c901054ba628d85190a1614445c452e78476096a972cbe10cde42e2971cc5b16294b863fe8767100e1fb41ef800307194b7628f851b25b94b7e28f851b0ba60f7258ac51f0a3a2c5296ec08f07bd4b6e07a802ca2371d9c59b50fd80be0e5a7d7c5d307c533e627d8cf8963f02f488d47eb83861faa2dfc3670d2e1cfa039c073163d16ee2df85bb0ab13eae7d58faf0776383a721c98900ee26ba58fc5a3075107ae7028e431bbe384c2b6803b10b243f40f54b1d963e2bd43358b1ca3e31a7424d45cb8a8a14f42e54b498cbe09da334c669169119b633489810cda248a334c66923e11976330865d0e7d4b662358f6e9ef311bc7bc52d78b32083296ac6570caa1cfa969c1b306aa02a40b752d18b021a1a8f5c1b323d54b3e34986910ab14b3638f86f4a23f1d7c1828c00837f06fc05d874f0c0e447a964c5bd25910e8636c86d50e62323c33b91b50742438a965c05320b54b262e090e2a58f0f3404152c58ce6323a1d5c49300e20eaa961c69509354b0608980b503154afe29d853f245a46d422e801d07514af61d292672577167c39f52b98af6419a2c1c58320cd40ce234848120654ade0ed824ca56b4444126519ba3360b9a94ac1bf13c103460df874f01a2278288dc60b083a446c11f420f8af2083c30152938cb2115a93cd2b52051007e2a5801ea4ef334413051df8a76151430151819e9a08bc7b44af1834a061a17ecaf105fa2be20c7c1b306aa02a40c7517d8bba180a8b3c1331ae642544b09166a2eb16fc2dd90e2a2371f743e2416b82d6319a1b6c74f22fa0db2860c5710a8a177487b85c699f31d3467c4b6d94be2d6c1a08b7296bb2db45ae4e7b95be2ba427b8a24944713ec511410f8ac2043a606c567181933fe0c0929494bb17ac52e4b3d8afa477a411c03510450d662b48358938f1b7c4e34b278db245d24e4c6a1230125862d1911a899f146c267495da4f22cf2211c42319fd18b6316929291532c9c86089c89147228c4b088a8914739ec45184b112b939ee26184a911392e1e5c38e659cf608e411782351cc939ee93b8e69045639ea93bc23724ed3e3e04f831d01f605621cfc39f1ae521ee43d8f8f08fa118c798529f9ed23a741148fa4871f15ec1c752378ade010c91b4ea588e63a9279ece63045a3cf273ece7d253d4ad681984711e7139f611382331cf91fa631b87e8a56706d4940459d8b3a0822311c62306e54a069408372a563129456c52af8aee1722953c43f24ad1fa63f487330e564a9c956c43f25514aae18292a98886495a953c6790e1d4a961198e84a4ef08c411c8f44a4db49b411882371bf91fa62218739087e4a4c93b92568c471fa4311516fa50245ba951cddb0766377a816c3c1076a40b2940c7e9250132ee0498cbaa543119c23c90309e5b11fc23b84651e5928c618a8a30a53f3d1c1168e6a9ce708cc1138e729bab089c6ea4e47890211a47234a2389da288a94ec1cb06f14a6e1168dfca31721ac0f14fed88c63dea77ecef71e0a11bc77e4beb97d6462c6194fe985920b5c1634fe59fca121c2388fec9fcb3fa42398fe4a53314240ac5297a52e37bc6f9846f1bf54a5e94b848708e2391a94bce3d08e638d294ac04d20dd4a4e2c992918ae21722947c117058d27f65c284a513f93016399872b0e1e301433a860ea4cb0ccc9324fd39fa62a42946d28d097e13044e0528d937a131457352778cf2323a936cdd50456374a8b8c05d20694326395873924f9) (ReplayFast.packedGroup 6 0x22cc449891f1196216c48f891b0c0e23f466e85151245232e275882b21fe144448e489391961454288888711e213ac47c835122da23b2414d06520791dce12888b307060e1488f91330ee60f64449416f91b60084414816e8f17147c44d416f9196094444380a9036613ac7db8387071223444ab897d0176033c3c5879725a605bc0a1893b0dc225a2468c8871f6e238c99788f89053236c01082510a1e221c2758fb711da232c05488f121fe20a43c691c311c51be62f886f88cdb06648704021910e236c01088e8804f009c4ba874d12f1009e3a3874912e10086013855704a2071c7db80210a920e141c48c0122121d7c336820d18062e8a336c7290cda0b94468904a8cdb154c2a0867f22aa00ac33682c304fa444c468c0a7125519b62a985410cfe455401582791ea223422abc1c706f1009e1bb866d11ae0c0c2ab802691af154c01580210a82152400c8027041a0bfc08d8685264a062a013c1c7004e153c46b818b030e06940a58223049a1ccc2068fa891af009c2a785531d2e1a0c90182230056006408d82bd0e2a1c442068733208e0932336c251038e3edc01580190cda3a5c46b814b2226061c053811b223e24ac21d889391ea224c26288de925723e446588f10be2238c8df88ec91af071c2a9802b003209f4511818711ae447c08d48d78032071c015855304fa288c0c3811b0ee615042a7860322aa47bc13f91331256232c46b85f111e1235e1c18a35067e235a495c97d127e256c4b68981115e24ac303874706ba051428f80bb0da606e48614a238a82153c30191550aa60e0c1c38a23223e19fc1638175082d288e2a0855300560064343811b0a82153c301915511e2234447c88cb0be220bc5114e97838e154c01580270a9e006417f811b1efe061c0d2814b044609ec8cd466d86ee47bc0e383690aa600ac01085410a9e0e0c2a480190712092410682df06060bfc08d867f0cda061c5af814b0dce1cfa474c8db004e006405b825111d24ca42a0854f0c0523a699485eb1f6e17fc99888b3266a0e1c1c488e911a2232c1a780a91d363a642658e96a66b06cc47188cb11e202ec30380a9219a46fc3a388ed11ea4cce18291089bab375c6ea8dd2a6630e1c1c48c74a65f02ec30391eca65b1a5490d532ba00240142348ff69f6f18741c28387018a109a7bfc1a30336061a38bc717200e3e8c1158f668e2f3edc38b8f7e9f6f089c11a8fb6a3df05348f7532987060e1c20b5327a38646246845325881a1c52841c0c521054c8e08d8186a643046c0c551d38cc2115a75ec30123a539ee36c845c94473c447b582a7201d20be41782a3207920be4178ec9051a3af2417c28b054a3d6a384ca231cf51c0e38487030e7d06de0db84f1105d2abe17b82ed155d17762ed85dd0e7d4c7e2bc931d8cb21a1a98dc7530d8d1a0629e868081ff03fc84a5319825a3fba98bc7390e561b1a98ac6730cee15625fec75f17f94c4e9898f0708f63c4a989c47d08fe3fea60ec75918394c4679084771e354c2623e847b1e754bfe2c082bf0d0d4b6e2cf8695075920d601e88349fdf1a5424c4f599eb211ec7f782bb08fa3c027f7c47d1e713d6615c82bf1fdd3b16762828b1eb14ade020838c9fdf11ec7f7525d8c9e09ba4c3c5610b1a3272006c315001a085a405ccbb10162162295c1b709e214aa03bca8d130e01dc4d651c78d42471a508c3c1142233aa269c4d316152f0e2c68bc2992f04f464b4cad80ba32b23b4c76922ad49162bb90f2a3cf44742da51e3884201ca8f0c65d08b917162a3853f0b8946ae32385cca0d310841d4506585220a8c1538eeaa07b40f414782a11f9140f678982891de53f96227871f23c51eee11785f70f76392a0b7c141068205ba7d4c75924893bf629e854d0d0d3a161e0807a9b8714948d54dbf8cbe09f26d8c247041536a690183290dbe1a1a628c04725b520461208c511021365636d91069b031d7c0e590e09af71d7c9844d5d8a76151c3434d398412081c2a28db09a3b1d7c6004d07a01e08c47d44d058ebe4bfa286c14d164e143486e84010311338e28a818a9937087404e925c98c7193c18a826a984f0c1433c86c497fb0c0c34b86c697eb3f9477e41e58ac607925f2ce71044e3a125e7d1e705852b8e2b385610ad640f23d9c67f0a8e171a3d2c5450a7a171a3b9c5490a82171a3b8c54b0a86171a3b6c1dd256d1da684a89e68c9b35cc4b089c88b0746ec0c1445f86c60da422cc259088a095a01cc03902c602ba1c0c569033e0d6215ac58d0b6507461b28367055e09d2056c05320d1003e0568c9b056a01e40078d5d070211c40e88dc287ab07540468764856b0ad4056811f19350ad60078d5d015a326c1c08dc3057e337c63184711b51074666f8da8801f02b464d8057001e319c1e8858281d3015c2c1400f815a326c02b800f1b022f92007c407184e02b464d85a700f200e407484051b7e157441983f11b2a174c047837f0a4a148c293876d03a235ec04d83c503a60e941d38769001e151c00e87b30f4a117c60c864d1b520b2c6e186531a0a0ad413c41d1880e309c0568c9b0b4e01e401c84051b7e02b464d81f30aba02b464d85a700f204dc5fe887d1b861abc15d8d1c815b07446ae8407015907460e8877317c907462b780431a72074463390450f5a1fd41c683af07662b8c6bd41d1815a)) (q (ReplayFast.packedGroup 6 0x232432885430aa20d7412a8603067623dc2f8825309190cee19d86510a8615441ae82550c0623dc0ef81dd064e1b2c471832d039e18243a085f104a6073c1b081df03b634fc7c68fc705a2239c458883709ee21b48b1433b867617bc469433b8ca2150c2a8835d04aa180c19d892911fe12fc2f8848c8677232447b85430aa20d7412a86030ca2077c0ec85f1091a0cec16082ff179d12360e781dd091a3e9a328c35d04aa23ba2f7c1df03b6077419383250e6244022c7c1c723710d760e7823b06ba096a25fc929067e2492246c21311a90d764648885039e0d7447581df004a077400b848d014e02dc47188d504264c9c21688e0891b23dc0ec81dd04a619045c3435d839e08ec220825a84a7077c0ee88c906aa0cfc46a88e31161073e48d88eb119a073c05f876d0c0a077412780df01c2094c0ec88ef11922364468874d03862354198916922de1f9493688570c5210fc1e188dc8583447c16041cf839e12fc1ae848d0b1e0b060ef81d9060a4bd4160458f896a23ca246c1cf097e0d74466891b04a2155401485430aa2447c246840d08120fd4301904720962c9c3b68ba308ba231a246c8cd097e073c1ae911f12362344246858f139e0cfc46a458f915a130c4bf448d83b6077428a85571f521c5439982bd049a0694986435d919a234419d848d0a2a2334014801706ba1034990448d891a163c480834f1171163e19b83391169123647d8919067a22da1aec02903b6077400b81c70a2a441c399824d034a4c8a19dc33b11f6246419f892086770d7419d835112010d76489833712790b860ef81db238e15542a185510a960b8445141cf91ca073c25b8896839f233412881cf11dd0b4e3a686072232470a0e7c8830e9a2334457891b04a2112c0e0854b11c202ec30388c9123e1d640e785eb081a10242028a0923d6216c458878f0fba155c856841f208e01d41c8876d07b21ccc86f8710839f232430380bb11021d340e0851903be00940e781dd002e244405380b707ee033c8df88e31f522c9c3c4878d0f1e17bc2f688d50d96239c3e9880f10b60d7439281450632107c314858f091a1dd432886a505a61a3a48fc8c923e623da441c4b7110524460ec81dd170d23961b584bf84c2233445781db03ba184c12681ab11ca10f400f88dd258612fc47948e591ca129c21e88dc9157251c3a8897b127224442a185510c0607640ee88c5170e13f4455491b8886246c48a851119a1246e44288cd122a110445788c9116223bc4708607017647b447b89178a1e334248ac44104c107ae0f58e4e9207240c4a4833f125923460ef81dd064a0c9c0d287330ed9231e39c8498917f181c95948af818a18743b648ab814e4992453c679023522963a085f10de91c6632385c68df31d0437c432d82ae0cb237ec61704991bee37e87190df519b617f8c0084d71cc4394866d065107fe0ff853504d5228619483250bce2caa2a7c1c30c0e153a44ec24104b118f64ed85f113bd14ce2998cae8c5f18bc31e92d491372e3453684f7171122662c685630b69225639c872b0d7d217634985a49073067457848258d060ca23c5c0190dbe1b8c2dd4779806e29623a7c47b08ca406a3a4c47708ea1184810455389ea13fc27d8baa865b077c0ee86e50659153e3a7885c8a93152471183bb1fed15261da83b31c591506213844a8a57066c87044e98e661c421c4c3c11f690e1e34b82e4870b00dc3bc438388121c4217ac7310e2109a67398f3c83631d8460040218682453a00cc02100324cb41c34021870a0e2400c84970336008490d87290a5a06c2015c6db0e21009e233901a803300842a985410a9e15241348027113a257c00c922305e9006601388bf0a9e15242a08553113a0084015838300320e2408b810920823c6c250c4611e31009e013891a85eb12f44b1402180420bd41c3c4b712550bd6010932d04d314a42a985410a9e152448d826880430bd40138021265a247a010c38712c600844634387897a12e421d889885eb246c4af81b1a65a25d425e88a4804f10ec25284a080430e1490d8739070e0e2424b81ab084e068c39884e9112a0d7c345932d122e248c49387490f1610f4013802112ea25ac4c0897911a214643678839105614aa010c1b1070a0e1c213835f09860bd44b3895512e225dc28d81430c0e1b3c8618837017a1f7c01089148f17254426189528e93229445588a111361e2c45788990e921b3c21e852b114e486441249238876248a48bc50f265a245c452892b896a22aa493d32d124e13042628974924f4cb445284bf1155248e9968923097a12ec4a94923a65a22ac25c8898923f247c4af85530a82153c2a4889d097610ec4a6491f8aa615042a7854904d1247680184631ff5231e28888c68943128444c491b893e12944524269896e2272010c269004122561c28389265a300c44a84bd124d245e99684bd096e143c4ba48fd8d9e1d1437b48f983521cfa47ac0db240123c615e811a91db190413048e98ade35d2170c69705c1238e0a5832488ab147428d845491bf10ec28b419f806a15a40cf904491b7159c43148d78ade4112468c6090c0e25647db89169197159c11885f52152218a3bcc77900f922ce39887270d85224e3a9927c910f16449394773887e09820b7c7310e1d0086010824f11b500867db88db0042221c0b7877304a2) (ReplayFast.packedGroup 6 0xbfc135925905c61c9c29546318c7e18c23b6c5230fd219e43a986d90e1a1cfc3a8c5fb0c02152a3a7c01321691d3602291d48e871d0c25ac4b5096e27023a1c9bd097a2b9a313c0f3056e046a096c627025a125a392c0a916a11bee34a86c28df3410478d46eb8d76472236ec79725a51b4e2b986868d971d2c35f850d0d8315c4301407180e233f2352c5c10b7a0b420c7c4f7031d06de291852115ae2b640a18751036d1a6605185e904411a46217842d04c11a2e345851315b11a3e7b682931ea51a2e25b89ba8ca319640a791228c4f12546b9869904f1185636c870e8c1f1ce439586c08b7301548d645b78b7214bc2db45d1806617422cdc59b2575182e83f8c848033006498a45ef803231422efc0190bbd0fb600c83ec8b77006436e45838032160a2acc0192375155600c92c8874300641d04551803245d22a5c019259d150e00c91868a1b00642dd450580323012266c0190c2912fe00c8d16891b006470544498032476220ec0190c1d0e4e00c8866865b006487d431b8032438a095c01902550c6600c89f6805b006401642d180321562167c34d22f60b068c686fa84d300f473642598b86095e34a8c9e84a7069c47c41f988ee1d3a0e8c04711e105161468c628283010c46b413f8db247e2090c04903e1030634892c4817b03cc0e84029803208ec0e780c0804b1d0c59c401f88fe4a8200bc1dd039e0cb40128213017a005c0ec86470c823e945c380a701be110421e842d080e007c7cf8fa10766223c4a793271295009600b832d017a050409f81cf06c2077c0ed85150bfe123425f91b10a36051401488890172070401280a703f2242430591c3236e1e2409090e90fa60b9c4348319059e23fa0fcc42d002d009609f8141002e1d542ff90dd004a15440fc842d07dd07e600b813f0bfe10f41344029888a005e129831b01920cb405e81cf03be07640ed81dd11de005c46482131f0e3e547a281f904ca233c160877111e63e942b185ad206a03847064017865a073c00b82131191005e0a0813f0eb2234c33680bd0052005c467811b04ad094e0e7823b04b102f6282825303be077409f91491202050422485152452053448686d30886243c3a685190166412c0e7860906c215540148543004a15442a5842f087e242400f83ef120a02f413485eb0c4e173c42d868b0fba0e4c868890a84d3050409f85150a86005c833841684a70b4419b81cf04261124064814103b2076c0ee80b31cca09a4129842f087e101400f8e7d083a08cc2b78e7f01c237541da9170883b050409f8515245205342aa802903b207747a5846908ba3d22168c1cf0a0a1824224814103be077409f914906c207640ed80b3088614549148e6504d224dc0a6842f087e14643a68935126224bc31380bd10b6214c3ee90e9083a0e4c6848933044e08b48e38e671cda249426682d10b9d141647784450891123609f8755028217fc86e890c8893123422444bf8882243a246c885027e050418d8755038e143419681cf06c202e446488e704260cdc28d8145119e19b4160889111a623cc0dc8123032e1f1468484c511c210cc46e44498ca2073a18dd2e7039d095e0ef81d903ba3e5418d8f44828322c412b84430892077c0ee813f2292009400b8889111602dc0a04449804a005c064832d016e050446444398eae14121aec6d9220d0cb60ef81dd027e452446a425784ae23aa18dc28f1db5095e25b889084a707640ee92a51e9d050609f81cf047607640ee833d170e17fc12d413f839e08ec1298257027e050419688f71192073c18d844906ba084c27f88b886bb150c2a888c90c0604fc19684bf11ee094c0ee8fa70be224e44628947232a1f546cd431b827e050419688f71192094c0e78439091a084c18d835c891b22e427e8936887322ec27e8944863723dc09f832d097e0c6c464435d827e0cb425f88f71192094c2a1855103ba180c7d385f1115625ba18dc1cf0e8a12343ef90e90fa634242168931232e22f209fc14109d612fc47b88c904a6073c2a185510872084c36885ef0c0611041ae9229027e0c6c3e988eb11b21f7c1b846518476095a2f7c1dd03b212fc0e788c90872084c0a088f704a608ec5c38fa7014e02cc375825d087a10b43238407003e3e947cf8fa1076625046d6888e88730cb447b81410a8615442f784390c0517be46481cf04a60cb447b8141097e08ec0ec81dd170e02cc12e8439888213e449b41419192094c0e7823b03b207740a084391cca02cc12b443984a60cb421c892d028212fc47b85430aa217bc6b190068bdf14442858937126a070c6614439828212fc46481cf03ba084c7d1843908123e9a21cc1cf04a608ec12b81dd03b223240598e64828322c419684bf11ee232412981cf0bde24b41098141087117be46481cf11ee366c3ef87d3232e0cb446a4439a32e1f643eb87d30f361f0c43692d30df222344a384391a12250a196c6cb03be0774192814b065a23dc2f784430d1e13f432845ef83be0774192814b0d4a029c2f788f70e8a04fc25f8aef11611a9646481dd097e07642a185510d491b2e46481df03ba0c940a584bf03b2150c0128551002e02dc352cd63170d1a3e46084ef1185194627b89648bdf094c46c44bf91ee232412981df03ba0d2c1aa890311c622ea246c9e122d24a2219dc5d90f75095601e924684a7))) (q (q (ReplayFast.packedGroup 6 0x1afa0e8c4cb0e5a1cec435813718d60f440e886be90d71bb435d8c6e8faf1cb439d86670d7e0f443eb4869992a336c61b47d38fa61aec427c3d1104b31ac3eb8d6d18de118c66d8db28faf31ac23d84651b16313a3e9c6a3099601e40d6872d0e76319c35f883319be1eec64a846710491eee01a8cb28d17132c29085250cdb27f424f84b713f5132e195800f0772100c171409b8136113c2338d1a889f1cb429085250e76337c336409b813631120e8c1ad18ce05ac0e888228137336c68d87d908c6345203cc079089e1cb429085250e7619b203cc44f19be026c68d8079057e1a2a03cc07918ce1e5c87884ca81371604195800f0a4214940d081a90a462e8c04d813d21e21e5c33c851721aa060a3cbc1ad0a4214944ec86eb893e275a04dd0f119be2f7c2338bba80f3169c6c3807901360cac0078cdf0dd6100c6ab46eb8b4e119c03c464b88062f4a04dccdf0c9615842d3809a8c97119c5ef444f889e0cac204800e889f33142d781a10fa6113a2d7c32b0816003a279d14705cd113e0d481830656003c39a872d0a42148c60b444d8fae0b8e1d782e318ce1eec5ec83bf1a950b8e1d783bd0f2d0a0611b928283a321ac43341ad835a113c13f832b001e16bc171884f0c960a0415086ed000e074407981190302301a140c5af09e6113469984670501192e279827f109e209422685d188ce3252171c5af09e606b4227827f0656003c1718bcd177e2f1c150865b177603cc9178bb70dd6001a171c84f18ce16bc279844f04fe0cac00782e318f2209432d810110ee026c2ae8ca085c7213c63383c30b5e05ac419844f04fe158c04d810105c6192c2e885b5107a211482b87af1832367c16582351af9174629085252289026e63383c3013620cc29085250dda17448a291e6909f16bc42781ac8b5f0cac00785af10d2118c2018d6c90d311942d74867806a017403e45af89e6113464a8db3054634ca226c44d19be336c2d744f3889e13cc4338cdf1a7a343a433c4f304fe473c0d687d304fe07cc5af44f38a4614940d687d310ce33542794867889e33c41528c4089e713cc15284731a6513ce13f81ad0fa607cc627846f18bd06b60d6827f09e6348c68882a3054a31f462290f500f1214e011822289e706b42918525089e33b466a8d1b09e61a2e2338c4489e706b42278ced04fe0cac00785210a4a03cc6dd90f1245e347c63e8c09046e414a227c1ad04fe113c146828b05121a2c42984f318891a2e6378ca50d16361a429c825109f1aec0db48258656003c03c86ed000e324c5fd444f889e0a4c6a28cdf08ce34ca227c263089d1f661958403001d1a2e69192451949113e0d68d1118960a043ec8c83248a01e2140c27f05020b8e625832b001e001c6498c0a850306b4688827f0d7615cc8e485470e3106de2908525174506b613f81b7023e06dc03c829f052e06b40b58d44835b06dc03c8297053e35140db8079050a0a5c13f81f705d233c42c0873b035a0b9432d923904f106de42982e9036e040441241b790ce0ba439d81ad05020b8c195800f19be09fc29281b7192a30dc42780f31b76122c641922f19422fec11c8a8e836f149429382e90e7606b414082e522ae0b8c32d827f052a21a466f872d0a4a06848708d2b1a66122c3458ac5036e2882140c86702d6337c2928527050221b48ab915d089e317c62a8bbb091604f44dd444f90ce05ac140886d22ba0ba466f852505363254427844f091626ea436cc3b053631ca433c2e910ce2092434c72d0e760bec36986c690cf0ba439d81ad03ee0b94140885390a6329414c8c8290a70a7414a8d4485030ba48268a6918f20a046414825904a330462282951895209663e8c37052e320a3efc0e1209d1f761768b4e8fb3365c6a282891a1d1f5e1dc83b117a51f562cc85c88fa749146c347c58c7643623ddc5250a4e4c123cbc3b70a4a149c6a583c319922f4a3c4c48b219516be29185250b5e33543c48c5e8e1b1ebc47445538b5a28a2279d0f118f90f2600883c8899714842928ba30d76113c622813d1775113e09b813917910cae39a84f30e5a13ac195871287f7001c610432b8aa6337c19584750f2d0cae202846d08d20cac2a9844f0a4634a46a88c4f099643c464483fb081a30421fdc23302d228e2195c553089e1cd40d48d5f08020fec1958cd91a52313c6088bdb045a05a45188cf68aa71cb439a84eb09e61eec38644f3889e148429185530f8a13b42798a848f8b148c290855314fe13e453d47bb8fa61eec66d847718de120c3e247d388d611a43e2c4051ad91eee6d984810f2f10146ab478d8176181c2f890cc8de310f4130466d8d862e8a227c78d089e127c5d0444f835213ac0d081890de2113c336840708d234a2227c5210a4a148c592844f165119b63c686f10f2e13ac0d081a9030e0d441a5833f09e61cd439685210352148c5a68b7716d619b460089c710491bc63c684eb034206a40c38cdb0312148469986f1080e0fdc2068d5717ee1bcc5988235090232548788db28de31cb4290852316522eac1a8834b0de22d345bb8db3057a30023cbc5210a4a148c5d2844f17551e3627581a10352062439a872d1a051e266d982a7192916be2d78c6f186e0a4462045af8b5e343c1478ca48137017402f809a8ee31444911463f8cde13fc37b452b93d2267c19a89a084d7) (ReplayFast.packedGroup 6 0x38324b3ce6d045a3d2a4b2c233044e3a024b1c921148a0d2c525495f86620d24521495b9f463a6c1148f6692b315e433f4957937a2b1c1788ab492ab2b744e184ab15d1045e0ed811692a713ec27c8a2a92a31a742d2494d86ca06ba49dd181046a46041158fa4913724ec7034829913620a427d8a70927724ec70a494b85ca0b9c15683109293010c4c3494784623e924a2c9451bfa08bc7004945845608d4706494382560c3a4a0cb8717ca08b41198f4e927f39e41178e8e927b14ec2a3867e9277089c71749398ade43e249bc137134d24d62f3821e9267179c0db492f8eb61afc39e892e92130d9418e8908925f1d6c35f92eb125d24c64988239045a3e72498cfe104623e6a497c7310a4d24b603983a51a4a4882495d1c700e635ca494c52b1355249e10f821d0a8a4952492c7550e1d248e2ca848b058d24861a1834f06a2299248fc0552571129e4de84a71375246e24881b68dc7027c11146a58dc61b7c35249198a42437a368cabf0da22ba22b5c56b0ade29747c24913918e3cd2488c7390e561b0a07fc0ff2149243e4db84b7159924362a586be921717743014909835e03dc42749058bba1b9a317c5790c5e1a1a481c5790d02180a480c6010bf61a6a47fc59523fd1d363af874c91f71a6c0db48ef91de4a8c1e0927e91f3416c0f780131aed23de3a985229157416c0f78011115523ce2048cd091e30f3c10648ef9d463aa41dd8dd891d30b7c0db412d831a04b2473c4830fa523963e9848715711f765a187dd13e923866e1869d05a123762a68222835306a425b84a516e923661e083bb2022405c235901291af04f409c8df891ab3cdc78f83c11bf1234e18c8ba291a311c42438eb2919b03e489048c99cb639842378e5c918f11f423f8479204923162cd83a88d3f1a7c78e8df7076a3c8a34fc69f07820ecc6f8469f9bde0eec78a469b8d3e1a6c16848c38d661ae40db48c187860edc6ed48bd8bc20b4245dc48b0d0522e6595853d21a922de1aa89f8916b387c7ec83b51fb522c63f49252915b177430187e9112d1ab645686af0d5a4032457c03d110122264448ff7076e3fc2444c3b1077a3ff21c4cfab11120e24708488987660ed470945498a9222247f848ad9fc61aa47ef48a18132228410e48ab8a760832451c4812019225e4428602911f1d4c387488d82fe05e40d7488b9e7e3d0c2348f4091133ff41e08e24854f3f8c1538ef4910b152c19548838e0a1652440c561193921de14f8f6c90df03cc01640dd81ba03540d7486d8afe4c72435c86b1ce21574737486b8ac615a475b48698ad215b479d472f8e7a1cbc36141738ba605ca253c4a7095626da427c48b04f1179615182891f9d137e26f83ef8bca0fba26ec4dd04a516ee2dd84e68f170d943c581b6905313f42778a6a8d1f331c585427190521a3c760426b84e209aa419c02904991a66120869880df01bc03581ae87fb157c82a407f80ca01fc03183fc904b012451e47d98046046a3ebc175035d1f4e3e987d71e62120478c47d788d211ac79047d3a50e3cd23cbc09f035d1d3634b91c48caf071c7c943938ae20e4c8be46558af21d2c77e86550cae18c4301473f8d2a1b1a39dc3cd093501c6038813d026e3afa038cdff02723792003c00700e11cd600391d48e5b001c3a6459b800e166a318c0070c6118be003862e8e07001c5a445dd800e1772364c00723c11a2e00387028cbf001c64d465d800e36fa325c007260d174600389728b7f001c93045af800e19722cac00725a9149e00392bc8a4b001c8604523800e16fa290c0070b29132e00386c88917001c32f444f800e482a07cc00701f111260038448889b001c8eb4415800e43aa1fec007160d0fee003886e879f001c893432d800e43da195c00706590b8e003909083b7001c83b41d1800e40fa0dbc0070e7d06be00381ae835b001c32e9098835327d424f89f283430ff425b92b08137152c3614079800e05d48474009800e076c37f87050bf6449c168400780121f7c2d78007071620942318c6b19be0fea003c7d9000e2092007c5911061001e3ec80790656003c0038c11195631ac62740798a4214945d187d9000e3044004832b001e1cb429085250e761b1c20a8d691a52363c82982351911001e3ec85210a4a30fc627800717461f6466f8d570a4e00241e78d4b091634a439681a10d76438439a8525035201e43cb89f3056e19e41948a0d066a27b203cc5210a4a12dc56c400980f2113400481ad0fb248dc5e940798e76026c174872d00f21b0c0db407980f2132c004809b027a0ba40d0832b001e337c0d685210a4a06a439d852317461e5c4498517246e32fc6ab8467189d01e62658009013604f41748035035a0cac00785210a4a1cec2918ba30f2e224c28b8181246e1f6460880791a5208cc8c54079995a325c5de400980f20cac00781d110d2118c00441d180f2026c174844f0ba105ae3d4876b1579026e04d832b001e07440b582e30c9505ae3e98bf1036e01e45df81ad0d461aec633816b10662264659884500861ebc3458bd28fa71f4c23f8bba889b1f6422647d399b611945ef468b80f22efc0d6832b001e10442078bb721722fb2171c38b07620b8a0e8c09b0d1607440db46ed8a7e171a0e8c7d70fa601e40e88ca519be1aec15e8c9508ce1bb20e8c7d30e5a1cec0e882bd109e)) (q (ReplayFast.packedGroup 6 0x1d040c742d3804a0b4c36286670cf2068489686950d8e1d7c1b68a3915ba12dc4da436da25a26f45748ac703760db41b942d385a60e7c25b84ab896626da1cfc2d3159a0b8625d89bc85a7169c012843f0852074417084b7137e26e41698d0101522b0a170c017085216f42e085a715ca2b4c30380bb1a022b1c1b1875f180228948f68ae90387432433c8555038622120e8c98d096e260a06ac0d503a10096012874284b3107c05d919c804b2ae401282590341009601282e086cf26a43a54025804a1d7c51641c38bf61c3a07fc09900e3091492f4025879e2ae4038802501fe2a9c4d78a9b0956185c55240ff838603fc4da82eb13620d9c32640ff955e0bdc1b380ff0351070e2e185a71166244431189b505d60d0c4d888f703860e7c0d04623955e0bdc30b81a8804b153c3af836300e22ae42de85c30b82169c012855714fe1ac40d0912d01fe188c44886b71379188e17684b7156900963af836300e20f3c55c85c30b82047c2d386230cce1ac448586c3137a26fc4e185f1004a2bba361c5c3027a193455888d71c0e41341418e1a8c9b03fc0d046238ebe22cc48886c30a461a544aa8623137a26fc312885b105647ec577462385da2ad42558ab280e301c42a7caa7096e26ba038cab90b86169c0388623225a12dc4da854f2101188e038872f0d622ae42de85c30b82169c1b18623112226fc32685570d6f0cac4cc860519f1193655c85c30c4626fc448836300e21cbc1e789c306a206848f986d3049e260a311c4b700e31cbc3588667079e2ae42de85c30b82169c4de88eb15ca01c4563834303760dcc3f187cd0c462ba433981a102160aa413190a5156a339455f83650c99188e0dd83430be225b438f862280e323ac4de872f0d6e1ac41e78ab90b7a170408f83630ee6155c00c832b023217742f1810b00e2274c1158f028ee70d8c55c85c315ca26f439786b70d620f3c2e0890b15d217c471081371e06300408c472f951e1cbc48883cf157216f42e185c10b4e1dcc44889bd137e26d457889c314f60caa3b9c72f12220f3c55c85bd0b8617042d38773154e233c5548a9f0956434c55287e50d2a215c195862515591dce3b9875314fd1dce1e78ab90b8612dc2d38ac715ca2ba41a181bb06e617c43f0862310a21c7c33788a48da716f42e185c10da63bf45628659231e4c2a326cb070655185e1e58d7285c31dcc55c40ff8b820b844e4864d214a03fc84a899f1aa6185c35282e2960f123422c4af393ce45cc9614af1a1a61f9442b8624958b1adc3588ac495df30044cc45a1a12a279c24a84970b4245ca56ed0d306db46341b64ad794f6327a562c32b0b2a1b4a312c5f10c492b0e4cc8d1d13692af62608ac69577165c2e44ab9921e12ec25989bc95632ac4176910295632adc2f88aba8387270c4df89bd137226d42f881c30c0e49ea547c75f14ff1b0c53dc69503410a9e1538f5c84f703dc13d4a7184f2063498c489d913a4692534c6a5064d299621e80888df303843788088894310ec5d14027a082009c23c84a0804f410401386f891cf239c4634a5d84663ada4f0ce9f201526a62a689e092e317fc1304735808e05f40bb873492d729e425289a8928339944a046fd8a8a44ac37e434d8ae216f444b42a3869a2d9a144c96b05460a247e5496b9eee0a347aa44659eee11947b7482f88f611947f94271905e09c247dc9db1ed1239638286ff11f51f4e0d1897081ef03dc4b5448583b6046a236c8e50fa612142364a4b8eba1d5c17d4a438d2e1afa51fc6db0a4128f62bc85dd0dfe180a51cc4b7138528d6101885c87df1c0436c83ef082d28c6935865b129b03ec07b894d04ed28b639f81a092eb1d644ba4a298e0227a2511c0c1091a25ea510c35506922d1a506c5e70bc6230a4fec523060d27ee3ae86be93ef1d4c38848fb86ce23ea4fad1b517451a2e3f4868a93e7151429e85c893d31cc439386be8ddb151c37649e593722ac41788ac292f71d4c4bd49e18a7e180a2a9c553144d277e00a912e93b7276c15082891ddd276e7e2828f1e1d27667aa8ec305163d824b8c19b030501fe00d807e80131804004463f86a618fa458c6d51cf5160e00b8582865f22c4197495f924225c2458c34312bd1b7e22288b0874315541d042738dbe09ca2fec65b199900ae3ac802a871f0f4c1c741f78bfa17e400b82d0812307dc048462b8e8a18aa3bdc0370ef5232e2ea88ca938f052c6d4436d86960db21c0c237070126ee35091668a4b176c2924505802e14124cfd0a50406485a489c2a105463c12473c47511cd231e463931091cf11ec489446d88da239c810420b8a8a006c10546658cca053c8434543a49e150a3eec7dd133e276417589e4933f0bc417b8b3a92d703ec0d747eb92d62b343f58ac084e709cc1934981943a2b441a68ac086330c6424c48e5957223948a687d281f303e4364497f8d2a4c6a470c8e1036d25de57c897715e50bf658482fc92e325c491d8b1692fb1d54389497392e62c4a4bdc54b121a1bfc0db49798cb20b1a482c14d1209241e48389cd09762c6a4bbc34d145925d636c81b692e747a459841138222044c0164905834e094c0a5890492e30d1c1a28a3e879f2a4425b89ac812302441e7496f9a4a258491083a48f171d6c31a86b50f1525b63a286f5231a0dba4b5cad1159a13f450e49698452) (ReplayFast.packedGroup 6 0x25da30bc6170c3e0d9247dc9db1d8a23ea4d8c9b10d85282657f8339146527e670183c31ee527c6653824d05a6499a4f7c7310e4e28f24b7c96f1109279670c8e4e84e709cc16849e3847239ba4e9ca95242a2a324add21d12b5045639a811492e725cc50c4963a19e0b6c97e490b9ff63f041498f06909f08ac7cf46b994762cc41a08b048c5f00f46e8412d9ae604b2148c28905211766510896286cb0d9442740c189e2005c06086b50d7a17642aa86bd0d760e0a2ecc5c30ae2117c48540c18bb218bc27888ed01821bfc35986b90af2005c1b185dd1186288c20e825a91271774449462f89e2176447686b30d7215e41b183050c5e242a2ecc4f10bb21d4c4f4838293732a9424f8aa68bb3190413084f113d2190420483f513521d7c35f869502a2115c0fc42198bb208624d8c97306a228aa4bac7a32465254e28c851d0a3e2e52392c9530e4a2ba2325c0190a96192a34dcb69094a27ba235c46b0d3525b651284b71331259e36284f0851f3c340d3cf67051e3f0a03cc1a700f11e363a0878c929b186c51a48bd92da2c2230cc61912991cfe3ae873e89bf0d8c4ba424b8bc6092a050c0a109bd21be0ef886e915b077445e476d888a22b203cc19900f118ae284876c8bbf15e42ef41bb837618aa4adcb31165213dc51d44f188761d0a0aac71b0db2055483e44ef89e22a0c54384ef14f90a9e153896712b526ae2749252933f25940b481671cad2606204818a92f34a6c700497386a60d3c54b496f869e0cbc19b8a5092db0d0c19b835116c11b1e3d1904289e31b1c27e84f11759259677a8fdd02ca3a3a331c0f3214e198c13a493388f63fb2489c5e102a6464a43bc82b036d03ee13c827701f64452125c24b23e90a9e4b2895a852b0a9c14a891310ee3b02489c299052e3b22153c2a712263d7c1528ebe8e7b1ca439e429585360a5414e8f12895b24cc71b4285850a12b24abc0f704e9052600a805524e902960a480a4840f279c841820692ab00544a2cc130a8e308a1b2c36504e924768e3896e81e303c40c545e58bca3d5c1468f7a923706e48cf47c1a4561f0488243298d4a0ca248cc6ff0e0a2462363c6c7175d20be417891c8b5f16bc48d490d8eba2432078c11b01e206222cec1a5033a060a129c2d905b6251412981ae840f2584103859d00d6109a274c72b09d1254607b865c85eb1ca417a48e591ca0c3a4a6c3a312a11bae25b86ea925315c455d417da56628720bbc17d02ee06ba464d1c7119242523ecc0130fb1246e89a84d51236253246bc92911ad1c4618d871085233d847e082911ff5198e3319208928b06bc190827a927f1b648e948b7927e22dc4a2494d8b5e4492235d03308d507e63a481f8928b4b647bb446ba03a11ac814493f9f023de47b8469ba072408c237902e89e71a6c27949339c8e38d42358e3c92630ebc2e4492988ea11dc7fd4911861e23ae84a8ba2864f331c585832683f307e481284632061235e804847b1fe90c9e19383250cc2053a468c14d09c515061fa85409193232458548cf87824a0a464ccc7210d22de24084691ef51cf639887390e7a2382459c94d04f1229617f86f891370b4c4f390828d1f1a3c61c48938b360b42448cb0b12f21172373c895109e09c22fac6e70be9221654e8a1b06662a7a441d27922963cbc2378f1c90a739048169017077640a2415c5e7063e214c32e47eb919223447528eac8e4b13fc512464d93021faa1aac9730c9a2de41aa8a608c9b0d2c1a48a8483830704392429f8c9a2a32143c4590c6e0932142c285053e0a1c77542859e260a147e446e598721b9458547e5808200dc6f64797813a1e5a3d1c01521411e462df91e48f1f03cc2e8471f8f1e1c7c4d0478f869222da3b9c7731bbe0ef46ec4773877e0f0c754474b956a2a9c17689bc8e5f061c20581828e3f0d2c4d54625863e1892305c94511350e66305839885e70bcc4998cca8dcf42a41c646c395121b0c55641f791061bfc2cd81f68567014c15946d3851a0a947744533871a14cc44046c789ee2ea2361c35514351ade17589e28a5714ac49489f9066627c2358c40319a119364c580a9143918962f386e68b4f188c2d389b68c4712ec25c89c08b4f12f45674025804a110c2d3461781ee09e22e0c43b0b99169e0129109122912be76d8e5904623c42255c3c31c65129e1e08280873f187484180c525690dce21f85cc804b00941e743718d360b92169c61d018a0932012c02505a60db621e92568417090413e845904d6087c105821c85a7009456b864700490b0633684a7098212bc56c427d848234e20e8c931127e3a4a0e1c45f24661f2c07880ef01ba47920dfc0f704f904ee130845901ae0932012c0250e8504e650490e5083d00960128139225a04ec36286670cf2068451c86950be21b1c3af84b7136a13e41b8834b058104ee09c912d027612ac25b81388277009409d8a7b112504ee2d3813905a600941e58429087e074409d89c3137213e43d1413b827a06846b98a3903823684312885b0f1e42b450f911f13c904e61698025137a04f409c813b0d8a19e40d08ae90d2a1b1c3af8957158e3af4852834b17b637b209dc9bd027612ec566413b8b7a17042d382d3137a04f409d8ae511d60094214843f15a607440df836d158e2ba41b1875f03850db65728ad3215a1e44312418f8be2))))) (q (q (q (ReplayFast.packedGroup 6 0x5062248f5b05d205047e482c304662a220f1c5e10c8211247ad92cd07ea10246198fd102aa11a424183af1f9e3bcc89a866113ee17120a0c2e9077500fe01f8fd508923d6c0f28e8d06b23f5c01d87bd0282078c7e583d1123e09c23dec4491eb607943de8e8c83cb11247ad84071f9620d40a0403f807e079474688359f9211247ad8235081a3f5a0f2c835007d01e62248f5b080e3a3411b84051fad00fe2248f5b0ac634340a08d9f03ca34bc528803f1f96387413f802f1d1a3bcc1e980792145225e033909a8d8f18ec2b888970f890eee2248f5082d7158c6cf83bb02d5035606a86c6906b11243de8f5a8893112485588348f070e343c187f0954b15dc55d4a3f8b2e4172224c449106b28fc012444981c2363c7ea84491d1a28fc7df8acb01123e242c683d31f961abc41a444981be28fc1628a3f03b23434552817502f60444058844900492a967e48aa51fae44e47cc822f217e391470e8fcb006e2aba552ca3f20c60b1251fca3f1f9244dc7468aa5045a44fc7cc8ab180262b0a552caa51f920ae47798a3f15623f5489b8e8d02c6343456284450d82338c50c4ac5947e25a45524ab1954a3f2451f84151c3a44dc7468ab11f960f042b0913f00262b0c7cc822d011a2b140648968958b3f2c74684150ef63872561c94b24092a968bb8a3f954a387451f8ac303e60efc7e54ac3a0d63f245618a3f03d92b0e7798a3f154a38747eb8e8d0472058c5588fcb0ace1f24431800b011e02343f68fcd1f32415c34c811f239a3e247ea8ab3847633ca558ca3f03e52abe86b8fd51c8a3f2c1e08aaf19d617543f68f9920ae22e451d823b178a3e22557ca590de6102c7e84aada61a1be2552ce451f9628fc0708d4d08fa3bca51fc2b91de6391423e8fca93e3195c37c4843875e457a3dec2331f9110568af80e1071e030203cd08500c6004403c817b08291e0e04687bd0f0627c2420c08d107a210c42090750f0a27c64248b45015e0d0420d462f871a218c3174913808200f473046d38da63ef478248d78a262e8a0b7c72902dd217e00b885e91670c448d4830e8a431c1c38086790a42171a38fc05d147d19364f890828a1b20cc12d43ab885635621b4c03b195229421aac50d13d1053e1aa83f5028e19042bd864d01821c7c479844b2106031420483690af215c429f853d0a7607e41d588b3029e22fa459c0c506d20304459889b0dc622fe1ba81ae91671d3492b464d8c9a051c321471f828e23b2326c5790b1f15c44b343558c82096c0a3c0e1004a15c42bd814701c2163c300843f088619341aa84431fa50d5622189ff06aa130438f464d85d219322c7c43f01c20094955858e912b286459188bf1659163e204858e8b430d24489458f954a163c2d0857117fa15e466881cb0afa14fc06f80d7116604d4138843f19cd16862c78cd1254d163e0a3857b0af215c45528311060e27a444a88f70bb2235a0a3c58f0b4210240e2857b0af214fc0c4814d028e11740fc4aa581c200922d0c0df0b1f190413086410af62a940608409081a14fc29e8b5719a2112c1fa9083155a329c0c5858f226a1682556c1c719a24844169844a954b190412d88ed081a102401291a70316450400d806300ce41f4126872b1801094e12988b2953714fc29d8ce8952b03840248082950f20940124a8389aa03e230fc445011104d609a81cb06c61214823811882372a0c1b181350396046c06b81da886f04d40e58363090904d621f85a71536035c6688377086e2a54541843f009a093c0298015002600441b18445060604646c8851302ee187c543930b02692a6e21f8ab8952b10fc547c9ad151a110c2608a90950f23141d487d323be2502541c43f060a169a53fc7d3036d225e292889693af0f2c63f485f8aaa223a10bc5d5042d1b0629286c08f9300f46dc91a08d6f1adc4eb45f3a0a23f9c2318fea8a7315943e4876f0f8e212429c885f0be629f62d486708b97172c21e87a48c87022401246338b2e0f2c83445af8c8618cc2d74a618a0e487a528c03b208928fe01a8c70947b0b4451f8cca9477090410591cc929745dc4a58a09888a25a24a5d17712d245dc89f801320fa0ab42be84512246068c36d82bb049e102412082f513ee252c187449b8746126a4bcc3bf076238fa4b7c2df041125a64b48405018125a64b488ed060a495a4b4c8f311d923666ea8979046625a2256c4ad11b211aa488d111082d22464488910928f251c805491d9f1a079c7fc488592c22472414c221043a179c6e747d38bce088232fc017191e27a43a8888e882700548bf44118826104438a42d785ae22ca277c7d30cbe1f4c227434985b209ec0d7433d934e13bc262882886670ccc19e8a550662297a19ec33d06922d6a2ddc13f23be16ea197c32f12de28244424a39a00a0f0c7154625891618940db461fa26a187c3644a37813e28341114a358ad22d641ac4a338d8a4c6c3434933887e03a2232c93308c928b61df83bd1c09288e8e392210759154e2a98a1c8ad715ac8774a21998e307428b4a1f8e2a452494c49db8afe4be24afc24f0056464a477cae30aba159481448e984723802199cb0d146e0ccc58148dd802e0c6c4fb43898a920e2411688ee8c2f0924474427b813e0c7446e827a893b1cf424e40f781ee185a139d08904e517664af85d892ef244c22845d98bb2) (q (ReplayFast.packedGroup 6 0x8c2e844a7828e1142229c99f12ca3a440b18efe80570884204919300561162110c0e10af217840ee8451044200942298245049e2392229c0250af211441108d6f12ed088633c81dd0af21d4c2f086ff0c9625dc110802324d6114c181845888a74a7422c427d9cde3d34116929e833f180418d88e082f3126424b859f075105ae22f91590482315c13e8459013e0b7445f412589620f8203dc07b1d921ef479d819f1e4205ac3ef81251bf505ae79c819f1e420ef43de8f3b00f61e2476441258faa4c3a03dc7b9033e3c843de8f3b0ace04946fd871f1daa01ec86b8f3908a605e4782407b8f7a3cec730807b04723c4a03dc71f1daa04946fd87b9033e3c841df87bd1e76159c730838d0fee1dfc0f28f0500f63ce408f805d02d60efc9318a8d0192098421d8305139d01ee0cf8f21024a37ec1df87b90f7a3cec2b3838d0e3e3b5425380c900f51c7e51d8ee7024a067c01281790f7a3cec0cf8f21024a37ec1df85671cc208c438f47b9833e3c8402180371d9204946fd471f8e3e3c4a3c4c19f1e421f549414783884236d203dc3c10ac201ea0cfc19f07a21e0c1f88f2b08063cd42028f3b080e39844348172833f1ee40cf83f11e55067e0cf8dfb024a3b241c78f3b06b21e9c3fc82371e72158c44a4173811e0d640b985d3046e0da427b8a34896320343d78d2e833f067c2028f3a833f101c7308f391c8a3b2411b819e88a70f0c5e1911d1959085e357813d10f9067e2ae8d9f0f4e1fe445e407b80f6002c3bd416b82d63b9c10b819f1cc1085e3208f3b042e37ec3c48f210c42232c1e084b0833f067c76486411e7605ac77385d50f123c842b382171bf600dc31090d71e720f04481419f8c823cec0b58ee70baa085c6fd86210456067a0b5c6411e76085c6fd86210c8e3ce441a8ec908a64bcc79287d502d520d63c48f21042e37ec3238f39078200dc3108a3b130e3b523c4c4b10c823cec2038e610f123b9c7228ec9046e085c6fd862108a605ac9798f248f131e243dcc4071cc11e263208f3b0baa08c43c48e451d911e263208f3b042e37ec310819e8f0703a47644761808a4b1a041c0450105085e2228217011112c63238f38891312c488d42b5865a009210bc2b5024a3b243ef8f390716038410b8f3b0182122442287af052a3612244c7df1e720e2c07082171e76030478286af166a23ba10bc217024a1f547644217875e04949418ec8824b1f7c79c8c6d009244fc79d812501c20484722825b04c214f429f8f210476457c1d783cd042e3c947308c0d0fda1fbc83a87670ed60854773915914763b548658789191612247988f0506ea233238fc9130f050ad61e98f20842f391438f4125809244fc79d87df1e721574310861f075e20d479081251dce28ec76a858d11020ad4489883d1172415c11d9078824b012489f8f3b0fbe3ce42ae8621215625bc00187611e0a422c156822f007e049418a884720ea085a3b0c96f009244fc79d87df1e721574310861f075e20d47908859088a0ba4789822f024a211c83a87b9047611643b08c01217d25be024913f1e761f7c79c855d0c42187c1d788351e421754481c5f5045e3c4a477c3cd1e4921662ea8e61122608c42fa483587a6187a3d4d2f710191c7e20588e682f3037c1fb8f2b21ae3ce489b8f3b11de3c8478981790c421ea46fd83c10e3d1ea606f8a648e3f174c86b8f39006e1c7c2fa823b045e22e477341799e26037c1fb8f2b21ae3ce489b8f3b1e42096c11d817907821c7a0bcc0df04c20dd46368dfb217e1cb40bc88e68e3f236c3f684a720ea3b5451d8ee7045e2162253c7ed20ae00dc2c6805d130e188497381fc88a73b5441a84a71cc2114c2038f2088a700d469787a90ed6158c2c683c108a612f438f44a7906a00d469787a70ff2158c3de8f3b117a129c79048bd87e23cac44ac5d3011e0da451a83e3080613dc79a48359daa20d473082371e7619042028f210782079c8628938906b1f542068f3a8fab08d478947bd880a1024473473583162862395c97503da0ae422f817502f61cb4012454d8362096a286d1b114a60caa219c04701c20224040845f00fe10ca22dd2c30e8510ce02380e10e9e277c8a1808901d6411c926850d08b6116421985e104362442219d0470a1a116c13084330446189c97e8d590c82105a22dd1a708b6088a286c287180206c4395850c850f0a1c130445b8a9a14f42ab8d1d0cfd03ae22d80e101d61cd222dc4450697117c39a43318a16062a096c12d08b50bf645e82fd168e2be41988b4085fb1ba417e833f06962cfa394c4eb11fa2b82330c09d04961f4c19645c58296198c1924469912a2c4a129c48b04a511262248237046a39d2224cf8d046639da20ad31712f50d6e1af835b15f50eee084810b14350d962bb87d481231cc4394809112dd0b6e39482db06c9078e2178072828301d401240798af245f492988c3120500fe2248f5b007e1eb43fa80791f9630cc0a083bf1c39050601f87ad0fea11247ad80791f9630cc3ef83bd1fa901e603c84071d1901e60a08fd700f211247ad8569007e1eac42487a70ff20fc42018fcd1fa2023c846836909ee3eba0a0c4050282103474641419f9605047cc803f0f5a078c7e441e5877e32b20f1c4491eb6010c3c283f908123f420a0c03f0f5a1fd40f18fd502823efc20a8ceb1c39) (ReplayFast.packedGroup 6 0xaec15c89690056391489b8cd30812062c6fa804f001e38c42438e22809f383c2438e16801f28641168dd9090e378a006c969001a0ae40598980801b28244b4843f057239140ec82ad06e215f41398969001a0aec0b0400d9c8a15f44b486df03b20dc4002800d143201d42f582e9085e110c0af813b08d22a2c0a3807310e2059c2a4400d9c8a15f44b486df03b244dc1b88075085e057c09d814700e60e22002c2bb009e00141b8857d001e44fc008830508b20c044b4864101ae1b7c126820d0cbe477a002ce4505760ae4002800c809f04c463b8131009e07c429d80570572001415d800f01160fdc7948f1f11aa0514053807b1e6e0ab47788df91e2200dc2af838d0fda1fdc3f7907520ae04843bf876b0596024c769805d07fa261c5e2807d0d4e246a049ca3b04123b9411d8315012608620a2c05705760ae4002800f255a01ec79b86a9132104c6722800500ae0ae472f82bb00f6003c79b855f011637e478f88d5255a04c41058ed30b1a18bc45787ed0c42415c6e2825a82630ae402b808b001e001446a8f1f1bf200c415d807b1e6e157c1568ef11e2209fc09882cb024232da098c07b0abe3c7c018838d061e3c447788ee5062a1fb411690751c963ca43fb87db06d60d5c0b483f31e6504863e39057183205147698a3b1dc9015e89f8057018244dc15c898105720ab4007808b0afa44fc008805706e2048415d813112d109ce8a491df04e504c6098816182be282c9894121875e1a7c4b4864102be108c0f1813a8117391400282bb0572334c006400f801e022c722863b0b9a030621f80c08117003c31d8577060a0c0472283710116454406086df0275022e31d862d06ca04ea007c00505760ae400680e9000a0ae415d83d1001b4c2478f400585760ae403d847b0007000c1f882b900060aec1f988c680070aec15c807b055a3914001864f0019000e2f580051c8a000c275841680070ae472282bb00f6000c23d8f1680070ae40028e45057601ec001847b1cb5000e15c8e4501160aec03d856502c21bbc2e985f7108e0ab45f0841900062294070812122a642f418b8eed1d9e3c540eb800e862f00f452c83af0111000e15c80051c8a022c15d807b02c20ab41748003001b11ec776400384fe159437785d30bee212c43086710d4621343fa837f03ae003485d8585000628ec18b833b1bce16346fb433b867633ac2c68ece86773d6478e43178aee1c62001c6ef0aca3b74001862f06760ebc8de4003987a3b5c76f80031db90016205837c80070dec32781d70dde15942e98da50a7242ec423884b0b0e16243fc88610ce211bc35385a90b560dcc001800520e20f8c92e835f062e20ec268400d8dde15942ea841b108e41d43e3800c86773bbc7938ee3062a0cea1bec5eb05761c5415d82b900f60584377808b152d0036327800c801f0df4007416185720584137ce451e0d058615c82bb07164c4a07bc0f70111022e15c808b05763914989408b89020aec15c807b055a09fc11c8e4508be28ec2608ecf1cb63bb445c90d721aa193c11d8f1d0a7a14fc665831325fa022c6f78bc50f6a1dbc137816101c6117478c44c185760ae423d807a82ff03843a7408b85720364045814b155a05fc396448185720aec7228481045e4c4a240c2bb057201ec7228edd06c612042058ee089670dec2b285ed19d61fb43f9883110c229f21eac05d1d090d8e2f584af045e08e472943298b3a13ba127c24f046a213a127d0731e8d057e21f80f782be03da0e5ccdd0be21d0442a40f7a55203dc6c0411b9ba623a470340f78886243c08d8329049e0d8c0e592a90ebe111421780d7060603dc07083d5135e13042218aa687ab09c4722811f20b607bc008853b0752152442982a50d3d0ca61948443121d0ca6127836303964aa43af8445085e035c18180f7198a2a3c21b86bb01be038425d89af096623ec4de83bd07861ac44ec8e2304661dca0afc15f25510c6e22289be832f0ddc012415f860a36020aec58b076e16d2072c2d106361774389405b811a159c1bd85d502be05740188a590652218c3bd87410fda032c83a82150c1218a442d819701ca016c1ea464d81be1caa2fad319212a09e205ec0bd117505ce2b481728b43159c85b41e5806e07922cfc0c50c9901fe22f807e85b71ce416d4599879a1e0a299ccc5150d12c60358db089371a7424d402b888a00aa05bc04d016e129e0bd845f0fad035622f80d487df09fc37343738aba14ca1a6c5c30699052602b81488653159c2fa42f58dfe0fba110c017065107de22f8790835b1d540fb4155802e29a20a3c45f0b3244f436380248263111401590892292180a04fcfef02621a54985922d13ae4afc6ae890c8057110c07081470812114411082f506e6027c914845104420bd41b980a302aa06b432f802512be00ac01183710f9622421b9c22108a206b432f80250056481483e824f113a0c3a1b8cab1227d06b69258221004a114401586df0bc207741b983010a960cb43a9868b0db620ac10f86e320fa252c914801300464a3a015c02b049e06b41838024805700ac25341ad894e492c2f09159035a4a740e5824f0b4106b60ee8221094e1804480837107ea17848ac819b081205544d584050266492c01283110ea606b40fc437188b2492c2f081dd048a09041b882e706221d4c47b86db20fa))) (q (q (ReplayFast.packedGroup 6 0x117c364433b88be1972196c45f0ba10cae22f85be862f117c2ca431588be149a184c45f0a490bbe22f848a85c7117c22642d588be0fea165c45f06590b1e22f832a8577117c17141db88be076a0dbc45f036d06be22f81ae8573117c0ba811302f6001a15ad2cb000a4382157cccb12210a3600982f485170ce405d40fb81f64522139c20308b1031e22f8d35018e1212137c267007e0a947768de907823bba133c28b051a01ea11fc45f0569085612289768413112c2968511023107d60fa820903ea091410a420988be1af4157832d0f1e1b6c22f82af01e60b6c05e878f12c618920fac2af01e60b6c1158209055e07d41bb83088413117c16c83490f2e456412182090c8a1e92115c3750621085622f82af03ba1164330830306ea10dc4ab878b04b507d634180bd0c6a1bb20f2c34f020f041c05d41d58cea19f4168413988f611f403d40cf847241b2066c005153607d2064c2c7000a0b1205dc0bb1d82020c78381391e22101c1f884031cb23c2c0b98f0c8177020c1374003800607ca041c0bb1bda03240418acb017637b4041806702723c4476080cd046e08ac72c88111db5033676080cf1e1e033478483b32505033605d8ded0106032409c8f110b4625841e68599258e01cc979823b1e16011420c8edb06c6202a041c0bb1bda020c1c588252625020e76681391e223b0406680831e12033c787859100c2010c0e9856706f630cc4a48183250648dc3f685ed04561d9c82b8831107e0e6c64288871a120bbc13381290fa20b52067c0bb0fbe37b2041c0bb1bda0f340668ec102723c4406482810105033605d88431bd9020e0418e5881770efc09c8f110ace09cc72c88630fe221243fb87870fda1fe43b381d5006e311c62480cf1e16174c04783e1185a16846d283e30f9202ec30380cd0e8213dc0a186cf02da1e543cc880f10361dd441b8857083e442c2478b370c51033e09c8f110ace09cc72c88630fe221243fb87870fda1d9c83a81d5019e3b0401b83db03ca3b3451d8edb042a42cc906841b047602e43048b1f0e82258411f8f0921d230a457e4273819e3b0403a820b004907560678ec102723c442b3827314763b6c1b181d521ae28bc10581ed1e1e01ec77a827f0d560ae43f7876b0b6e16d42f8853509650ae609c88db1e2109ce76681e583ca0ab41398f0e855b00dc0904273819e3b0403a80d7004907960678ec102723c442b3862110c61fb43fb90570efe09cc0f28ef484e7017406480d71e1e2acc12d40cf806e04e4788856704e63c3c1e08281055a08ac76d8ceb0fda1fdc3f7876720ae1dfc3b58be71e124bcc766894907aa2f1443380b9220a06e48c480ce855b09cc4678f0e84e704e4788814104e63b6c115930e84e7191c1df80c902723c4412d8261048a0ddc1408e5904e609fc91b42738716005c989845f0ae61aec8ad85950f4a28f212ac5750b2e0f1c2e440c9888a095478380e11bda09cc15680df1cb204e4788856701920ae43bd84af14763b3402e92628573032409c8f110016498a156c3af07820ed47878aa51e1109ce0708ded04aa3c1c1df81391e22037c72c8ec104aa0a04783425584aa037c72c80e11bda00c406481391e220fc42018f0b1e1a062c0478c2d14321e043fc84f51f5d095606f8e5902723c4411b89331d8104e622f82551e1e04e46f68cd31d82158c2068e5900760ab41d782b91e0e0304320838d250648dc77a87ed04520a5414190571db615e44f78eeb08a2196c38288ad001209ca15cc139071e37b2156c2ad081a396409c8ded19a63b0412a8f0f019200ac9428eda855b04e40448dec84e71614766859b03063c241778886827304e42068e58827304e476080750432009209cc40504aa3c3c78383c103c201d43209283027208a449c8edb1d9a00ac83042558fbe101412a802482733b0413981391d9909ce76080c9081a39641148edb0c82418209ccded19d61fdc3d78d9f0fca1fbc3b5877f0fda1fe482b83c10bd604845e288991272219c3a3823b04e604e41568e590802481c7858cbb1db50ab611487c084e712243f6425588be18ec36089192625093e22c815f04b502be0578fbb045a3ae210cc00522ed082e00281ec8413117c1258a7e83e3071c18341d7933204344d740218ade00f482287ad0f5621243c287a720ea45e40108254830715848ee4021836642cc10a8b4504aa106c27f87410042277486d416782ce08d41138ee482cf3b1c1178eba82c3093c7d84147800a07ca0a2ce49078640da098c00520d607bc78f847f1679035e002811e815f08bc11c8e86801f15dc51f400d888e1bb2002c00508fe003c0068005055a0aec15c8e450262035c7fd8ead02c602bc27588c68263102c15d8e450572239a090c3c1130d02be01f8ffb204a40ac71e81d701ce102c1f980331d5a406411c87bf06fe023c7d980af14761e046b28f9081af11f40024093838e060a045c443058102066718a1e80af012403490b0801f003c06c804903e214fc29e88a522a60ae42058089217e1be43a789df087a10ec1e681c7155a0fac182825b029a088c419873913e9003e007804f887a187a007d15f01c201240f8853d001a0aec72282ad05721be412d83050e9e003c111842925fa27c460e8d5911be105a007c0e10092020403289df114a454c41987390e761282006c00d000a) (ReplayFast.packedGroup 6 0x2c543fe880725ba353c092806107ea359a030cd610aba1594643803b046e01846778cb4824b000c6b08b150ffa201c96e8d4f10021ebc0078bd107ea359c29f80cfa1e2321a001c101001e10144ed83f107a20f4c06788010ffa1ebc40392dd1b322f746ce855d006214fc10b8c9100063462067cb150a6a2fa202fc00f00be2fcc0928c0f080a276c61783f1075e0f141e88c1b182a30ac06792de88ab425446b412580be2fcc007847508c6309460f923d024a142c08c412588ea30942318c1f024a305402f8bf3001e115440687af04fe0afc5fc8d85185615cc1e58597095e1722092c05f17e6003c2bb87fd100e11d42318c25024a307a2bbc05f17e60ff42b18bff19de2ed22b2d0f1001d115602f8bf3001e049632c8bb318364b7c2048c2e81db194c076845480bf017c23c8c2480bf11f42018c0e801f1594092805f001e100c23b8c248acb101c09245358a3e147487e41fda5be353a092c535024a07f46ad44a780ca018c253412580be102c29a8c0e819f41ec402405f824a017c007851f03fa033c23d8d5b01d20fc464c85651b25033e092800f08f6100c06783f31a9d033e28f85d307c21fe442380cf1a4d15961f0880d0f5e159411b92e48aeb08e4693455f8a36147428c8ba50a122e7a1fec51f0a3a46120fec477001d057611b8be0824b07f429a8d6703fa003c23b84031b79017e29a83af03fa003c02f8d67078a0f446c18dc7162a157c3548767107a057202fc535075e003c28f851d024a04f41fe83d107a635fc5f4805f072e1ff440383e107e236621fec13d075e147c28e8d491ac20f5c5e8805f072e20043d780250062035c64390c71a4d04f61e283cb1ac1049629a83af001e147c28e85190d5215d41e283cd17a211fc23b8c4d1ab60fcc6a783e11012201440b876b098e0ff409e8cb51a2600c4979906b024a321a2bac00f0a6a15d46a4800f08ee100c6bc45758d5215941d78b150b161d9c41e85b486970d2c898453f846e367a29ac47b001d0ed63fe880707ea4b746a741fd880a003c204847b08ee356a0ecc1691a4d049666b8d4f1a4e049441640678eba1bea020c3b31629003e0ec8bef0082003c6e6840d080a0fd46188d6b1b464b7440287f90ff61fb42b18ceb1b1237242cb863900ce4abc6514067801e37340ec8bef080a35ac1fa8da3081a30c41df806683b301048af4125a13a4bb2020c04119460ebc0078dcd081a10141fa8c311ad6368c033c56f10050106214800f1b9a44dc61883f50c8210ec28f85191646146c5cc857d03b2102421f85bb132e05340548a74801f003c6d183f11ad60fcc23a8dc0801f003c0928ca3008235ac2b3880325be30c440387f1256e037c395807a808301040928ca3078a03a2007c041024a328c1d7800f1b920ebc0928ca303fa2fbc1e0806683fb0ebc0208125152a328a020c1251946362402083af03fa37241d9806683fb362402083af024a328c3ef8bef076a019e0748d6a80830494651853517de14fc3b387ed00ce49040204087807a0e72033c125194614d45f7853f0ece20f40338ccf0b2237242ae857510021ddc0fe85b3047618841274067824a328c29a8bef0a7e1d9c3f68067010e01066b58041181a30c22bac125194614d45f7853f0ece1fb40008059010e0e746b5453f8092147c28e8397162a01646e4808587ae428a020c53517de0494651851f0a3a036c395807b00821fb43b38397162a01640428dc8808301041ce45358a3e147402f83970ffa201c29a853f186114d628f851d00be0e5c3b387ed0ffa201c01883e11b460e741f88d6a873b159c1c641258a6a30c41ce8d6b050204941ce83bf1ad514d629a87a70ff214fe96f853e8ac7147c28e805f076a0e5a29ac125006a15a429a9044873b0e742038c308a73147c3d483e0824b2fbc09287df1b910e7620183f11b8205cc6d141258a7230c401d82370a3e0e746e083f3024a368a1cec5391862350c28d85190de605a428092f7104101862c5851f0a3a01848228c5b073914e629c84071ad514e629c853f87ee368a29cc04501b6147c28d851d0ba60f7440287f90ff61fb461983af258e426c6c4805900ce0e742c88cce8a6b08d46a141ff859a0a0c0ff452d8316412c89a849c8a4f402c6e58fb8895712ac1de8978895712ac1dc83b71c7112ae25590148a4b1a4c9484521880e0f62224c4491cc5143632386bb0b9913de18b868489eb46c42d280e4803f007c796807a836b28640da81b31325117e48b8443122903460688aa2833f117c0cf40e588be03920dfc45f037d121622f8484822f117c08b441588be1052277c45f0a19134622f8a8280f3117c03c44c188be1b02259c45f0a4112be22f85ae8653117c194434988be0d22129c45f04a509ee22f827a8943117c312448f88be28da245c45f0c2d122622f8956822b117c08a448188be224a234c45f10ed113622f891882ef117c0bb43ef88be0fba21bc45f12a1108e22f878e835b117c0d6441b88be223220cc45f13dd100622f8a0c869b117c1a640f988be03e21fdc45f12f50fae22f892287b7117c47f43d588be23121e3c45f11e10e6e22f88c280df117c037438988be1db206ec45f01b90dfe22f86548013117c004437d88be18aa003c45f000d0dce22f872c86e3117c2cd436588be18c21b1c45f0e050d7e22f85dc86af)) (q (ReplayFast.packedGroup 6 0x105c1f38ade819f0064001847d18d100e628d85190a3e2e6419880198032000c1c580cf082e003c0b281bb00721964892812d002e065428c815d25fa064451240cf801e000c1c5801902ca06ec01c8659224a04b400b8195027e4bfc28c857908124c7c4ac84cd0e3609fc34a81c909ba1d7c06741c9801e00e409f931f057a09fc0dd801908121c6c09680170cb215e4266800307160594892819525fe14642ef84e707461c9c213819d0391065632c850b029a105c2bc904b07d904b60b2812c827f003c01c8659224a06ec00c800307161b6409f85090346105c2bc87050bf6005c39e82d1090247c201cc101003205940dd8039032a1384271873125dd072687080cf96ba033a0cac1bb00321b840b2805f000600f439187210a3e146427585090a16064453a8a8514ae10b45408195076a0cfc0e54195800600642318d8c832306ec28484eb02ca040400786670e4206540c8871d0a3207240b6879b10e61bdc57441c982ca146455f816503761464284834115d100e6370800f0cce1c840ca81910e3a147428c8b690392157c285803883931b8428c851d16d2003c3338721032a064438e8c7511a22e9401cc03914f106ee0b2851b0a3206ec5c484bb141d06ee28d851902ca147c2148b98830b205407641658a3e146c21d842b02ca140c0c24165885610ec28f851b02ca061650184bb16f9059600c842b001e147c38d8d91023209fc15e82bf22120ccc067c00300be34b464092dd0e1a203200cc0cf0856033c1fa80190202003c0b282bd057e06ec21c8d9125fa07240c283c90c661cfc49e843b075106161fa80cf001e059415f81bb1b220f240c241c9801e199c390851f032a064438e851d14e62e5c01c8b628377147c28d83ab12822c820c2c019001e059497e83f5019e10e415e91090202199c390851f032a064438e81bb030a297c5b98b6d0f3906ee00786670e42147c0ca81910e3a268c503852b0f39061600c800f02ca0af4067910907ea10e40c290a525fa000c1c5851f037629dc5aa843b08860a8c17881c9170106ee00c800f02ca0af4067910907ea10e40c290a525fa000c1c586670e42147c0ca81bb04ca2954527843b08860cd417881c990f222d20c2c00f0cce1c8428f81950a3a29cc5b78a0103762e5a0b2c119001e0fcc0678a4b243d033e067812d8a3e146456940cf801e033c1f3923c819f10841f980cf0a36146424a930b092e1cc40d184e5175212f450740cf8a36147428c895307ce2e7a01cc3410f3900661f9800f209a2f6c067851b0a3a189c0088019025a489c0b28039170504b6007904d056e196c28f8519224a48f426d83e716fe292c1ea8d72803310ec007904d17b6189c15b81850cb6449491e8429025a004431981332276098c0ef81010cce147c38e8519169610fc1f4899703922ff400c8b71173a0d1c94a87e30f9a281417b82a88393146428f8b9b097a28120c2c51b0a3a14649138165084210c40c240cf801e0fcc5ed904d0a36147428c80cf244e05942158421030b300c5cf41658a3e146c28e90951725033e00783f3247a0f9c0679047001e057615b8118819f003c15b8119001e0adc332904d0cb6449409981af0a3e14640e484bb140900e62108c028007017c001803907e2101400783af13b6033c62c8c690a7203a461a40cf88060ebc07484791b26326429c8dbc80c3191c0078573126100e601c8d5b00be003c0678d671a4e05a411c806110421ebc1ac8c8721e21cd2067c0391ab6017c0078579019e2f4401883f51a9e4b7440688090c821e1c40f815d08a2335c1fc8d2682bb146c28c86e903b21402067c843000500e6067800f00be0fcc6a78539190e00e48788c4c8073147c1f0880d0f0e023c2ba80391a4d000e0b284290936017c001815d02ca061428f851b0a320cc45cc449b887605920c2cc4d0876147c28c8429093629d20b2c51f0a3a14640b28b8508562dea0b2c00302ba313402f8185095e356c0b28264895f147c28d84af0856140c5be44af830a14640ae8003189a017c536849b82c6349a0c2d2e902ba003c28f851b0a32126c0c28b8916fe253c6a0814d08420e8c2ef8416830b000c28f851b0309126e001851f0a36126c0c2c1c9030a05342158b7c893705746a480031a42017c007851f0a3614645c48b7f129e35040a683ed0af215cc2c08d671ac2321c971835887db126c1f6415d8006100c0c5815c876b4b74849925082bb017c201815d04ca05940b18d3684cb147c28c8265087610a453a415d876a100c1f884050a3e31846348c5925ba20143fd853518a60f1413280e909fe30d42b4815c876b003c1da924d17710ed6201800f249a11e45f142658a3e1464533842b14d9033e2048d668007017c067800f0006049428f851921e2321c1da8b1b08562c62067c00f00be000c0928265019e43c464383b58466349a067c00f024a0f345e8813d1b3e033a132c00f024a1e9c3fc92dd1a9e108428f851908762b4a092c3c513b5000e007851f0a3614640018d49080a276c6c183f1080610ec21483d107a635c45cc89531afe2f5c96e871b1ae620345ed8b6516a61ebc67d853f04ca323415f8b4a80c3146c28c81690de61402001c00300c2021440087af024a0ed46b340858a3e147429a839717a201640238084824b000c00790f106b2321a030c0031ac2) (ReplayFast.packedGroup 6 0x1b6c8d980ed0cfa14f4007865b01e222cc18691070cae0b648ac841a81e3155c2898ba308b2090401289c913be09e2076c0ed0eaa14544be91af01e2492406182b113be0092078c51501da1d548d78bdb1efe196c0ef91b101ca03c40078685056209cc17240f1801e071c3ac8d6f21c103b6007865b0d0a0ac406dc55704c1033e38587050dfe15e406781b706ca10340c580db0cb62f6c03e91a7222e097206dc0cf0e1610340c5904b01e203b406d40f1802e15e437f87050e161964892848123e20392076c00f0dfe1c1406781b70e1610340c58579038a1b7c076831108660092076c13521c1036e37f80cf06ca096c37f8705019e06dc2bc8365042a1c2c20690472096003c03e82490cea466c06d81c7061a438206dc30b05f210142f940cf801e005c2bc85fb0e7a235a063c685001f19dc00786ff002e031c2fc854b06c9031e00780170dfe1d4c0638751036d031e00786ff0e1619cc33b86790ea601f412d8739002e120425f85db0a2607140598ce3245203c40a6843f00aa011c29684ab0cd9025600b841c810b001c96d408383521f7417b849f0d6d01f611d81cf0919018612291fc801f1d4c0078515235d003e0308ce300c2003c2ab87530cf21f6428a871300fa276c21f86f080fb1a4417a4061801e01840bd8175004a0364171406180c2342c007802480c3003c0128061001e03642ab851510720a1a030c0170cee332c2a2851509dd016e18382030275003e28981a10d661d4c86e80170ce619dc33c805b060e003c3998fa8801f19cc3a990dd0d6646d433c8677002e016c18386bb0a2606dc16383a10746057c03086770cf207bc483892704b6003c4a0406184a2112a02dd1b5026626ec84a848d161606dc44f82e68003000402d405f8002173a020c0010f4100ce000879e8033019443c400f8c821d6c22280170ce619e433b841d00321acc1cd8a290db2003c02680d50fb248f469a817b063210f421680c7090a0e9c12384f4801f111433b80170ce6107400c86b3058e00cc33c839b145201040d58839080e351c3d1843d085a22c40078179074d010633b80170ce6107400c86b30cf20e6c21e8445002e10743ad82c70066132c17986d914522ccc00785a3050e0dd407c8026801f1b641638a29001e12ac8da8cd10cd9006688780188067342c3b0885c803319dc339875b002e10740db8641081646c2007c459129a0c1a005c25304e1000e2b9831705a1000600c847d0002000c02f80830006002c5e880db0ec1002e04180190006003c019807d1ac2165c0428c8700821aec689829b081a359c580806100150106007864700810216041807d025a358203ec083001e0f0c03e8c870b02021203ec08300320f0c076800b801e020c00c84671aaa196409b8033012a147c28d851d0a321e9c3d687f90efa2064433807d098e32d400584790d46478c6ad8d4f18f60f942e98d66812b020c00c800f079a04f45e880950b02321c07687a70ff2033a076c8230542349a04ac083075e0f345e8813d010b033c007801908ce355432c81370a3a146440688090f5e205c26386a30d5e1a14689827f000a208c64340838006021400740198002000c00780190106313462980858afe0f1459940838032000c04180b10f95020e041800f010a04940078003009a41bc0768d55056e0252076c003009a46b482c8d55012b33d40c280ce810b020c001804d0302005c15c91ad010a35542308d5a810b049400740838002000c02fc4071a91006600c805f00060134041808502f641ba041c003002e03d40268001012a00b40368082810b000c026808502ea41ba042c003001e19648928001035e124c041ccff08ea35e202fc0030816017a020c5730b2e049a00cc00308c611d42058da680030004001801901da31940418dab010a33fc23a8db6803302141d88041010a000c20583f7003103b623e80858002043c6b083b701da2c52000c10f0006102c0008d5b019e20143fd808508f23132000c00307ee102c00083b1003300643fe88070a3e146c970853107b9006623a8d928003000c1fb851f0a3614742b183fd07620e5c1ca800b000214bc1c687ed0ff20f7c5ee8019197904b686b800281db1ff440380cf800610341fb81fd1acd020e2318003001e11842338083019e03b42038d5b007233d2087c4070005033e40987fb08c6000c203808587fa32d40678b15010a3582067c003075e0ee444b8bd08107000c2038c4c80730adc597401987ae225a001c03907e6006402f800280730064001803900bf11f423a8c60807300e428180390032000c02f800f02ca316496e84630ff2317421584090fda196422e8c69021e303400e8c6513ae314a01cc0390a36146456f403981060064001803908c6317201cc0390106000c02f816308e234c201cc083025a142420483f30072017c001803d0a3e146453a8a85019e10b454085f1027e0ed42388d8c810704b426a84d7001e1964284840907e600e400c800300be14640b28c5918d214e461a92d12602020c11c86b882cb11f4001415d8af21c142fd837105a104b601c851902ba04b4512415d8032000c1c59302825b006402f816302d2318201cc019130200e4216815b0006146c28c812d07e6142c28a8ba7175611f409fc01900be000c01e8c5918d217c41da412d8072000c1c5851b0a32)))) (q (q (q (ReplayFast.packedGroup 6 0xd2c81d41818d8a0702095cde5090e3822090c0170e2103363628aaa80230014066801112a904461a9812080bf09f41424009888a1fa409d80091fd2017c23640cb8d4a08fa058c00f0ea6145435f875114c502163d284f28053037c014843d010a04f2014c18102f605d40658029010a101c93b80b1002e01345ea925708520f6415c8007061a46b40958769144502160bd8175019600a40c0922302ca021408880ef8a42112a042c0b1002e05d40bd804d0572001c5ea8bb1090a46b4077842526320eb43b4808524420c1c3af86bf001e3572088c3f72106093a014c0290d6a060491181f50162005c02689070796484c829402983ea06040148cd1139d00a6058817b02ea005c0268311128604440d78029247d07d632380b1009a1034203872b02f605d400b8181053607d42e585cd0876456446981ae83eb08f466586bd009a0fdc058817502f6098401681f500e2456488f80070442109c104429b8e2e11d40b0429983ea198a149c267052602ea0a0c44502810a5e36d840b12f907e61a283431431007e0fc891f003d08ae3a9822a83b3076474f40098e0a00220b5c5e102d509de393827684fb01ec36940f181b242fa04ec09d01e103b606780ec8353035c0d44273834a09ca0fec44503f909ee52183ee833f17ec0cf422f845e210213cc909086d09de39984d084e7066413d40f581ea26520dfc1bf0191070625a8ae70876188c5674193838247ec0c986dd104d09a68b091c284cb26fc4e085ad136d098e7218aa0827f0f5c012412d8eb230748e5870e823704fc08d8237046638ba022c045025a129c016425d881a102c389423d8bc6179c165422b8cee192a114d3091e3e11fc81540038c6a000a01bc0371796380c0188e6a842b03844ef404380863a9c01d8f708087010c134401b8026006c3ec858284071a5c2a141fd8c2618448ed41f38c9209820edd29f04fa089c1198e82805b005c89c809902ea05ec437802d1142090c0ed41df87a6457a0eec9e103b229747c141d9846a278a0ebcf1f046a3b0a07acb91171629bc6d08b8e80a703d432c8052806700cc3e1823c833b1d6400b8571033a096c2fd840909e216f42aa864b11b906761bc819d221218b44948540839f057c0918643039e15e44b341cf802e17ec20a84f080130c5c00441cb861a0c3c0af896883931bfc0eb415d8232275402b407b85320a5c03d4141887a190a091c7df0049048652481190175032e06c8372801709fc005829481571064382831702b9017e34780c880af017c02b84031ded015e02f805708123c0a02bc05f00ae102c72b4057815637ac3ef8f01077a015c75f8ef504724a0a055c05f01560fcc77d40ab80ae3afc77a82390ace023c2e983bf17d61f241a9877880af3bd411c803d0716017c0a08deb0fbe3c0402b839d0fe22094855884900f60b143778da503922fd202fc1dd1cae017c7818ef50472076202fc1cf00be06a4780405f839e0fd477d81cb1bd617ac0ee8e5703be3bdc01e8eff1886015c67587f70f0e017c0f98eca80bf023c67587f70f0e02ac3f687f920ae158401e858d00ba048487c8c1919e628441c287470196048c346860900be133c2eb83e283e728ec76c83f91de9077e72281ce83b307742298734839f07640ef81dd1cae07cc77b81cf261e3afa0f9c1dd1cae3afc77f84051e0605cc1f88efa839f3afc11b81cf1e0507660128eff07a6076202bc3c1076637ac02b8ef883bf457c6f541dd9dfe101c0ecc4751ded075e38281b683970e3c204840d07ea395c77d8cd31d7e072c0e7c229023a3b620e5ce571dee15bc22983688393134c77d4037807a00dc0218dd2837714540078714835b1c0438381b68353363c012411d805623b432085e1029e180c3ac802506f206643a782232246190401582610db60e0c870819b22120c7436d8641005617840ee870b0af2196c1fa85bb02ba2c2c24e825b0c962e8a063c0c708ce11f471a40c79bde118c6f9405380a6160415f92ff018e04720cad30b0cb246d20c8c3bb03ad05960b28407088210f4323804f0956243a0c2c2ff137505a600e832c82cb059421e8441121d059621e842d02ca191c497416582d219ec0b24169880e10f42228761004a1aec320844103da018c0b189ff046a241a0b2c407088a1d8401286bb0c82110486a806302c627fc11a8fd282c7058c1df83bd1c99058e81383c31c75018e51689f880974a341d7844502c605a40b2804b03220ebc33c81850afe419c201806325821c920c2c57f030906463238178830b419c008842d18fd05961d784450112191c0b24169875e11143238169011205920b4c647251a0ebc0b48179a5d60b020b4c16303e615fc2228017075e4a343ad8169083a012c01286b3073605e40c286db05aa241c8338daf1281061694681630afe0ebc3ad81690d0d05e62bf8017075e1d6c0b4841d004a1acc0d6835f0d9505a618b86590c224a2a0b2c8c11d5e0ee46ef41638c8e0ebc22280890ee504fe6f08dd3046a375a031cddd07863ad200cd09f003221e403180b6827b110492b41359f663eb42398edc825b02649004127873e096a092c2b1069228c2087c6bb062103c6121821c81db003c32d80ed0cfa03c4843845504ed03c68d980ed0cfa003c32d80f1021e41348d980ed0cfa14f4007822b05b24564227410f8296) (ReplayFast.packedGroup 6 0x44e09c8e3d08fe37ba042d1650175015e08c808500ad044611c811080b71c4c02d80ba821f1aac0e04109952217c457440fd887e110c55c40df8942032206bcabd1369035622d81a0819f1a540ca405580aa189a022c0d90089030604c80c081970ddc1ba846904860bfc1a440c181fe11643e98377036d02b60568122807f242c133803e815b030400180ad06060c1406a80d7019610ec2e180d70012217c06f87df019d037e98980090452035c544863d027204dc0eb40cfa62608a406789c5096e2bda06ac305060602b400180c101ae0354065c0cb04e1035600480c10006035c0af915f060a02b413182292626033c57a84bb1389033e11a812b019d032e0c6887a807f00fc1528eec815b000c060875f015a03541818305023234d401481f105324b5c323815f019608244f986470012093c062861d05a60b2c908827708ca407c417823501f9032e06a8305023202b4014830305321f643ef80090196037c4a0843b079d03f64178a890512118c2f240df847a088a06acd1d1b0207d2065c017019601c40aa40c1880633441e8815f07e2191c225824f04aa420a05fc0bf148a266c1788a40817f02fc4d082eb133902fe17b82ed1499021692d81090216291a001c7df00060092006d15f0049000e042850d0d7615cc00682fb127a08942e3844700050036042850d0d7615cc0068685017e334422384b2817f021435d8573001a1a142e58002801b143435d86590cea02fc35d800c810b1aec28685730182111c3d9850d0182111c35d85731ade005c3ab810f061e12cc9388084818314341e586bb0181033e70182351c75000e00b857317461cf400181d50cea033a001c0170005033e2cb859309be27d2060d1c1174502fe475830c800715cc49e82250006171a059c167017502ae8d882d4814b0bfc0df408b802e154415d403791be3342015c02901a9007e2c6818280131904004826111e600ac04586410432007c004801704c2096c0b5837706ea08ec123824912d210342258253080a0fd42a0859f040e168c35082dd0606067c01b81af011226a448280a511b2076c131855305220d3c1e0829f20910296044807713a627940f5408b80121904130840904b61014060844b05a6178430e83f521060ddc00f8017029e114405583fb0242186407e407983161c9201bc1c907b5006e182801a803f18ec1848009002e007c01b834d1252130416586db0726049c22540378b9a00ae20280c0803f130422685710c5a030420789aa80131024222802b087e057c06f813b03c610fc0af8009061e110c934400980f21114015843f02be037c09d8301014a00244fb91df15e6022a004c44501be0294015815f027601e418089e7003e086437c844507261a8c00b843f0166151c2c291df06fa1b6c00481492571002613f802b0012070c89a8037095a11ac65988b681671c9c3988017041a0e241e4857b01921b9423640a588320e6a03cc4450056057c06f813b060e0b7c03c81c906cd01e603c840511cd01e600f811880b70cbc36d85d8803f1114015843f02be037c09d82190df20714059842f081248a420280732226062c0a6805b1352130400f807905fa152409a91350e91007e222805b135210fc2049229029a02cc0c582bd226a007a02dc0b302be116405f8409031600ac1fa80a5088a037c09d8017019e180402d8113040a080446e81ca80b71164188805b11b9037e06f8445081205c40a7925282e3033c27440df887e057c316860504321be4015844505d217ac0b88443037a05f406f81db078623620bec06725022a2a0b8c44500ce10fc2f5817d158104d61538a8c80071914001410786a6041a07cc0f9033a25c207cc5fb002e096c36286ff0455036e0dc80db037606e413083750606096c2898515089610341fa85fb2422226a057c0f9015e3a82088cf97045a3a2a04dc75f013503e60578d06817b0fdc21340938126006c0c84093803602ec017c6c3136225ca00dc06702ca019c31b806702e234140d881c70eb6094400d80bd1f260f3c049814d02220ca42ce86a301f207f482d81ef215645dc0a380d71156473c017855b0426220c3f592971da2163415685b1121604c4117813484272a7454c821311064a5c76882ad026907f61e7832903f902f605e92cb043a0f3c0fec641128106e62ff81ba82e31104033411183fa0d8a05ec5c524be02f44144067853606e45548221137e12dc572806715920444513851100ce2b244df84b719a22b92033c29b137e08fc55b81b915520bb425b8ae5097a07041b58171060e289c91184eb00cd08fe4df827d137e0a6c0dc8aa9047e09d456481710542289a0b8c2f70cde042c1b787e30f9a0aac3f088510fce1e6c3a284ff059e05c4142863e854344b43ae89bf053606e4554827515920dbc3f08851047e19bc9118a610e5109d689682750606442211fc29b03722aa4110c351152506e611f81c1044209844df93332251019e14d89bf0442263c0dc8865096e2b943f088511fba141c57088fd0cce019c2528ada85370a6c110826085372bac14d8a27022244b214dc51322590a163668380832713f40c9427d897a0702088c15b04ea4ccc55489bf122e04445754275838208fe25e89be8443088425b831a8443110c57241fd84ea07f424441f5a2620092070d15f07a608a481580e108ea)) (q (ReplayFast.packedGroup 6 0x29e00b84ee8147005c1aa409981fa23b2049c0fd0f45023e07e81f6811b03f46a3408981fa4bc2043c0170ab1021600b83a080ff005c2a5407781fa112a037c0fd131101ae07e898480d303f44c9406181fa263202cc0fd1305014e086828a804300847118053080a38ba029c0211c4639140108e2307e2389c0308dd700a638ac0b98e0080a70164010c0211c02118c23e847b1c5202ec0298e30804301840f080210236049c46c4021871600844ff928280c3102c715840708ea388a010c1a91c0201840108e2280c3000c23d8e3080b3100c711404d81fa0982010c407080a100c1f88dd71c5e0084715401b8c42013400d81190125013e0a0804d8c8201341288045009e33144a080591b2a02ac10f4059809a0944027837500b235ec287836c80b319040228cc5128201643aa80c122b2087c129815280b31834030824b024a054a027c43d246a10f4027804d008a111400786b30ce619dc07b8a190232025403b81ad1be9013e21e804d0cf248d2026c6470c8230743aa8445009a013c28280c902de016416480250092277c3a7826d0a860cea02cc04f0c8230741288925126a1d54282804d01920bbc022844506ea001417f80a51282030c8ed8435079d013e1288641183a005c49286d50dae0d540a0830d030a2e8c22384a2809b09443208c1d008a1d542228637009e046496584231a9a1f64289816f10521afc026404f84a2190460e8045184e249409a893520d6250422089ce809b09443208025061a25040c288a8808b102c022404781e20092022c6410e2a111421e8089004a013c20380470c8e05941868755085a011421e8641009a14ec529897d0db600ec25583a902d22212026c04702ca1d543208a5309ed011e21e86790279011632087550282184c203825102ca0c5c00b8311052e0ac433e897d015646c407282af0e6e0c3a01dc441007500f607e898b143a2b340c98a8c807700ec92b8303001900ee560803b08822b3201dc03d0a5243b401d866c807b14a492b8697007a0ba43238c9e807b2b4427c8870807706e43238695191e327c31b82e9073621c436c84fb09da29aa01cc119010900d6320842b0a8100c611a82331d5500b601684051ed500b6018802d0176276c2018f6d08ee3d9a016c02d08063d9a016c10109d600b2018c40303be38042038e6900620f44003855d078a3d8c10b8f5d1ece00b401a84771ed900d615e85b908c23d92016cf6708f202ea010c1731c4d001e01080071fbe00248058001007600b47fb402180763fdc02680388003008480280071fbe03f400280010a6e403408a8046800300ec4ff80011f1638b402e81d3000e3f7c0028009201600d401d8ff7007a0dec07e80870fda01643b280e3008a251c965905b239a07bc05d8013048a14f407382231f8a0c7c16d80cb03e606da022c0351c5a00ec7fb80071fbe0024805808700023e2c02c837b03a61fb401e805d0eca00142b380450f92041408189c480b300d40109005011e0162022c0071fbe41ac05d4001800e3f7c0028021200a0004879853b096242bc0bb811880030114716803514763e940038fdf0012251c01d8ff7201634ec05d89ff011a159c00087c8808b001c7ef8005246233bc023900c804300ec7fb88a3008a02ec010800719c23f7a010c0071fbe011405d8035014e002401040458076120c7fb403b806a0fc420180a7000e3f7c0048147024500d674e8035080e3fda01ac40b0089001e01a8ff7000e00e623e80ba806b001c05d840308f24012016c9ff0071001e02682e9006a402c01680211ed2001c49d84071fee4c3c716402da1e20ba40164035a0c63da401a83af080a3fdc206803b250500d6206891f006a3fda026c1df1fee01a403590f1201a0134022406b80320082034c1df1fee1024022405987e63ffa026c04d008f011c05d404d81fa0d2a023c1df090e3fda01ccf69250600e491b4035806a011623a9004806b00ec7b4856f1d3a29443d387f900123f7c32080351f8a0a0c023870b0af201142288fa4808f0b0c35680cc808b0ffc7ff8cb108c6132491e90008077002401d4019808e036400c807f216100ee08e81da807301ac49d4035856603cc3c98e9d00423da401d8035201a15b40048fdf053a07a43d387f9081e3fdc237900109a62c2c7ff84c9196204747d240359b7600e4010402d8d5a0602010ce9d02023da480581dd005a00847d280a307e23fdc14089ff1112005c1f980690bde4caa010c10100420fc47fb402d86b21eac42487ad0f0a1e9c3fc856900763ffc0b9808f0ba630b492883e1216e17dc7d781b30286181c0b689dd20bd001e7b480451c5a00d407e8407023a44e40168ff7201605ec0ba805900de001c7c5854925063da42b48fdf00d607a402687a71f8a415c3e382cd03f607fc11d831323ed01367b4856903b20114716803503d21e9c82b80fd01320134437913902f605d4003806f1ffa3e2c642823b0a9a1162035c1d901323da413f8149009a00ac7ef8283053a3f14806886f04e6413409780dd227202dc076915900d6080c340414983b2052405d40c188024742016c04d005902461208091018105262038ff70816120c802413b84460a1a09cc2bd005500ce1b08032826b009422281b1226104ae0048024824f002408e4123a00a3da48058fff02e63a72090c0fd04bd) (ReplayFast.packedGroup 6 0xae0158063a4de1d0a023c243009100ae02383050056018c0e3872e80c7011c182802b03da005c181875f006e024c037804906ea03fc0568243004e09e413d92fd0cce01cc03181e5005e1c245158a2500d645b402b406380ae018c4cc4073943201cc4e689cb23322742039c107152d01be182801706061d7c05683250bfa09ea023c75f1802011a031c9a700c501b614a82c9002d018e02c834f21ce28540c78a0e807f1b6c3ac825c8073285c22f8a12802f153c21d80390a9e018c54f803708be0bec00b806d0cd2019404d803e80db153c0318a9f006e12e455540398a9e018c54f80371556271401c84c515e9018e01c854f00da2aac3b88aa100ae01bc03180d10a9e0dac22f85d880db12e455040638856153a01cc43b0a9d00de884801d99a2117c2818511006e0c143b1801d0856018c34a8039015a27ea01cc695257e117c77e86870cb2027a00ec45f0a06144401b915f060a04642018073003a00e403484aa803b457c18280ad003a01b2039c0c70226033c949406d813628741a98ad080d302b48d54067800a22aa032cad10be2015a031c3a5062a4c146ae89e880b710a4569401b8036036202bc01b00cd015600d80ca809b006c132404b803601da024c01b049d00ee00d804c804715fc02a89c6803710f400d401d880612aa00dc13d003a01e4182801a803b191c220801d07e2100c011802700761b1488789db10da1384032890f0bb21c240ef8a388077008c013801d0c8e18dc216875b0882015c18389e905820c5c43685f51255008e0138647003a100c220804900b60ba416092eb057a243c0c580d70e4a21c4170401d8c3e11044878079003a0014034864708820124031804b046e241a00ed15f004a007432384ab0075007631b875b085a01cc8af8025060e015c0138697003a471c46484a1063e179c34490970046037200ec073074e24b400e806d065a0c7c0554069a2be191c02d80690076009c0348647088219040b1807d10da0c1c84a82c080fb191c220817880f3191c02d4069a2be009c32384410092190402d82c125d60af44878163080601e40a2405b8882016a032c0490315016e12b82c080af27f4188403b80760c1a029c3eb0149013e071824c809310f4220816524ad01161e1811a808700c473540418026045a01ac01f013100ce8af843b079a0124858806501a900b6134841e804f003c01a888f0daa1b5c4f480a3015a0132007c003004e00b4019867901de36546688041001e1d4c38980851372015c0298068804f00b4019867901de0d7401680330cf203bc66880270ce619dc02286b3014e0b0402191b4808b00b40198cd112fe0b02016c45f001a01040198679001e1d4c38986db01cd009e01986730cee1d4c3208045012a022c2168713221e009c0a3828d1781009e01986410ea61c4c2168045005a0bd40098023114e22c4013402d806619048d887530cee19cc05b85850e261b6c04a843d0116013c03e8679001e1a8c8c892f9002a0cb4197805b000e00840168479034e0f0c3dd407d8cf2005c0198a53249a003c33c800300fa04641cd915f0066021449f802680fb19e400b80330ce619dc8d88a32806700cc33c800f02320392019c6790066143c03e84b7154d01f60198679135d00ce03f86730cee00cc04a807c80ff003c03f850f12d901fe2878339006602b45fe86730cf21ce40d08a7100fe1944977912280ff26cc25b8abe80d31a6c24f84b713d9015e4b5849f096e2692019c0330ea61c041cd910914f606da019c0330a1e003c33c87010ea606dc34a839b0a4601a4375805680d319e404140418cf2003c08c4033801e07e433b87010ea606dc03f86950736148c3398679001e0cbc07d82110bd2086c97d8033069e02fc0ae403394322bb41ad806901822bec5878b11017204a40a18041006620747f240c58cce0a4a061c009026100fe0708e50803f23cc006400184e209bc01f800107820082006c00d01da190400f80c3026606ac00480db08a2180c0628024818703cc00480c3003e03b43208017001203d47f7820f0256334c16440f58012009400f80f509221cec00640f581da190400f80f3002e00249618497041e04ac6699183059103ce00b8099223e04ac278915e81b715e4004858e80870e8c03b401f802e007c669812a803f03b432089a9008603b4320809901b6115c8ef801f025649043e2887b042a447c9074043803e03cc006401f81da003406d84570132000c2bc867f223e145c384812b079a19048ef8bfd025644ac35183af04fe1014206804301ea48dc445801f1ef903d67b890232346404a06dc641001201340e784090c820fd44d4814f22fa054206ccb1d0cd6036a01ac6410012036200bc01701ea002409f401781ea19042e680f901ea15c432080ef001224a44f98017024200d403b40f981ea03bc3208009087603e4292922481f303d432085c081eb003407780f38012259a077c37f01db026400481ce801b002400640c58dfa093a01ec03d15a100d630e80c50069020e04186eb0fb901f603e812081cf0cbc072c1910175038e24583c681bb03f409d403581fa00d206dc0fd01e9026e07e8262802f005c04d40d981fa03e2066c0fd01b5032e07e80ee8163005c05840c381fa07d2060c0fd036902de00b80e4813f005c04f40ab81fa0a1a028c0fd00a1))) (q (q (ReplayFast.packedGroup 5 0x61c24788e6808b009c022801700760c14012404592420d4419b834f003e296a01ec407002200d4022801b03b900a600880350052101c022801b000d00a6008801b13fd004e0048012803b007c32b4011802200ec01b81c0803701a401d40118382006c0668ad10076012488f823b002e0d4400e806901ee004200ecad1002e0d44024823b00ca00d400480331c8a047c02980c3000e00840f38f8c80370704013803c80270b4c0254011806a00240138007004201947b58f8d11321ec45e240098022002400e803512810046009803b11e6004c01d81cd0ec60ad451d8009221233140088005015e005c062801b02223f1c1188f948037031474482a51ca9004e00e800d00122504019801320d60092009c00d001200744a0803300260056002802480270074004800d128201241238249007606a400d8e45082e005c8e781ef1156416c3a6853b0402004c00a8029128a0ddc1ba804f215e06bc04084d9221a238c510404380863a5200ec241009100262038051000600ac035800900760ddc1ba8049012204e400f8249048e02cc18b806d1a16182c031801d060a0bfc4f383d9026e01344f5893b0a4d007603580510076342c2038003003601bc4f38207061a00741ec804a80df0144035803b06ea012412382490606080416e82df065606bc03780b5010d01be00f809302b2137c17d406d85620b5a035c03b003e32e401d80190056101c884800d00cf058423e80b280c7182c0b083c11276001c7dc822722d50146015803b0092006400f8249048e00fe036837706ea00fa015c20b00a5006e1fb83f300a200ac1fa8049048e00ec72280330d3206a40318cc506ee0dd4033801120d6001416e848b0e2a02bc181818b002e06bc00080a10852006c56840638056014e0198024805309fc8e781d1015e01ec014405187e6334401d403f8016014c00b402f8192005a015c69907ee0fd44a04029821e001a00cc1c300520064012401f8056052c04b88f5004a02240cc81a3011e055c00f83231f1e018c182801700e20e6c138401f807e00ac0a5809711ea00940cc81a3011e49bc0448051011a055c0d2801f009201ac3998321049a01bc03980bd13ce09ac2058429005e0cf438b4073805606940a581990346023c046809700a223d4044803f00d61ccc1908049049a49bc0ab801f009621fc135840b005e02cc30589370e2d00be00b895b005e0a3a037d26f060621fc4f380bd009501ae015809700de01240d2814b011a23d4012804f0c3a186c39c81a324de0224028804b00e6000c056806a80e72574193849880df00ac0a5809711ea065a035ccc7003e28843848717139d) (ReplayFast.packedGroup 4 0x130c1c24005801e00942998e4520d6001400b834f262500562148000801f01d400083af0152002400681b300ae00541e6800f10ea17c43c680291ced003e007800b15d100560ad80f0802700bc574400f80ea02a4005815b00ae1c94069400b8076003c006815b183a002c0199243002600644a0817f0259004e019803f008e03c44a0400b801e00343ac815b0c2a490c009802500162504049841100320d5c43d400b86ea1d64921816f183a04b404e80410015004e007800d004200540d4871509d6009c60e86e900621ab4009803880630014835820b11f202ec23f80ae80430094002906b004100561a78015002d00860f28016801f003c3a1401b804e1d0a005c03f0016307486780df002d00461e8801a800f001c0088020805f0184054878d00b500a61cc8eb08027015c8738058802300d4004891c8003000435185a6800307040088013006600a400d80051c8a3314835803b002e416c0f7874d08260002014c01301d200240e0803b0ebe43840cd83871a3a02b4009802f0c9a007c04980310c1e0cec0144031802628bc017c011002600cc0e0803b015a00d43b989ff0472058a014c05f005d004e8af8011006a00a401e801302360efc018804304723dd2009c03b038200a401e8045006e1d7c00f8019038e300420580490026)) (q (ReplayFast.packedGroup 3 0x2c00184b700c1000e0058001000612dc548400b887600ec55c80370b4d002625b8000800b117c00d4001800a00ec00089bd00b2015c004911f002e26b405680b113860d448f9400980b200044cc8003135900163a18001935a10ec0004003800600ac001800d0076007c00c8005002202b42e58ccb00cd0016001800f002a01541c880150016000405481b300ae004c016819315a9000e00a800f001600041d780a9001200340d98005009208ec224811b00ba000c43581dd00ae004c2c68cf303261edc82b8ad50ffe20f412c85b50952432a001c009001a00ec224805d002202b4001856b00860ebc02b80130382) (ReplayFast.packedGroup 2 0xb0e86002c0048a9100ae00140848003144a003c3a0800d0076000488f80ad002e2ff41a8866f02162ad43a58007157e1b4467287cf0de9001e024823b038e052c00f801d0312403c0758023000d003e0008005001612dc57440038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26310 : (runProg 6 (evenMask 217) (s26310,get4 s26310 0) p26310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h42 h44 h76 h84 h86 h88 h94 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26310 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R Z7720 u94 94),(R u1 Z3 1)⟩,⟨Z960,(R Z5030 u76 76),Z960,Z960⟩,⟨(R u102 Z1960 102),Z6040,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2796 102),(R Z6753 u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3907 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1289,Z5187,Z1289,Z1289⟩,⟨(R u42 Z2153 42),(R Z6191 u94 94),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3013,Z6942,Z3013,Z3013⟩⟩,⟨⟨Z459,(R Z4266 u86 86),Z459,Z459⟩,⟨Z1424,(R Z5353 u86 86),Z1424,Z1424⟩,⟨(R Z2372 u38 38),Z6426,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3209,Z7115,Z3209,Z3209⟩⟩,⟨⟨Z715,Z4732,Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5767,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2576 113),Z6594,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3372,Z7289,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3749,Z7758,(R u65 Z27 65)⟩,⟨(R Z1072 u86 86),(R (R Z5067 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2004 104),Z6080,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2859,Z6827,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),(R Z4104 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1305,(R (R Z5225 u20 20) u84 84),Z1305,Z1305⟩,⟨(R u44 (R u42 Z2244 42) 44),Z6228,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u127 Z3063 127),(R Z6991 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,Z4418,Z512,Z512⟩,⟨Z1492,(R Z5392 u86 86),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6490,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3239 63),Z7136,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4910 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1799,Z5856,Z1799,Z1799⟩,⟨(R u113 Z2635 113),Z6626,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3462,(R Z7435 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1156 88),Z5102,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6120,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6855,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z340 79),Z4170,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1335 u94 94),(R (R Z5258 u20 20) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u44 Z2260 44),Z6272,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3119,(R Z7042 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z621 15),Z4514,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z5531,Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R Z6528 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),Z7182,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1834,Z5968,Z1834,Z1834⟩,⟨Z2687,Z6699,Z2687,Z2687⟩,⟨Z3536,(R Z7578 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5144,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6155,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u113 Z2955 113),Z6900,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4222 u20 20) u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1389,(R (R Z5304 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2342,Z6328,Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z7078,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z686,Z4686,Z686,Z686⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5662,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6559,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),(R Z7238 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z864,(R Z4980 u76 76),Z864,Z864⟩,⟨(R Z1894 u38 38),Z6014,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),Z6729,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3615,(R Z7641 u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3666,(R Z7729 u94 94),(R u1 Z7 1)⟩,⟨(R Z965 u84 84),(R Z5043 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6056,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z2815 63),Z6763,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3986 u86 86),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1293,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1293,Z1293⟩,⟨Z2189,Z6196,Z2189,Z2189⟩,⟨(R Z3017 u106 106),(R Z6960 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4282 u86 86),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1442 u84 84),(R Z5362 u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u102 Z2382 102),Z6442,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3217,(R Z7119 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4770 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5779,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z6599,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,Z7331,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,Z7767,(R u65 Z31 65)⟩,⟨Z1082,(R (R Z5071 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6090,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6833 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z261,(R Z4114 u76 76),Z261,Z261⟩,⟨Z1311,(R (R Z5232 u20 20) u84 84),Z1311,Z1311⟩,⟨(R u44 Z2248 44),Z6242,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3085 44),Z6998,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4466,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1496 u94 94),(R Z5408 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2454,(R Z6496 u94 94),Z2454,Z2454⟩,⟨(R u127 Z3249 127),Z7150,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4917 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1814,Z5864,Z1814,Z1814⟩,⟨Z2652,Z6660,Z2652,Z2652⟩,⟨Z3489,(R Z7443 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1162 88),Z5112,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2076 104),(R Z6127 u94 94),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6879,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z353,(R (R (R Z4190 u20 20) u84 84) u86 86),Z353,Z353⟩,⟨(R Z1340 u94 94),(R (R Z5265 u20 20) u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2295,Z6286,Z2295,Z2295⟩,⟨(R Z3123 u108 108),Z7052,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4550,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1514,Z5550,Z1514,Z1514⟩,⟨(R u113 Z2532 113),Z6535,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),Z7196,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4946 u76 76) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1848,Z5984,Z1848,Z1848⟩,⟨(R Z2696 u84 84),Z6707,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3557,(R Z7587 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,Z5151,Z1254,Z1254⟩,⟨(R u42 Z2141 42),Z6163,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u42 Z2977 42),(R Z6906 u94 94),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4236 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R (R Z5309 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2347,Z6344,Z2347,Z2347⟩,⟨Z3177,Z7095,Z3177,Z3177⟩⟩,⟨⟨Z691,Z4700,Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5694,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),Z6564,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3319,(R Z7245 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R Z888 u20 20),(R Z4991 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1905 102),Z6019,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2745 113),Z6735,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,Z7651,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,Z7735,(R u65 Z19 65)⟩,⟨Z1023,(R Z5050 u76 76),Z1023,Z1023⟩,⟨(R u102 Z1968 102),Z6064,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2840 127),Z6784,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1297,(R (R (R Z5204 u20 20) u84 84) u86 86),Z1297,Z1297⟩,⟨Z2229,Z6203,Z2229,Z2229⟩,⟨(R u127 Z3045 127),Z6978,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z491,(R Z4302 u86 86),Z491,Z491⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5368 u86 86),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u102 Z2389 102),(R Z6452 u94 94),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3226 u94 94),(R Z7126 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4782 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,Z5788,Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z6614,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,Z7361,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,Z7839,(R u1 Z36 1)⟩,⟨Z1086,(R Z5076 u86 86),Z1086,Z1086⟩,⟨(R u104 Z2061 104),Z6099,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u88 Z2889 88),(R Z6838 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4122 u20 20) u84 84),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1318,(R (R Z5239 u20 20) u84 84),Z1318,Z1318⟩,⟨(R u44 Z2252 44),(R Z6250 u94 94),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3099,Z7007,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z556 79),Z4482,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1502,(R Z5414 u86 86),Z1502,Z1502⟩,⟨(R u49 Z2510 49),(R Z6511 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),Z7162,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u44 Z1820 44),Z5915,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2669 u20 20),Z6668,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3498,Z7451,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1217 88),Z5127,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u42 Z2089 42),Z6134,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u49 Z2927 49),Z6883,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4200 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1356,(R (R Z5276 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2318,Z6292,Z2318,Z2318⟩,⟨(R u63 Z3128 63),Z7062,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4576,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1518,Z5606,Z1518,Z1518⟩,⟨(R u113 Z2536 113),Z6540,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),Z7215,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4951 u76 76) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1856 104),Z5991,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2700,Z6713,Z2700,Z2700⟩,⟨Z3577,Z7629,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1262,Z5156,Z1262,Z1262⟩,⟨(R u42 Z2145 42),Z6170,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2987,Z6915,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4244 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,(R Z5328 u86 86),Z1400,Z1400⟩,⟨Z2352,(R Z6408 u94 94),Z2352,Z2352⟩,⟨Z3196,Z7105,Z3196,Z3196⟩⟩,⟨⟨Z696,Z4712,Z696,Z696⟩,⟨(R Z1630 u24 24),Z5728,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2568 113),Z6571,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3325,Z7253,Z3325,Z3325⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5001 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6028,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2768,Z6739,Z2768,Z2768⟩,⟨Z3635,(R Z7688 u94 94),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3730,Z7747,(R u65 Z23 65)⟩,⟨Z1049,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1049,Z1049⟩,⟨Z1977,Z6070,Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6815,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4084 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1301,(R (R Z5208 u20 20) u84 84),Z1301,Z1301⟩,⟨(R Z2238 u108 108),Z6219,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3056 127),(R Z6986 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4374,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1470,(R Z5374 u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6463,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),Z7131,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,Z5828,Z1788,Z1788⟩,⟨(R u113 Z2624 113),Z6619,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3455,Z7422,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,Z7850,(R u1 Z40 1)⟩,⟨Z1096,(R Z5083 u86 86),Z1096,Z1096⟩,⟨(R u104 Z2066 104),Z6106,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 Z2897 104),Z6845,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z308 15),Z4142,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1328,(R (R Z5245 u20 20) u84 84),Z1328,Z1328⟩,⟨(R u44 (R u42 Z2256 42) 44),Z6260,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3110,Z7036,Z3110,Z3110⟩⟩,⟨⟨(R u44 Z581 44),Z4502,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1506,Z5510,Z1506,Z1506⟩,⟨(R u49 Z2524 49),(R Z6520 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),Z7171,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 Z1827 44),Z5959,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2673 u20 20),Z6692,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3506,Z7486,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5136,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2131 u106 106),Z6139,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2946 113),(R Z6890 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4210 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1370,(R (R Z5299 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2331,Z6312,Z2331,Z2331⟩,⟨(R u127 Z3153 127),Z7070,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,Z4644,Z669,Z669⟩,⟨Z1553,Z5653,Z1553,Z1553⟩,⟨(R u113 Z2540 113),Z6554,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),Z7224,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4975 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1868 u108 108),Z5996,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2719 49),Z6721,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R Z7633 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3881,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1285,Z5179,Z1285,Z1285⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6184,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z3004,Z6934,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4252 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R Z5339 u86 86),Z1407,Z1407⟩,⟨(R u42 Z2360 42),Z6414,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3201,Z7109,Z3201,Z3201⟩⟩,⟨⟨Z706,Z4724,Z706,Z706⟩,⟨(R Z1655 u94 94),Z5749,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2572 113),Z6587,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,Z7279,Z3352,Z3352⟩⟩,⟨⟨Z934,(R Z5011 u76 76),Z934,Z934⟩,⟨(R u102 Z1955 102),Z6035,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2781,Z6746,Z2781,Z2781⟩,⟨Z3642,(R Z7695 u94 94),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z7722 u94 94),(R u1 Z4 1)⟩,⟨Z961,(R Z5031 u76 76),Z961,Z961⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6042,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2801 u86 86),Z6754,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z189 u76 76),(R Z3974 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1290,Z5188,Z1290,Z1290⟩,⟨(R u42 Z2154 42),(R Z6192 u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3014 u106 106),Z6943,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z460,(R Z4270 u86 86),Z460,Z460⟩,⟨Z1427,(R Z5355 u86 86),Z1427,Z1427⟩,⟨(R u102 Z2376 102),Z6434,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3211,Z7116,Z3211,Z3211⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5774,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),Z6595,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3375,Z7290,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,Z7763,(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),(R (R Z5068 u20 20) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2009 104),Z6086,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2881 u24 24),(R Z6829 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4106 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1306,(R (R Z5227 u20 20) u84 84),Z1306,Z1306⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6231,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3071,Z6992,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z518 15),Z4420,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1493,(R Z5393 u86 86),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6492,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),Z7142,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4913 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,Z5858,Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z6627,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,(R Z7440 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1158 88),Z5103,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6121,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u104 Z2902 104),Z6860,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z343 79),Z4174,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1336 u94 94),(R (R Z5260 u20 20) u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u44 Z2261 44),Z6278,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3120 u108 108),Z7043,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4522,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1511,Z5538,Z1511,Z1511⟩,⟨(R u113 Z2529 113),(R Z6531 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),Z7184,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 Z1838 44),Z5970,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2690,Z6700,Z2690,Z2690⟩,⟨Z3540,(R Z7584 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1235,Z5146,Z1235,Z1235⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6156,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u113 Z2956 113),Z6901,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,(R (R Z4224 u20 20) u84 84),Z406,Z406⟩,⟨Z1390,(R (R Z5306 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2343,Z6336,Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z7079,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,Z4688,Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5681,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z6560,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3300 127),(R Z7239 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z885 u20 20),(R Z4985 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1896 u38 38),Z6015,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2739 113),Z6730,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R Z7642 u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3668,(R Z7730 u94 94),(R u1 Z8 1)⟩,⟨(R Z966 u84 84),(R Z5045 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6060 u94 94),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2826 63),Z6781,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4002,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1294,(R (R (R Z5197 u20 20) u84 84) u86 86),Z1294,Z1294⟩,⟨(R u44 Z2191 44),Z6198,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3018,Z6969,Z3018,Z3018⟩⟩,⟨⟨(R u42 Z475 42),(R Z4290 u86 86),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R Z1443 u76 76),(R Z5363 u86 86),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u102 Z2383 102),Z6444,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3220,(R Z7120 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4774 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1712,Z5784,Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z6600,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3393,(R Z7350 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z7768,(R u65 Z32 65)⟩,⟨Z1083,(R (R Z5072 u20 20) u84 84),Z1083,Z1083⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6091,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6835 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4116 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1314,(R (R Z5233 u20 20) u84 84),Z1314,Z1314⟩,⟨(R u44 Z2249 44),Z6244,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3086,Z6999,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),Z4468,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1497 u94 94),(R Z5411 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2478 u40 40),(R Z6500 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3250 127),Z7151,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4920 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,Z5865,Z1815,Z1815⟩,⟨Z2655,Z6663,Z2655,Z2655⟩,⟨Z3491,Z7444,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3814,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1171,Z5114,Z1171,Z1171⟩,⟨(R u104 Z2081 104),(R Z6128 u94 94),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2912,Z6880,Z2912,Z2912⟩⟩,⟨⟨Z354,(R (R (R Z4192 u20 20) u84 84) u86 86),Z354,Z354⟩,⟨Z1341,(R (R Z5266 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2300,Z6288,Z2300,Z2300⟩,⟨Z3124,Z7056,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4558,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1515,Z5562,Z1515,Z1515⟩,⟨(R u113 Z2533 113),Z6536,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),Z7198,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4947 u76 76) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z1850 104),(R Z5986 u94 94),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2697 u84 84),Z6708,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3559,Z7596,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1257,Z5152,Z1257,Z1257⟩,⟨(R u42 Z2142 42),Z6164,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2978,Z6907,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4238 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1395,(R (R Z5311 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2348,Z6402,Z2348,Z2348⟩,⟨Z3191,(R Z7096 u94 94),Z3191,Z3191⟩⟩,⟨⟨Z693,Z4704,Z693,Z693⟩,⟨Z1606,Z5698,Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z6567,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,(R Z7246 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z889,(R Z4992 u76 76),Z889,Z889⟩,⟨(R u102 Z1906 102),Z6022,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2753,Z6736,Z2753,Z2753⟩,⟨Z3620,Z7674,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,Z7737,(R u65 Z20 65)⟩,⟨Z1025,(R Z5052 u76 76),Z1025,Z1025⟩,⟨(R u102 Z1969 102),Z6066,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2841 127),Z6790,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4056 u20 20) u76 76) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1298,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1298,Z1298⟩,⟨Z2230,Z6204,Z2230,Z2230⟩,⟨(R u127 Z3049 127),Z6980,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z502,(R Z4310 u86 86),Z502,Z502⟩,⟨Z1447,(R Z5369 u86 86),Z1447,Z1447⟩,⟨Z2390,Z6455,Z2390,Z2390⟩,⟨(R Z3227 u94 94),(R Z7127 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4788 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1770,Z5823,Z1770,Z1770⟩,⟨(R u113 Z2621 113),Z6615,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,Z7387,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,Z7841,(R u1 Z37 1)⟩,⟨Z1093,(R Z5077 u86 86),Z1093,Z1093⟩,⟨(R u104 Z2062 104),Z6100,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 Z2891 104),Z6839,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4124 u20 20) u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1322,(R (R Z5241 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u44 (R u42 Z2253 42) 44),Z6254,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3101,Z7026,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z557 79),Z4490,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,(R Z5417 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2514 49),(R Z6512 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),Z7168,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1821,Z5954,Z1821,Z1821⟩,⟨(R Z2670 u20 20),Z6672,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3500,Z7452,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1218 88),Z5128,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2099,Z6135,Z2099,Z2099⟩,⟨(R u49 Z2932 49),Z6886,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4202 u20 20) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1357,(R (R Z5288 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2326,Z6298,Z2326,Z2326⟩,⟨(R u63 Z3140 63),Z7066,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4584,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,Z5628,Z1519,Z1519⟩,⟨(R u113 Z2537 113),Z6546,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R Z7216 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4966 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1857 104),Z5992,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2706 49),Z6714,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,Z7630,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1268,Z5166,Z1268,Z1268⟩,⟨(R u42 Z2146 42),Z6172,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2992,Z6917,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4246 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R Z5329 u86 86),Z1401,Z1401⟩,⟨(R u42 Z2354 42),Z6410,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3197,Z7106,Z3197,Z3197⟩⟩,⟨⟨Z697,Z4714,Z697,Z697⟩,⟨(R Z1631 u24 24),Z5731,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2569 113),Z6572,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,Z7254,Z3326,Z3326⟩⟩,⟨⟨(R Z914 u84 84),(R Z5006 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6031,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2774 u38 38),Z6742,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3637,(R Z7691 u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7755,(R u65 Z24 65)⟩,⟨Z1064,(R (R Z5059 u20 20) u84 84),Z1064,Z1064⟩,⟨Z1990,Z6071,Z1990,Z1990⟩,⟨(R u127 Z2850 127),Z6816,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4092 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1302,(R (R Z5222 u20 20) u84 84),Z1302,Z1302⟩,⟨(R Z2240 u108 108),Z6220,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3057 127),(R Z6988 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4392,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1471,(R Z5378 u86 86),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6472,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z7133,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4907 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,Z5833,Z1789,Z1789⟩,⟨(R u113 Z2632 113),Z6622,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3456,(R Z7423 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,Z7851,(R u1 Z41 1)⟩,⟨Z1129,(R Z5084 u86 86),Z1129,Z1129⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6108,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u88 Z2898 88),Z6846,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z309 15),Z4146,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1329,(R (R Z5246 u20 20) u84 84),Z1329,Z1329⟩,⟨(R u44 (R u42 Z2257 42) 44),Z6262,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3112,Z7038,Z3112,Z3112⟩⟩,⟨⟨(R u44 Z584 44),Z4504,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1507,Z5517,Z1507,Z1507⟩,⟨(R u113 Z2525 113),(R Z6521 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),Z7172,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1828,Z5960,Z1828,Z1828⟩,⟨Z2678,Z6694,Z2678,Z2678⟩,⟨Z3517,Z7488,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3831,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5137,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2133 u106 106),Z6140,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2947 113),Z6891,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4212 u20 20) u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1371,(R (R Z5300 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2338,Z6314,Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R Z7071 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,Z4648,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5655,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6555,Z2541,Z2541⟩,⟨(R u127 Z3295 127),Z7226,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4976 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u113 Z2727 113),Z6722,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3604,(R Z7634 u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3882,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1286,Z5183,Z1286,Z1286⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6186,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z3006,(R Z6935 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z449 65),(R Z4258 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,(R Z5341 u86 86),Z1410,Z1410⟩,⟨(R u42 Z2361 42),Z6415,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3202,Z7110,Z3202,Z3202⟩⟩,⟨⟨Z708,Z4726,Z708,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5762,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),Z6588,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3353,Z7282,Z3353,Z3353⟩⟩,⟨⟨(R Z938 u20 20),(R Z5015 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1956 102),Z6036,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2787 102),Z6747,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3644,(R Z7696 u94 94),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R Z7727 u94 94),(R u1 Z5 1)⟩,⟨Z962,(R Z5032 u76 76),Z962,Z962⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6050,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2806,Z6761,Z2806,Z2806⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z3982 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1291,Z5189,Z1291,Z1291⟩,⟨(R u42 Z2155 42),Z6194,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3015 u106 106),Z6944,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z465,(R Z4274 u86 86),Z465,Z465⟩,⟨Z1433,(R Z5359 u86 86),Z1433,Z1433⟩,⟨Z2377,Z6436,Z2377,Z2377⟩,⟨Z3214,Z7117,Z3214,Z3214⟩⟩,⟨⟨Z719,(R (R Z4751 u20 20) u84 84),Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5775,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z6596,Z2594,Z2594⟩,⟨Z3378,Z7292,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,Z7765,(R u65 Z29 65)⟩,⟨Z1075,(R (R Z5069 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u104 Z2010 104),Z6087,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6830 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z244,(R Z4108 u76 76),Z244,Z244⟩,⟨Z1307,(R (R Z5229 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6232,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u44 Z3079 44),Z6995,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4422,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1494 u94 94),(R Z5404 u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6494 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),Z7144,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4915 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1812,Z5859,Z1812,Z1812⟩,⟨Z2645,Z6628,Z2645,Z2645⟩,⟨Z3465,(R Z7441 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1159 88),Z5104,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6124,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u88 Z2903 88),Z6870,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z346 79),Z4178,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1337 u94 94),(R (R Z5262 u20 20) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u44 Z2262 44),Z6280,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R Z3121 u108 108),Z7050,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4538,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1512,Z5540,Z1512,Z1512⟩,⟨(R u113 Z2530 113),(R Z6532 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z7191 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4938 u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1845 104),Z5978,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2694,Z6702,Z2694,Z2694⟩,⟨Z3542,(R Z7585 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3855,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1236,Z5147,Z1236,Z1236⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6159,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u113 Z2958 113),Z6902,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4230 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1392,(R (R Z5307 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2344,Z6338,Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z7080,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4694,Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5683,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6562,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,(R Z7242 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z886 u20 20),(R Z4987 u76 76),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1897,Z6016,Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z6731,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,Z7646,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R Z7731 u94 94),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R Z5046 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6062,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2834 127),(R Z6782 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4006,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1295,(R (R (R Z5198 u20 20) u84 84) u86 86),Z1295,Z1295⟩,⟨(R u44 Z2197 44),Z6199,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3025 63),Z6970,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4294 u86 86),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5365 u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2384,Z6446,Z2384,Z2384⟩,⟨Z3224,(R Z7124 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4780 u20 20) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1735 u38 38),Z5785,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2598 49),Z6607,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,(R Z7351 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7795,(R u65 Z34 65)⟩,⟨Z1084,(R Z5074 u86 86),Z1084,Z1084⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6094,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2886,(R Z6836 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R Z270 u38 38),(R Z4118 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1316,(R (R Z5234 u20 20) u84 84),Z1316,Z1316⟩,⟨(R u44 Z2250 44),Z6246,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u44 Z3087 44),Z7000,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4470,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R Z5412 u86 86),Z1499,Z1499⟩,⟨(R Z2503 u108 108),(R Z6503 u94 94),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3251 127),Z7159,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,Z5868,Z1817,Z1817⟩,⟨Z2664,Z6664,Z2664,Z2664⟩,⟨Z3495,Z7447,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1181,Z5116,Z1181,Z1181⟩,⟨Z2083,Z6131,Z2083,Z2083⟩,⟨(R u49 Z2920 49),Z6881,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z364,(R (R Z4194 u20 20) u84 84),Z364,Z364⟩,⟨Z1343,(R (R Z5273 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2303,Z6290,Z2303,Z2303⟩,⟨(R u63 Z3126 63),(R Z7057 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4568,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,Z5577,Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z6538,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),Z7199,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4948 u76 76) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z1851 104),(R Z5988 u94 94),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2698 u84 84),Z6711,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3566,Z7611,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1259,Z5153,Z1259,Z1259⟩,⟨(R u42 Z2143 42),Z6166,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u42 Z2981 42),Z6913,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4240 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1397,(R Z5316 u86 86),Z1397,Z1397⟩,⟨(R u42 Z2349 42),Z6404,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3194,Z7097,Z3194,Z3194⟩⟩,⟨⟨Z694,Z4708,Z694,Z694⟩,⟨(R Z1628 u24 24),Z5704,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2550 49),Z6568,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3321,(R Z7247 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4996 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1911,Z6024,Z1911,Z1911⟩,⟨Z2757,(R Z6737 u94 94),Z2757,Z2757⟩,⟨Z3632,Z7677,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,Z7738,(R u65 Z21 65)⟩,⟨Z1046,(R Z5053 u76 76),Z1046,Z1046⟩,⟨(R u102 Z1970 102),Z6067,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2846 127),Z6791,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4072 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1299,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1299,Z1299⟩,⟨(R Z2236 u108 108),Z6212,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3050 127),(R Z6982 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4356,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1452,(R Z5371 u86 86),Z1452,Z1452⟩,⟨(R u102 Z2394 102),Z6456,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3228 u94 94),Z7128,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z734 15),Z4866,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1786,Z5824,Z1786,Z1786⟩,⟨(R u113 Z2622 113),Z6616,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3451,(R Z7412 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,Z7842,(R u1 Z38 1)⟩,⟨Z1094,(R Z5078 u86 86),Z1094,Z1094⟩,⟨(R u104 Z2064 104),Z6103,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u88 Z2892 88),Z6842,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4126 u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1323,(R (R Z5243 u20 20) u84 84),Z1323,Z1323⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6255,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3106,Z7031,Z3106,Z3106⟩⟩,⟨⟨(R Z562 u76 76),Z4494,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1504,Z5418,Z1504,Z1504⟩,⟨(R u49 Z2515 49),(R Z6518 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),Z7169,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1822,Z5955,Z1822,Z1822⟩,⟨(R Z2671 u20 20),Z6690,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3503,Z7458,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1228 88),Z5130,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2109,Z6136,Z2109,Z2109⟩,⟨(R u113 Z2940 113),Z6888,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4206 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1364,(R (R Z5291 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2327,Z6310,Z2327,Z2327⟩,⟨(R u127 Z3151 127),Z7067,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4636,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1520,Z5631,Z1520,Z1520⟩,⟨(R u113 Z2538 113),Z6547,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),Z7217,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4968 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1860,Z5994,Z1860,Z1860⟩,⟨(R u49 Z2707 49),Z6716,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,Z7631,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z1282,Z5168,Z1282,Z1282⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6174,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z2998,(R Z6921 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4248 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R Z5330 u86 86),Z1404,Z1404⟩,⟨(R u42 Z2355 42),Z6411,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3199,(R Z7107 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z702,Z4716,Z702,Z702⟩,⟨(R u88 Z1649 88),Z5739,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2570 113),Z6580,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3327,Z7255,Z3327,Z3327⟩⟩,⟨⟨(R Z915 u86 86),(R Z5008 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6032,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2776 u38 38),Z6744,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3639,(R Z7693 u94 94),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7756,(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),(R (R Z5063 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2001 u40 40),Z6078,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2852 127),Z6817,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4098 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1303,(R (R Z5223 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2241,Z6222,Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R Z6989 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4408,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1490,(R Z5380 u86 86),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6480,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),Z7134,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4908 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,Z5834,Z1791,Z1791⟩,⟨(R u113 Z2633 113),Z6623,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3458,Z7432,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,Z7852,(R u1 Z42 1)⟩,⟨(R Z1153 u24 24),(R Z5086 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6111,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u104 Z2899 104),Z6847,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z320 15),Z4158,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1330,(R (R Z5248 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6263,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3115,Z7040,Z3115,Z3115⟩⟩,⟨⟨(R u44 Z585 44),Z4510,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1508,Z5519,Z1508,Z1508⟩,⟨(R u113 Z2526 113),(R Z6526 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),Z7173,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 Z1832 44),Z5962,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2681,Z6695,Z2681,Z2681⟩,⟨Z3521,(R Z7567 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3832,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5138,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2134 u106 106),Z6147,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2952 113),Z6895,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4214 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1375,(R (R Z5302 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2340,Z6316,Z2340,Z2340⟩,⟨(R u127 Z3162 127),Z7072,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,Z4678,Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5659,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6556,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3296 127),(R Z7227 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4977 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),Z5999,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),Z6727,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,(R Z7639 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3884,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1287,Z5185,Z1287,Z1287⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6188,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z3009,Z6936,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z450 65),(R Z4260 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,(R Z5350 u86 86),Z1413,Z1413⟩,⟨Z2364,Z6416,Z2364,Z2364⟩,⟨Z3203,Z7112,Z3203,Z3203⟩⟩,⟨⟨Z710,Z4728,Z710,Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5763,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2574 113),Z6590,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3357,Z7287,Z3357,Z3357⟩⟩,⟨⟨(R Z940 u20 20),(R Z5017 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1957 102),Z6038,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2790,Z6749,Z2790,Z2790⟩,⟨Z3645,(R Z7702 u94 94),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R Z7728 u94 94),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5035 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6052,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2814 63),Z6762,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3984 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1292,Z5192,Z1292,Z1292⟩,⟨(R u42 Z2156 42),Z6195,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3016 u106 106),Z6945,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z471,(R Z4276 u86 86),Z471,Z471⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5361 u86 86),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2378,Z6438,Z2378,Z2378⟩,⟨Z3215,(R Z7118 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4768 u20 20) u84 84) u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5777,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),Z6598,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,(R Z7296 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,Z7766,(R u65 Z30 65)⟩,⟨Z1081,(R (R Z5070 u20 20) u84 84),Z1081,Z1081⟩,⟨Z2029,Z6088,Z2029,Z2029⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6831 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z247,(R Z4112 u76 76),Z247,Z247⟩,⟨Z1308,(R (R Z5231 u20 20) u84 84),Z1308,Z1308⟩,⟨(R u44 Z2247 44),Z6234,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3082,Z6997,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z525 15),Z4464,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1495 u94 94),(R Z5406 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6495 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),Z7149,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4916 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1813,Z5863,Z1813,Z1813⟩,⟨Z2647,Z6659,Z2647,Z2647⟩,⟨Z3488,(R Z7442 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1161 88),Z5111,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2073 104),(R Z6125 u94 94),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6873,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z349,Z4184,Z349,Z349⟩,⟨(R Z1339 u94 94),(R (R Z5264 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u44 Z2267 44),Z6282,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R Z3122 u108 108),Z7051,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4542,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1513,Z5541,Z1513,Z1513⟩,⟨(R u113 Z2531 113),Z6534,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),Z7192,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4942 u76 76) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1847,Z5980,Z1847,Z1847⟩,⟨(R Z2695 u84 84),Z6703,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3553,(R Z7586 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1239,Z5149,Z1239,Z1239⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6160,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨Z2965,Z6904,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4234 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,(R (R Z5308 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2345,Z6342,Z2345,Z2345⟩,⟨Z3175,Z7081,Z3175,Z3175⟩⟩,⟨⟨Z690,Z4696,Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5686,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z6563,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,(R Z7244 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R Z887 u20 20),(R Z4989 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1899 102),Z6018,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2744 113),Z6732,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,Z7648,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R Z7732 u94 94),(R u1 Z18 1)⟩,⟨Z969,(R Z5047 u76 76),Z969,Z969⟩,⟨(R u102 Z1967 102),Z6063,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2837 127),Z6783,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4010,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1296,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1296,Z1296⟩,⟨Z2205,Z6200,Z2205,Z2205⟩,⟨Z3042,(R Z6971 u94 94),Z3042,Z3042⟩⟩,⟨⟨Z480,(R Z4298 u86 86),Z480,Z480⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5367 u86 86),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u102 Z2388 102),Z6448,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3225 u94 94),(R Z7125 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4781 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1762 u106 106),Z5786,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2608 49),Z6608,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3397,Z7356,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z7837,Z35⟩,⟨Z1085,(R Z5075 u86 86),Z1085,Z1085⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6095,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u104 Z2888 104),(R Z6837 u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4120 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1317,(R (R Z5236 u20 20) u84 84),Z1317,Z1317⟩,⟨(R u44 Z2251 44),Z6248,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u44 Z3091 44),Z7006,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4474,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1501,(R Z5413 u86 86),Z1501,Z1501⟩,⟨(R u49 Z2509 49),(R Z6510 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z7160,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1818,Z5871,Z1818,Z1818⟩,⟨Z2668,Z6666,Z2668,Z2668⟩,⟨Z3496,Z7450,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1216 88),Z5119,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u42 Z2084 42),Z6132,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u49 Z2921 49),Z6882,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4198 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1355,(R (R Z5275 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2304,Z6291,Z2304,Z2304⟩,⟨(R u63 Z3127 63),Z7058,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4574,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1517,Z5604,Z1517,Z1517⟩,⟨(R u113 Z2535 113),Z6539,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),Z7200,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z811,(R (R Z4950 u76 76) u86 86),Z811,Z811⟩,⟨Z1854,Z5990,Z1854,Z1854⟩,⟨(R Z2699 u84 84),Z6712,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3570,Z7622,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1260,Z5155,Z1260,Z1260⟩,⟨(R u42 Z2144 42),Z6168,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2984 42),Z6914,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4242 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,(R Z5327 u86 86),Z1398,Z1398⟩,⟨Z2351,(R Z6406 u94 94),Z2351,Z2351⟩,⟨Z3195,Z7104,Z3195,Z3195⟩⟩,⟨⟨Z695,Z4710,Z695,Z695⟩,⟨Z1629,Z5726,Z1629,Z1629⟩,⟨(R u49 Z2551 49),Z6570,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3324,Z7251,Z3324,Z3324⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4998 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1923,Z6027,Z1923,Z1923⟩,⟨Z2766,Z6738,Z2766,Z2766⟩,⟨Z3633,Z7686,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,Z7740,(R u65 Z22 65)⟩,⟨Z1048,(R Z5056 u76 76),Z1048,Z1048⟩,⟨(R u102 Z1975 102),Z6068,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2847 127),Z6792,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4078 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1300,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1300,Z1300⟩,⟨(R Z2237 u108 108),Z6218,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3051 127),(R Z6984 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4364,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1454,(R Z5372 u86 86),Z1454,Z1454⟩,⟨(R Z2397 u106 106),Z6460,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3229 u94 94),Z7129,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),Z4879,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1787,Z5827,Z1787,Z1787⟩,⟨(R u113 Z2623 113),Z6618,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,Z7421,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3771,Z7849,(R u1 Z39 1)⟩,⟨Z1095,(R Z5080 u86 86),Z1095,Z1095⟩,⟨(R u104 Z2065 104),Z6104,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6844,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z294 u86 86),Z4134,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1324,(R (R Z5244 u20 20) u84 84),Z1324,Z1324⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6256,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3108,Z7034,Z3108,Z3108⟩⟩,⟨⟨(R u44 Z580 44),Z4498,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1505,Z5509,Z1505,Z1505⟩,⟨(R u49 Z2518 49),(R Z6519 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),Z7170,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 Z1826 44),Z5956,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2672 u20 20),Z6691,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3505,Z7484,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5134,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2130 u106 106),Z6138,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2943 113),Z6889,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4208 u20 20) u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1369,(R (R Z5298 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2328,Z6311,Z2328,Z2328⟩,⟨(R u127 Z3152 127),Z7069,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4640,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1521,Z5652,Z1521,Z1521⟩,⟨(R u113 Z2539 113),Z6548,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3293 127),Z7221,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4973 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1863 104),Z5995,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2717 49),(R Z6720 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3594,Z7632,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,⟨Z1283,Z5171,Z1283,Z1283⟩,⟨(R u44 (R u42 Z2148 42) 44),Z6182,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z3002,Z6930,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4250 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z5336 u86 86),Z1406,Z1406⟩,⟨Z2358,Z6412,Z2358,Z2358⟩,⟨Z3200,Z7108,Z3200,Z3200⟩⟩,⟨⟨Z704,Z4720,Z704,Z704⟩,⟨(R u88 Z1650 88),Z5743,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2571 113),Z6586,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3328,Z7256,Z3328,Z3328⟩⟩,⟨⟨Z917,(R Z5010 u76 76),Z917,Z917⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6034,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2778 u38 38),Z6745,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3641,(R Z7694 u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,Z7757,(R u65 Z26 65)⟩,⟨(R Z1071 u86 86),(R (R Z5065 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2002 u40 40),Z6079,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2855,(R Z6818 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),(R Z4100 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1304,(R (R Z5224 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6226,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3062 127),(R Z6990 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4412,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1491,(R Z5381 u86 86),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6488,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),Z7135,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4909 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1796,Z5853,Z1796,Z1796⟩,⟨(R u113 Z2634 113),Z6624,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,(R Z7434 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1154 u24 24),(R Z5087 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6112,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u88 Z2900 88),Z6853,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z334 79),Z4168,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1334,(R (R Z5254 u20 20) u84 84),Z1334,Z1334⟩,⟨(R u44 Z2259 44),Z6270,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3118 u108 108),Z7041,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z618,Z4512,Z618,Z618⟩,⟨Z1509,Z5521,Z1509,Z1509⟩,⟨(R u113 Z2527 113),(R Z6527 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),Z7178,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z1833 44),Z5964,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2684,Z6696,Z2684,Z2684⟩,⟨Z3524,Z7577,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5140,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2135,Z6148,Z2135,Z2135⟩,⟨(R u113 Z2953 113),Z6899,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4216 u20 20) u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1376,(R (R Z5303 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2341,Z6318,Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z7074,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z682,Z4680,Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5661,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6558,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),Z7237,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4978 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),Z6008,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2732 113),Z6728,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3614,(R Z7640 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z174,Z3885,Z174,Z174⟩,⟨Z1288,Z5186,Z1288,Z1288⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z6190 u94 94),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R Z3012 u106 106),Z6937,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4262 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1421,(R Z5352 u86 86),Z1421,Z1421⟩,⟨(R u42 Z2367 42),Z6418,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3208,Z7114,Z3208,Z3208⟩⟩,⟨⟨Z712,Z4730,Z712,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5764,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z6591,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,Z7288,Z3359,Z3359⟩⟩,⟨⟨(R Z941 u20 20),(R Z5019 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1958 102),Z6039,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2793 102),Z6752,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3649,(R Z7709 u94 94),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26310 ok26310)
