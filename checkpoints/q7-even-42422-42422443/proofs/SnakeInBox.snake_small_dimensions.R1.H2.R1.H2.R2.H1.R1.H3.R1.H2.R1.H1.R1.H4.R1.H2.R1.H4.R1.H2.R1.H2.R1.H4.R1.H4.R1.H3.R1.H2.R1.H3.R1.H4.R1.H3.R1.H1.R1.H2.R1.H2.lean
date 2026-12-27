import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s23110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335372) (lf 57349) (lf 57349)) (node (lf 32439284441139) (lf 123157516910646) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555817037) (lf 7305577262904345001996) (lf 53332555817037) (lf 53332555817037)) (lf 8658067521)) (node (node (lf 11476885643) (lf 1135020364117164048) (lf 11476885643) (lf 11476885643)) (node (lf 67623924949035) (lf 1008926169741606988) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852630117) (lf 801722104512135188) (lf 7852630117) (lf 7852630117)) (lf 3277107)) (node (node (lf 14429642899) (lf 85766202359836) (lf 14429642899) (lf 14429642899)) (node (lf 47834058006599) (lf 990873288258060308) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986896947) (lf 8707709977384637136946) (lf 7986896947) (lf 7986896947)) (lf 3375457)) (node (node (lf 188431) (lf 15033172014) (lf 188431) (lf 188431)) (node (lf 1835214) (lf 103360469073980) (lf 1835214) (lf 1835214)) (node (lf 16980599027) (lf 9002920938456868274236) (lf 16980599027) (lf 16980599027)) (lf 878301993096364056))) (node (node (node (lf 1204363) (lf 1335408) (lf 1204363) (lf 1204363)) (node (lf 31339638579221) (lf 622656) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103322218715) (lf 990868890009927692) (lf 139103322218715) (lf 139103322218715)) (lf 3482023)) (node (node (lf 5301739535) (lf 10200924184) (lf 5301739535) (lf 5301739535)) (node (lf 33539064504349) (lf 14630649946) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781959) (lf 7453367392674450538516) (lf 16577781959) (lf 16577781959)) (lf 3408193)) (node (node (lf 6107144219) (lf 85767007764508) (lf 6107144219) (lf 6107144219)) (node (lf 1646665) (lf 860290894329774122) (lf 1646665) (lf 1646665)) (node (lf 68727329300533) (lf 909830483788398648) (lf 68727329300533) (lf 68727329300533)) (lf 3244397)) (node (node (lf 2214830097) (lf 900822184887795764) (lf 2214830097) (lf 2214830097)) (node (lf 1761367) (lf 1062957277017636932) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 8707773037675025088580) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1116982328255512604))) (node (node (node (lf 10000375941) (lf 702645106632753168) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593337364) (lf 13422395464) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843297) (lf 882782499758440460) (lf 1843297) (lf 1843297)) (lf 3490073)) (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 105012756152332) (lf 532543) (lf 532543)) (node (lf 1941613) (lf 882798990016725030) (lf 1941613) (lf 1941613)) (lf 3293511)) (node (node (lf 33537050976269) (lf 8265069172313467502620) (lf 33537050976269) (lf 33537050976269)) (node (lf 99740291233317385788735498) (lf 846774592856358962) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 108858631045176) (lf 8121147447) (lf 8121147447)) (lf 3506553)) (node (node (lf 19596607540) (lf 113254932774964) (lf 19596607540) (lf 19596607540)) (node (lf 53332287348761) (lf 1062960575552520266) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664395965) (lf 945864779305205830) (lf 139104664395965) (lf 139104664395965)) (lf 123158389325876))) (node (node (node (lf 13490135173) (lf 138546787024912) (lf 13490135173) (lf 13490135173)) (node (lf 31339772813337) (lf 8043744296414825070664) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990885) (lf 1098955282677694476) (lf 1990885) (lf 1990885)) (lf 3260709)) (node (node (lf 86321931657349) (lf 1116976278525280280) (lf 86321931657349) (lf 86321931657349)) (node (lf 1614019) (lf 1062926485121916940) (lf 1614019) (lf 1614019)) (node (lf 7584210991) (lf 1062942977796014122) (lf 7584210991) (lf 7584210991)) (lf 3342675)) (node (node (lf 103914386137229) (lf 109955995041838) (lf 103914386137229) (lf 103914386137229)) (node (lf 51132458639373) (lf 108858027065400) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528305946681) (lf 7305793462074738245692) (lf 66528305946681) (lf 66528305946681)) (lf 89620666875920)) (node (node (lf 15771984011) (lf 1135030259721961524) (lf 15771984011) (lf 15771984011)) (node (lf 51133398212635) (lf 129749620613208) (lf 51133398212635) (lf 51133398212635)) (node (lf 909407) (lf 9003074072938827055186) (lf 909407) (lf 909407)) (lf 1116994973108994106)))) (node (node (node (node (lf 155655) (lf 136350381572172) (lf 155655) (lf 155655)) (node (lf 11289668611578937106450) (lf 12482773050) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 51133398229021) (lf 666609717644263436) (lf 51133398229021) (lf 51133398229021)) (lf 8657969217)) (node (node (lf 1155085) (lf 16643981328) (lf 1155085) (lf 1155085)) (node (lf 138001394393259) (lf 117661569302606) (lf 138001394393259) (lf 138001394393259)) (node (lf 958565) (lf 882786895388934164) (lf 958565) (lf 958565)) (lf 3506487)) (node (node (lf 7896026202252887867526) (lf 10469408796) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 98530627489893313900199942) (lf 1062930883168428052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846332147) (lf 7748515314347014651954) (lf 16846332147) (lf 16846332147)) (lf 3490145)) (node (node (lf 1319067) (lf 837769590141796404) (lf 1319067) (lf 1319067)) (node (lf 50033618214931) (lf 1062954528037240892) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315739) (lf 1098981670956761148) (lf 16846315739) (lf 16846315739)) (lf 1008913529116033048))) (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (node (lf 64325524299827) (lf 14362001472) (lf 64325524299827) (lf 64325524299827)) (node (lf 138553499295962) (lf 7231970430594467725324) (lf 138553499295962) (lf 138553499295962)) (lf 3293453)) (node (node (lf 113259295359110) (lf 83567179104280) (lf 113259295359110) (lf 113259295359110)) (node (lf 68723839311925) (lf 16643981424) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925227) (lf 9002893894868871446548) (lf 1925227) (lf 1925227)) (lf 3522881)) (node (node (lf 10537361547) (lf 900805692481929244) (lf 10537361547) (lf 10537361547)) (node (lf 57730333745221) (lf 891806191083634730) (lf 57730333745221) (lf 57730333745221)) (node (lf 13724936103172250566708) (lf 103361072824376) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3375473)) (node (node (lf 4362346521) (lf 109955995140148) (lf 4362346521) (lf 4362346521)) (node (lf 65426781003847) (lf 909835982755938374) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245805) (lf 8707809066472044118084) (lf 139105067245805) (lf 139105067245805)) (lf 1597486))) (node (node (node (lf 2617368583) (lf 1008889885857349648) (lf 2617368583) (lf 2617368583)) (node (lf 65424767508519) (lf 109958679593032) (lf 65424767508519) (lf 65424767508519)) (node (lf 17248821469) (lf 891789697939456012) (lf 17248821469) (lf 17248821469)) (lf 3473693)) (node (node (lf 14161207443) (lf 837753098675372056) (lf 14161207443) (lf 14161207443)) (node (lf 1564859) (lf 882782499154460684) (lf 1564859) (lf 1564859)) (node (lf 68727060930637) (lf 107756703383590) (lf 68727060930637) (lf 68727060930637)) (lf 3244363)) (node (node (lf 85837127537679366701088780) (lf 119857237147676) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1053962173398212802) (lf 891810589130145842) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712130791) (lf 111057654333496) (lf 16712130791) (lf 16712130791)) (lf 3391869)) (node (node (lf 30239724199943) (lf 138546787221556) (lf 30239724199943) (lf 30239724199943)) (node (lf 66526963769417) (lf 115461539430482) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445872513900345000124) (lf 945866978328461386) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 837769597188259894))) (node (node (node (lf 1138699) (lf 524304) (lf 1138699) (lf 1138699)) (node (lf 66524279136281) (lf 963883575726948428) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 9003074034455920082956) (lf 1990887) (lf 1990887)) (lf 3309863)) (node (node (lf 83572884127876) (lf 10201464856) (lf 83572884127876) (lf 83572884127876)) (node (lf 1613893) (lf 860280997248581652) (lf 1613893) (lf 1613893)) (node (lf 131407344877774) (lf 882798991359115306) (lf 131407344877774) (lf 131407344877774)) (lf 3293529)) (node (node (lf 6936696433977169445004) (lf 138546787024942) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12322920488879339945998) (lf 6376063032) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 113643749955258445145505848) (lf 8117450201319434911804) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 10939269136)) (node (node (lf 1941675) (lf 900819985864589366) (lf 1941675) (lf 1941675)) (node (lf 138003542139091) (lf 120953259155548) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105583) (lf 1099008059235991640) (lf 2105583) (lf 2105583)) (lf 113260637044800)))) (node (node (node (node (lf 1138821) (lf 981897979403911246) (lf 1138821) (lf 1138821)) (node (lf 102816619585683) (lf 12482871354) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057693) (lf 801717703244398604) (lf 68725987057693) (lf 68725987057693)) (lf 17249018081)) (node (node (lf 9887797105876965343236) (lf 123152819290128) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9224227824150620029098) (lf 8043744299713359953998) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547845) (lf 81370840236052) (lf 16443547845) (lf 16443547845)) (lf 3391803)) (node (node (lf 10330573015638421454868) (lf 819740898383806492) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 118211393167559) (lf 103360468844582) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577880243) (lf 9002893911361545863218) (lf 16577880243) (lf 16577880243)) (lf 3309923)) (node (node (lf 1269911) (lf 12214255668) (lf 1269911) (lf 1269911)) (node (lf 12470512451469747699730) (lf 909834883244310596) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846119099) (lf 7453376426261984362564) (lf 16846119099) (lf 16846119099)) (lf 89620667170844))) (node (node (node (lf 106501) (lf 1117012565295038554) (lf 106501) (lf 106501)) (node (lf 4094107701) (lf 16643981376) (lf 4094107701) (lf 4094107701)) (node (lf 794719) (lf 846753701665669132) (lf 794719) (lf 794719)) (lf 3457297)) (node (node (lf 149535729000460) (lf 981868287690702872) (lf 149535729000460) (lf 149535729000460)) (node (lf 11658900734477227950108) (lf 9298167937122211463254) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16040960235) (lf 909808495569223700) (lf 16040960235) (lf 16040960235)) (lf 3227973)) (node (node (lf 14698111123) (lf 9150485866255372320796) (lf 14698111123) (lf 14698111123)) (node (lf 1646789) (lf 93464864423978) (lf 1646789) (lf 1646789)) (node (lf 1135043461982863588) (lf 909834881834975288) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3506545)) (node (node (lf 6510092321) (lf 123151745286196) (lf 6510092321) (lf 6510092321)) (node (lf 135804116066455) (lf 108858631249990) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067049149) (lf 1098986069003272260) (lf 139105067049149) (lf 139105067049149)) (lf 102259078152244))) (node (node (node (lf 1237127) (lf 900805692213133328) (lf 1237127) (lf 1237127)) (node (lf 93696104730989123407855638) (lf 8265069196502723313736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 8117477196528920117260) (lf 876645) (lf 876645)) (lf 3408159)) (node (node (lf 1220629) (lf 10201071640) (lf 1220629) (lf 1220629)) (node (lf 96718788228421268288241696) (lf 909804096918732812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788193594314358860) (lf 1099008059235991590) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3359055)) (node (node (lf 86322065875085) (lf 138548935098396) (lf 86322065875085) (lf 86322065875085)) (node (lf 8634058124478159274122) (lf 105015306682418) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880247) (lf 120952453791800) (lf 16577880247) (lf 16577880247)) (lf 3359103)) (node (node (lf 1324114369164140550) (lf 14362001460) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12691900407449987498056) (lf 1062964968028889170) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1056891) (lf 111057654448202) (lf 1056891) (lf 1056891)) (lf 963870386754863158))) (node (node (node (lf 2885902347) (lf 13422362640) (lf 2885902347) (lf 2885902347)) (node (lf 66524816023577) (lf 14630469708) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990851) (lf 765693304271880212) (lf 1990851) (lf 1990851)) (lf 3260715)) (node (node (lf 3691192343) (lf 1116976278525575192) (lf 3691192343) (lf 3691192343)) (node (lf 11953940559313576148996) (lf 882786897200971796) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1657386792662171752) (lf 882803388063350834) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3490139)) (node (node (lf 8117414155484147122316) (lf 136347495432238) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13893197967) (lf 129755190755384) (lf 13893197967) (lf 13893197967)) (node (lf 16712122612) (lf 7453376421863937851452) (lf 16712122612) (lf 16712122612)) (lf 1597456)) (node (node (lf 1941693) (lf 100063074844726) (lf 1941693) (lf 1941693)) (node (lf 138003407855819) (lf 129749620686943) (lf 138003407855819) (lf 138003407855819)) (lf 2056383) (lf 123156241842240)))) (node (node (node (node (lf 1138823) (lf 14362894422) (lf 1138823) (lf 1138823)) (node (lf 1089971177395601554) (lf 109956263641152) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12839492374438441861148) (lf 846753699786588172) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3285391)) (node (node (lf 10537246859) (lf 85772107743256) (lf 10537246859) (lf 10537246859)) (node (lf 1548349) (lf 123159664394326) (lf 1548349) (lf 1548349)) (node (lf 7986798663) (lf 846758099712180244) (lf 7986798663) (lf 7986798663)) (lf 3244349)) (node (node (lf 10805780629) (lf 7379535384781250838556) (lf 10805780629) (lf 10805780629)) (node (lf 118211393151111) (lf 12818645030) (lf 118211393151111) (lf 118211393151111)) (node (lf 2007157) (lf 1098976173398622258) (lf 2007157) (lf 2007157)) (lf 3309929)) (node (node (lf 1564823) (lf 100063074762804) (lf 1564823) (lf 1564823)) (node (lf 1089990970954113218) (lf 990899682979577924) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329366109) (lf 7748542345840383574084) (lf 68727329366109) (lf 68727329366109)) (lf 13087506460))) (node (node (node (lf 565253) (lf 1135030264486920288) (lf 565253) (lf 565253)) (node (lf 4094074901) (lf 1117015860944044096) (lf 4094074901) (lf 4094074901)) (node (lf 1843423) (lf 7453367388276404027404) (lf 1843423) (lf 1843423)) (lf 3277077)) (node (node (lf 3422740499) (lf 1134990677303001112) (lf 3422740499) (lf 3422740499)) (node (lf 139100906021021) (lf 76972189597708) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943819) (lf 1098959680724205588) (lf 16040943819) (lf 16040943819)) (lf 3162439)) (node (node (lf 1286173) (lf 1134992876326453276) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385855918146) (lf 1098983323848310826) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 138555110105316) (lf 107759119401016) (lf 138555110105316) (lf 138555110105316)) (lf 3309941)) (node (node (lf 123156108116120) (lf 927851479636181044) (lf 123156108116120) (lf 123156108116120)) (node (lf 1108007568553853078) (lf 111057050468426) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224653533) (lf 1098986069003403332) (lf 141304224653533) (lf 141304224653533)) (lf 1597492))) (node (node (node (lf 1253511) (lf 102258474123280) (lf 1253511) (lf 1253511)) (node (lf 135252682399922) (lf 123158724870216) (lf 135252682399922) (lf 135252682399922)) (node (lf 942187) (lf 8707809035685718540300) (lf 942187) (lf 942187)) (lf 3522847)) (node (node (lf 10182836929063844724740) (lf 1116976278525181976) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 565315) (lf 990868890211549196) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 882798990016839722) (lf 1957999) (lf 1957999)) (lf 3162451)) (node (node (lf 121508719730843) (lf 9298167905236374257692) (lf 121508719730843) (lf 121508719730843)) (node (lf 59929625469003) (lf 103360468844600) (lf 59929625469003) (lf 59929625469003)) (node (lf 9150697582724241866934) (lf 1062970465587003448) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3506559)) (node (node (lf 1342130966160039946) (lf 16643981364) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1794139) (lf 120952655151192) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 8707854105766852788298) (lf 1007735) (lf 1007735)) (lf 1135007172595253302))) (node (node (node (lf 11476770955) (lf 13825064976) (lf 11476770955) (lf 11476770955)) (node (lf 33539064487979) (lf 16912449612) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 7231925398996240449556) (lf 7315726437) (lf 7315726437)) (lf 3457327)) (node (node (lf 10268893319) (lf 10469359644) (lf 10268893319) (lf 10268893319)) (node (lf 1026930679425286276) (lf 945860935041040404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990771) (lf 1062947375842525234) (lf 1990771) (lf 1990771)) (lf 3277149)) (node (node (lf 778273) (lf 622638) (lf 778273) (lf 778273)) (node (lf 8781650092016033906830) (lf 891816086688284732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615707) (lf 909830484728037436) (lf 8389615707) (lf 8389615707)) (lf 123158389325840)) (node (node (lf 25841409253391) (lf 12214435894) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956933029675162) (lf 1099008059235991647) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445859000902036996286) (lf 138549404860480))))) (node (node (node (node (node (lf 90117) (lf 1597516) (lf 90117) (lf 90117)) (node (lf 32439150206995) (lf 12214730806) (lf 32439150206995) (lf 32439150206995)) (node (lf 68725987057755) (lf 7453151215494289850380) (lf 68725987057755) (lf 68725987057755)) (lf 8658034801)) (node (node (lf 13624369291) (lf 14362001424) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550665754) (lf 123152819290188) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 8707664924895688933396) (lf 7315693637) (lf 7315693637)) (lf 3424565)) (node (node (lf 12282159239) (lf 900805692213329948) (lf 12282159239) (lf 12282159239)) (node (lf 56630687899719) (lf 105013293416468) (lf 56630687899719) (lf 56630687899719)) (node (lf 8255332435) (lf 9002857882564526833714) (lf 8255332435) (lf 8255332435)) (lf 3408225)) (node (node (lf 778263) (lf 917550) (lf 778263) (lf 778263)) (node (lf 15034073288) (lf 990895278490615868) (lf 15034073288) (lf 15034073288)) (node (lf 16980599019) (lf 9002956967253887303740) (lf 16980599019) (lf 16980599019)) (lf 89620398735384))) (node (node (node (lf 1335435) (lf 1597552) (lf 1335435) (lf 1335435)) (node (lf 64325255864371) (lf 136347495530560) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709890977949) (lf 76972793724940) (lf 123709890977949) (lf 123709890977949)) (lf 3383707)) (node (node (lf 5301985295) (lf 1116976278525034520) (lf 5301985295) (lf 5301985295)) (node (lf 68723570860085) (lf 15033303136) (lf 68723570860085) (lf 68723570860085)) (node (lf 135255904018630) (lf 882786896731209748) (lf 135255904018630) (lf 135255904018630)) (lf 3440961)) (node (node (lf 3959644179) (lf 10469507100) (lf 3959644179) (lf 3959644179)) (node (lf 48933166964805) (lf 846770194809847850) (lf 48933166964805) (lf 48933166964805)) (node (lf 13724936103172250681396) (lf 945859281344233528) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3309933)) (node (node (lf 4362346525) (lf 12482723892) (lf 4362346525) (lf 4362346525)) (node (lf 48934106587207) (lf 1062957271447494724) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419772) (lf 9002920942854914785348) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1134996726765027356))) (node (node (node (lf 13221601413) (lf 83566373568528) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 963880277192048712) (lf 1499191) (lf 1499191)) (node (lf 106390194929471084095537184) (lf 8707745985290935238668) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3522841)) (node (node (lf 12013707411) (lf 8264961083723387158552) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 860290892316508172) (lf 516155) (lf 516155)) (node (lf 68727060930667) (lf 882803388063301670) (lf 68727060930667) (lf 68727060930667)) (lf 3342663)) (node (node (lf 51129237020685) (lf 927827292662120476) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314800843) (lf 882810542271004722) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896951) (lf 1098987168514752568) (lf 7986896951) (lf 7986896951)) (lf 3539321)) (node (node (lf 19596607492) (lf 622644) (lf 19596607492) (lf 19596607492)) (node (lf 66526426882121) (lf 1062960569982378058) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104127525053) (lf 990900775847395398) (lf 139104127525053) (lf 139104127525053)) (lf 10939662388))) (node (node (node (lf 1646725) (lf 12214255632) (lf 1646725) (lf 1646725)) (node (lf 66524279136309) (lf 8265105225299742343240) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876163) (lf 8707854071681992327180) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 702645114753925252) (lf 113259898847256) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1630403) (lf 1098983321835044876) (lf 1630403) (lf 1630403)) (node (lf 7449731119) (lf 1098971775351849002) (lf 7449731119) (lf 7449731119)) (lf 3359063)) (node (node (lf 121506572181645) (lf 5100699694) (lf 121506572181645) (lf 121506572181645)) (node (lf 59928551661581) (lf 111057050353720) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500640313) (lf 7453367414664683094076) (lf 66527500640313) (lf 66527500640313)) (lf 10939170832)) (node (node (lf 1053944578863022218) (lf 138546787516468) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 104576584825608357357961242) (lf 134153237332056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 120953259130968) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1135009371618508858)))) (node (node (node (node (lf 155659) (lf 136352529055820) (lf 155659) (lf 155659)) (node (lf 11289920815357227335731) (lf 102262098100282) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 68725718605853) (lf 8707529812508821061644) (lf 68725718605853) (lf 68725718605853)) (lf 8657838145)) (node (node (lf 42332338626571) (lf 16912449552) (lf 42332338626571) (lf 42332338626571)) (node (lf 102816351084699) (lf 123159127523406) (lf 102816351084699) (lf 102816351084699)) (node (lf 827461) (lf 909808493555810324) (lf 827461) (lf 827461)) (lf 3211577)) (node (node (lf 1253401) (lf 1008892084880834588) (lf 1253401) (lf 1253401)) (node (lf 98531217785703672605851654) (lf 1098983322371915796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443662547) (lf 882803389405626418) (lf 16443662547) (lf 16443662547)) (lf 3514795)) (node (node (lf 1319063) (lf 100059853537332) (lf 1319063) (lf 1319063)) (node (lf 63227757748243) (lf 1098981670956818492) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315707) (lf 8707854098070271393852) (lf 16846315707) (lf 16846315707)) (lf 1116982327987077144))) (node (node (node (lf 7158066364012550996100) (lf 16913031292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557187605) (lf 14630469696) (lf 3557187605) (lf 3557187605)) (node (lf 123160135155868) (lf 7305757406889440149516) (lf 123160135155868) (lf 123160135155868)) (lf 3326221)) (node (node (lf 149534722342924) (lf 900803493190074392) (lf 149534722342924) (lf 149534722342924)) (node (lf 68723839311901) (lf 16912449648) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315742795) (lf 891794095985967124) (lf 7315742795) (lf 7315742795)) (lf 3547567)) (node (node (lf 12550643867) (lf 7600959364060951412764) (lf 12550643867) (lf 12550643867)) (node (lf 13490512069) (lf 909820589593149482) (lf 13490512069) (lf 13490512069)) (node (lf 139104933028083) (lf 1062952873400696888) (lf 139104933028083) (lf 139104933028083)) (lf 3408241)) (node (node (lf 6509830169) (lf 5100798004) (lf 6509830169) (lf 6509830169)) (node (lf 103367511432038939215052822) (lf 945864779774967878) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067245789) (lf 990899676335767620) (lf 139105067245789) (lf 139105067245789)) (lf 136352529055790))) (node (node (node (lf 2617434119) (lf 1116976278524854288) (lf 2617434119) (lf 2617434119)) (node (lf 30239992635415) (lf 113263120072776) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304993) (lf 8707754992490189996044) (lf 15101304993) (lf 15101304993)) (lf 3490077)) (node (node (lf 12013756563) (lf 102264782405656) (lf 12013756563) (lf 12013756563)) (node (lf 1564855) (lf 891789698409218060) (lf 1564855) (lf 1564855)) (node (lf 13429734148749317144652) (lf 5906038822) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3260747)) (node (node (lf 85837127663781805736280084) (lf 123155772080156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 981897982089117834) (lf 909824987639660594) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130775) (lf 1062960569982206008) (lf 16712130775) (lf 16712130775)) (lf 3416479)) (node (node (lf 56628540203047) (lf 13825065012) (lf 56628540203047) (lf 56628540203047)) (node (lf 53332287234073) (lf 115455096979538) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445872513899808129212) (lf 945866979402203210) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 100066497396790))) (node (node (node (lf 1006739467) (lf 136347495432208) (lf 1006739467) (lf 1006739467)) (node (lf 35737953542169) (lf 981897974504865868) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 882786895388786708) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 85771907383428) (lf 136349643374616) (lf 85771907383428) (lf 85771907383428)) (node (lf 11953940561512800755778) (lf 860285395295158292) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 70926084186217) (lf 882798992432857130) (lf 70926084186217) (lf 70926084186217)) (lf 3342681)) (node (node (lf 8117288054694580748428) (lf 12214255662) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12322920488879339913230) (lf 14965997624) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140754200477940) (lf 882808888037507132) (lf 140754200477940) (lf 140754200477940)) (lf 10939367440)) (node (node (lf 15906349227) (lf 100060658925622) (lf 15906349227) (lf 15906349227)) (node (lf 121510733439131) (lf 1062970465587028060) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105535) (lf 9003074078436385194076) (lf 2105535) (lf 2105535)) (lf 1335360)))) (node (node (node (node (lf 1204357) (lf 113260637323342) (lf 1204357) (lf 1204357)) (node (lf 133603213598867) (lf 117660227125306) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718491165) (lf 6936777489418304241676) (lf 68725718491165) (lf 68725718491165)) (lf 3162371)) (node (node (lf 9887797112474236461066) (lf 1135030259721961488) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 9224227824150620029082) (lf 981897975981359182) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134156258156740) (lf 1062930883168108564) (lf 134156258156740) (lf 134156258156740)) (lf 3440955)) (node (node (lf 84628054252200188107210772) (lf 100066027552796) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127008023060679) (lf 107758515421222) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846315731) (lf 9002902918560800620594) (lf 16846315731) (lf 16846315731)) (lf 3342691)) (node (node (lf 1269903) (lf 963870381587218484) (lf 1269903) (lf 1269903)) (node (lf 12470512453668770955282) (lf 945863686705791044) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9298289549712696230074) (lf 891820484265033796) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 89620667269148))) (node (node (node (lf 4630618117) (lf 1117012567442522202) (lf 4630618117) (lf 4630618117)) (node (lf 3825639445) (lf 16912449600) (lf 3825639445) (lf 3825639445)) (node (lf 778331) (lf 8707709956493916209164) (lf 778331) (lf 778331)) (lf 3490065)) (node (node (lf 1204243) (lf 1008889885857579032) (lf 1204243) (lf 1204243)) (node (lf 11658900736126696718364) (lf 107764958093380) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16846266603) (lf 8707773011286746021908) (lf 16846266603) (lf 16846266603)) (lf 3260741)) (node (node (lf 12550627467) (lf 10469605404) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 990885382885965866) (lf 1663051) (lf 1663051)) (node (lf 138555110105330) (lf 945863679390810168) (lf 138555110105330) (lf 138555110105330)) (lf 3539313)) (node (node (lf 10805813401) (lf 7516717108) (lf 10805813401) (lf 10805813401)) (node (lf 1108007568553951430) (lf 1062958370959122502) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719085) (lf 990899677141106756) (lf 141304224719085) (lf 141304224719085)) (lf 10939269172))) (node (node (node (lf 1630343) (lf 10469212176) (lf 1630343) (lf 1630343)) (node (lf 93696104730989123407757334) (lf 927851481917931592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942181) (lf 909804097522712588) (lf 942181) (lf 942181)) (lf 3440927)) (node (node (lf 29139004497941) (lf 981868287690801176) (lf 29139004497941) (lf 29139004497941)) (node (lf 11806492703664705601568) (lf 945860934504169484) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16980484331) (lf 801734195918815274) (lf 16980484331) (lf 16980484331)) (lf 3408207)) (node (node (lf 121506572230805) (lf 8043744272225569259548) (lf 121506572230805) (lf 121506572230805)) (node (lf 51132458688581) (lf 1062947375842844722) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781975) (lf 6980042808) (lf 16577781975) (lf 16577781975)) (lf 3383707)) (node (node (lf 1400875) (lf 14630469684) (lf 1400875) (lf 1400875)) (node (lf 12691792317210438467608) (lf 1098993770618060882) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1056887) (lf 1062960569982320714) (lf 1056887) (lf 1056887)) (lf 100066497790006))) (node (node (node (lf 5033517067) (lf 963880277192015888) (lf 5033517067) (lf 5033517067)) (node (lf 11511308769138242404404) (lf 15033172044) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1990819) (lf 7231889370199221420052) (lf 1990819) (lf 1990819)) (lf 3309867)) (node (node (lf 5838675991) (lf 9298275989428408090648) (lf 5838675991) (lf 5838675991)) (node (lf 11953940561512599404548) (lf 891794096455729172) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1657395039200723052) (lf 97862440910898) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539291)) (node (node (lf 8117414157133615890572) (lf 109956263641134) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16040714439) (lf 134153237332024) (lf 16040714439) (lf 16040714439)) (node (lf 17181909238) (lf 891816086218522684) (lf 17181909238) (lf 17181909238)) (lf 119857706909712)) (node (node (lf 1941645) (lf 1116992771199598646) (lf 1941645) (lf 1941645)) (node (lf 120410684874907) (lf 134153237332072) (lf 120410684874907) (lf 120410684874907)) (lf 2023663) (lf 10939662400)))) (node (node (node (node (lf 1204359) (lf 14631329882) (lf 1204359) (lf 1204359)) (node (lf 1089973376418857106) (lf 927851479636181056) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 105181121531399715726917660) (lf 882782497342423052) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 3293443)) (node (node (lf 10537246853) (lf 9150287705672744402968) (lf 10537246853) (lf 10537246853)) (node (lf 35738222026805) (lf 14362214486) (lf 35738222026805) (lf 35738222026805)) (node (lf 7986798631) (lf 846758100785922068) (lf 7986798631) (lf 7986798631)) (lf 3277117)) (node (node (lf 87971199107220) (lf 102265050841116) (lf 87971199107220) (lf 87971199107220)) (node (lf 7896134315035445444742) (lf 6980100134) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727329415221) (lf 1098976173398753330) (lf 68727329415221) (lf 68727329415221)) (lf 3342697)) (node (node (lf 1564815) (lf 1116992771199516724) (lf 1564815) (lf 1564815)) (node (lf 981902380672499858) (lf 990899676537126980) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329366077) (lf 909834882774548548) (lf 68727329366077) (lf 68727329366077)) (lf 981874339434151964))) (node (node (node (lf 1155205) (lf 136350381572208) (lf 1155205) (lf 1155205)) (node (lf 7852236853) (lf 136347495825472) (lf 7852236853) (lf 7852236853)) (node (lf 1827035) (lf 7748515293456293724172) (lf 1827035) (lf 1827035)) (lf 3293461)) (node (node (lf 5570453523) (lf 6863008534118911098904) (lf 5570453523) (lf 5570453523)) (node (lf 16980091037) (lf 860280996711710732) (lf 16980091037) (lf 16980091037)) (node (lf 16846250187) (lf 1062930883168501780) (lf 16846250187) (lf 16846250187)) (lf 3211591)) (node (node (lf 15944730714125) (lf 113260167282716) (lf 15944730714125) (lf 15944730714125)) (node (lf 99739700883462732043010058) (lf 1098971775352168490) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 1062957271447273528) (lf 2023543) (lf 2023543)) (lf 3252619)) (node (node (lf 1400995) (lf 13422362676) (lf 1400995) (lf 1400995)) (node (lf 9076798001593970114710) (lf 990902975072010314) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224522429) (lf 9003074065242245660740) (lf 141304224522429) (lf 141304224522429)) (lf 117658683621428))) (node (node (node (lf 13490135175) (lf 4295393296) (lf 13490135175) (lf 13490135175)) (node (lf 1107989974220161174) (lf 13422690376) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 13060808272824844976194) (lf 990868890010189836) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3178789)) (node (node (lf 10182836931262867980292) (lf 109961363914776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 581699) (lf 105012756545548) (lf 581699) (lf 581699)) (node (lf 7584211051) (lf 909820588183715882) (lf 7584211051) (lf 7584211051)) (lf 3195219)) (node (node (lf 88521223348365) (lf 100059182432302) (lf 88521223348365) (lf 88521223348365)) (node (lf 51132458688525) (lf 107756703440952) (lf 51132458688525) (lf 51132458688525)) (node (lf 2039929) (lf 1098999263142838328) (lf 2039929) (lf 2039929)) (lf 3539327)) (node (node (lf 1342130966965346314) (lf 16912449588) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 51133398278219) (lf 12818645080) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 1062960569982451786) (lf 1007727) (lf 1007727)) (lf 927843788759089210))) (node (node (node (lf 13624254603) (lf 963883575726948368) (lf 13624254603) (lf 13624254603)) (node (lf 67624059232307) (lf 981902372551442508) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852597349) (lf 7305712375291212873748) (lf 7852597349) (lf 7852597349)) (lf 3506479)) (node (node (lf 12282175639) (lf 1134992876326207516) (lf 12282175639) (lf 12282175639)) (node (lf 1026930679425286276) (lf 945837291984273428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852679251) (lf 1098976173398360114) (lf 7852679251) (lf 7852679251)) (lf 3293533)) (node (node (lf 221207) (lf 13825065006) (lf 221207) (lf 221207)) (node (lf 15101190345) (lf 909832140706365500) (lf 15101190345) (lf 15101190345)) (node (lf 8389615675) (lf 8117477222917199183932) (lf 8389615675) (lf 8389615675)) (lf 10939662352)) (node (node (lf 11142328850567594852366) (lf 1008906378532192310) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029609626) (lf 666609713215078412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658067577) (lf 927851479636181059))))) (node (node (node (node (node (lf 155653) (lf 119859854393420) (lf 155653) (lf 155653)) (node (lf 63225878454323) (lf 136351656640566) (lf 63225878454323) (lf 63225878454323)) (node (lf 53332555816989) (lf 7748299120674179547148) (lf 53332555816989) (lf 53332555816989)) (lf 8658034753)) (node (node (lf 13624500363) (lf 15033171984) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 1117015860944044108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 893029) (lf 9002812830075578630164) (lf 893029) (lf 893029)) (lf 3408183)) (node (node (lf 14429642887) (lf 85767007666204) (lf 14429642887) (lf 14429642887)) (node (lf 47833655336967) (lf 81370840555540) (lf 47833655336967) (lf 47833655336967)) (node (lf 7718199347) (lf 7305793456577180106802) (lf 7718199347) (lf 7718199347)) (lf 3440993)) (node (node (lf 778255) (lf 16643981358) (lf 778255) (lf 778255)) (node (lf 1835208) (lf 105015977771068) (lf 1835208) (lf 1835208)) (node (lf 16980599003) (lf 990895278289256508) (lf 16980599003) (lf 16980599003)) (lf 107212584779800))) (node (node (node (lf 1597579) (lf 16644333688) (lf 1597579) (lf 1597579)) (node (lf 4094074931) (lf 138546787221568) (lf 4094074931) (lf 4094074931)) (node (lf 139103053766813) (lf 1062926485121597452) (lf 139103053766813) (lf 139103053766813)) (lf 3178765)) (node (node (lf 13892706443) (lf 819738698689445912) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860061) (lf 136354475212896) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642313) (lf 882786897804951572) (lf 66528037642313) (lf 66528037642313)) (lf 3473729)) (node (node (lf 6107389979) (lf 1116978477548437532) (lf 6107389979) (lf 6107389979)) (node (lf 57729259987013) (lf 882810541734133802) (lf 57729259987013) (lf 57729259987013)) (node (lf 13724918087124272316468) (lf 103359999082552) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3342701)) (node (node (lf 6509830173) (lf 102262098051124) (lf 6509830173) (lf 6509830173)) (node (lf 65426915254343) (lf 1098986074036666436) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852675792889672658288700) (lf 945863679793578052) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 107214597963822))) (node (node (node (lf 13221666949) (lf 83567178874896) (lf 13221666949) (lf 13221666949)) (node (lf 31339772796967) (lf 981894675969966152) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 9002893890470824935436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3375389)) (node (node (lf 14161191059) (lf 819738702581776408) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 846753702135431180) (lf 516151) (lf 516151)) (node (lf 68727060930661) (lf 1098976173398310950) (lf 68727060930661) (lf 68727060930661)) (lf 3162443)) (node (node (lf 51131384569877) (lf 9298086840443081441308) (lf 51131384569877) (lf 51131384569877)) (node (lf 120410416439435) (lf 882803389875388466) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986667575) (lf 111056580591672) (lf 7986667575) (lf 7986667575)) (lf 3187075)) (node (node (lf 160535408967684) (lf 123151745384500) (lf 160535408967684) (lf 160535408967684)) (node (lf 48934106505241) (lf 1098989372571549770) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513900345131228) (lf 1062958370959196230) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 138549404860468))) (node (node (node (lf 1646745) (lf 12482723856) (lf 1646745) (lf 1646745)) (node (lf 35737953558553) (lf 8265123239698251857992) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876131) (lf 1062926485121990668) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 702645114753925252) (lf 117657945423896) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1663171) (lf 1098955282677751820) (lf 1663171) (lf 1663171)) (node (lf 16040943823) (lf 7305793452179133595690) (lf 16040943823) (lf 16040943823)) (lf 3178841)) (node (node (lf 121508719730837) (lf 113254932578350) (lf 121508719730837) (lf 121508719730837)) (node (lf 59929625468941) (lf 5906096184) (lf 59929625468941) (lf 59929625468941)) (node (lf 113643749955258445950943288) (lf 7748515319844572790844) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 100066497314832)) (node (node (lf 1548459) (lf 102266795671606) (lf 1548459) (lf 1548459)) (node (lf 104576584825608357357895706) (lf 134148203995224) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 1062970465587003480) (lf 2105595) (lf 2105595)) (lf 10939367488)))) (node (node (node (node (lf 9518817189505810874372) (lf 138549404860492) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 11289920813158069854226) (lf 7896107285733515526202) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 68725987057741) (lf 9002677717688710758412) (lf 68725987057741) (lf 68725987057741)) (lf 17249050873)) (node (node (lf 42333143965709) (lf 981902372551442448) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001260109995) (lf 13825343566) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443613413) (lf 81369766494228) (lf 16443613413) (lf 16443613413)) (lf 3277113)) (node (node (lf 48932092846101) (lf 85769423585308) (lf 48932092846101) (lf 48932092846101)) (node (lf 98531217821732469624815622) (lf 105015306240038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443662515) (lf 8117450195821876772914) (lf 16443662515) (lf 16443662515)) (lf 3539297)) (node (node (lf 1319055) (lf 900819985864507444) (lf 1319055) (lf 1319055)) (node (lf 12470512453668972421186) (lf 891820484734795844) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846250203) (lf 9003002003250161090620) (lf 16846250203) (lf 16846250203)) (lf 1116999920173121560))) (node (node (node (lf 1089541) (lf 1008926176385433690) (lf 1089541) (lf 1089541)) (node (lf 7852171315) (lf 15033172032) (lf 7852171315) (lf 7852171315)) (node (lf 138553297944732) (lf 7453331359479384997900) (lf 138553297944732) (lf 138553297944732)) (lf 3375377)) (node (node (lf 1224996691971784716) (lf 83567984410648) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 68723570810909) (lf 8265123247394833252438) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315742763) (lf 891794097059708948) (lf 7315742763) (lf 7315742763)) (lf 3178821)) (node (node (lf 14698127515) (lf 109961632350236) (lf 14698127515) (lf 14698127515)) (node (lf 13490512069) (lf 945860936517435434) (lf 13490512069) (lf 13490512069)) (node (lf 139104933028069) (lf 1098981670956531768) (lf 139104933028069) (lf 139104933028069)) (lf 3457393)) (node (node (lf 4362346513) (lf 524340) (lf 4362346513) (lf 4362346513)) (node (lf 135804116164807) (lf 108858027212870) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245757) (lf 107759119564868) (lf 139105067245757) (lf 139105067245757)) (lf 100066497314868))) (node (node (node (lf 4765048839) (lf 85765396856848) (lf 4765048839) (lf 4765048839)) (node (lf 65424633258023) (lf 7896134315027861192776) (lf 65424633258023) (lf 65424633258023)) (node (lf 1153045214564941984) (lf 7748542315054057996300) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522845)) (node (node (lf 14161240211) (lf 900803493190172696) (lf 14161240211) (lf 14161240211)) (node (lf 11806208975238779568160) (lf 909804095509356556) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429788193594314408012) (lf 134148203675686) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3293515)) (node (node (lf 85837127663781805736280076) (lf 10469900316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1053955576127045770) (lf 105015306551346) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130743) (lf 1098989367538040888) (lf 16712130743) (lf 16712130743)) (lf 3506557)) (node (node (lf 56628003266567) (lf 113257214492724) (lf 56628003266567) (lf 56628003266567)) (node (lf 66526963769369) (lf 115461539561554) (lf 66526963769369) (lf 66526963769369)) (node (lf 9335178535360133824700) (lf 8707809069770579001418) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 107214598045750))) (node (node (node (lf 2885787659) (lf 109956263641104) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023605) (lf 1008919572671742028) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925315) (lf 1062930883167961108) (lf 1925315) (lf 1925315)) (lf 3195179)) (node (node (lf 85772108734596) (lf 138548666662936) (lf 85772108734596) (lf 85772108734596)) (node (lf 11953832472922519257092) (lf 860290892853379092) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13577380161132323242088) (lf 909820590197129258) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3359067)) (node (node (lf 8117414157133615939732) (lf 12482723886) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13893198023) (lf 12818645048) (lf 13893198023) (lf 13893198023)) (node (lf 140754200477940) (lf 8707746011679214305340) (lf 140754200477940) (lf 140754200477940)) (lf 113260637044752)) (node (node (lf 15906201741) (lf 12214337590) (lf 15906201741) (lf 15906201741)) (node (lf 138003542139083) (lf 1098999263142862940) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 1099008059235991656) (lf 2056439) (lf 2056439)) (lf 1597504)))) (node (node (node (node (lf 1335429) (lf 1117005970372755534) (lf 1335429) (lf 1335429)) (node (lf 837769598262853778) (lf 123157785346106) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12839492374438441861196) (lf 7231925394598193938444) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3187075)) (node (node (lf 9887797112474035109892) (lf 702645108243398680) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9224227824150619963546) (lf 9298140911126400680014) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274567) (lf 1098959680723943444) (lf 7047274567) (lf 7047274567)) (lf 3506491)) (node (node (lf 10330573028833030774806) (lf 9297978754052024352796) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 118210990497927) (lf 12818513958) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846315699) (lf 909824988243640370) (lf 16846315699) (lf 16846315699)) (lf 3178857)) (node (node (lf 1564827) (lf 981884780365135924) (lf 1564827) (lf 1564827)) (node (lf 102158438020456222074355730) (lf 945863680263340100) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2072701) (lf 891820485338775620) (lf 2072701) (lf 2072701)) (lf 927831143905607708))) (node (node (node (lf 172037) (lf 123156241973344) (lf 172037) (lf 172037)) (node (lf 7852204085) (lf 1008923970718318656) (lf 7852204085) (lf 7852204085)) (node (lf 778327) (lf 9002857861673805905932) (lf 778327) (lf 778327)) (lf 3522833)) (node (node (lf 3422724115) (lf 83570400329752) (lf 3422724115) (lf 3422724115)) (node (lf 12685107357) (lf 860268902083624972) (lf 12685107357) (lf 12685107357)) (node (lf 15906726091) (lf 81370840498196) (lf 15906726091) (lf 15906726091)) (lf 3293509)) (node (node (lf 14698111115) (lf 963856087936237596) (lf 14698111115) (lf 14698111115)) (node (lf 50033081294923) (lf 105014769811498) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355885498596) (lf 107758045659192) (lf 136355885498596) (lf 136355885498596)) (lf 3178869)) (node (node (lf 15100813469) (lf 136347495432244) (lf 15100813469) (lf 15100813469)) (node (lf 999917328870719638) (lf 1098987168514957382) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224719069) (lf 8707854102468317904964) (lf 141304224719069) (lf 141304224719069)) (lf 1335348))) (node (node (node (lf 13355835527) (lf 376848) (lf 13355835527) (lf 13355835527)) (node (lf 135801968418967) (lf 117661166649416) (lf 135801968418967) (lf 135801968418967)) (node (lf 876647) (lf 8707773006888699510796) (lf 876647) (lf 876647)) (lf 3473695)) (node (node (lf 83417800140907063963435012) (lf 1008889885857677336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11806492703664705568800) (lf 105012756414476) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16980484325) (lf 7231925411090868355114) (lf 16980484325) (lf 16980484325)) (lf 3490127)) (node (node (lf 103914386186381) (lf 8265105201110486532124) (lf 103914386186381) (lf 103914386186381)) (node (lf 59928551710789) (lf 1098983324385181746) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781943) (lf 129749620555832) (lf 16577781943) (lf 16577781943)) (lf 3441023)) (node (node (lf 32438747488267) (lf 15033172020) (lf 32438747488267) (lf 32438747488267)) (node (lf 12691900407449987498008) (lf 1098993765584724050) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1056879) (lf 1098989367538155594) (lf 1056879) (lf 1056879)) (lf 1116992774085738550))) (node (node (node (lf 9597722763) (lf 622608) (lf 9597722763) (lf 9597722763)) (node (lf 11511308769138242387992) (lf 917580) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 8929278100447367282850) (lf 801722101290909716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326251)) (node (node (lf 5838921751) (lf 85765397004316) (lf 5838921751) (lf 5838921751)) (node (lf 125357748953282) (lf 909832138022010900) (lf 125357748953282) (lf 125357748953282)) (node (lf 1657395039200723048) (lf 990889780730855474) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3178845)) (node (node (lf 270363) (lf 927851479636181038) (lf 270363) (lf 270363)) (node (lf 13893165199) (lf 882810542942093372) (lf 13893165199) (lf 13893165199)) (node (lf 17181909236) (lf 891816087292264508) (lf 17181909236) (lf 17181909236)) (lf 119859854393360)) (node (node (lf 15906349197) (lf 1135007169977516086) (lf 15906349197) (lf 15906349197)) (node (lf 9224371956933029675210) (lf 134148204068959) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2023615) (lf 136350381572160)))) (node (node (node (node (lf 1335431) (lf 15033172035) (lf 1335431) (lf 1335431)) (node (lf 8929061901273685835922) (lf 13422362688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492372788972978204) (lf 909804095509299212) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3318163)) (node (node (lf 85771370446980) (lf 83566373748760) (lf 85771370446980) (lf 85771370446980)) (node (lf 35738222026781) (lf 136353804124246) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 9002857866071852417044) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 1269787) (lf 9297996768450533867548) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 134153237332006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727597867061) (lf 882808885621522488) (lf 68727597867061) (lf 68727597867061)) (lf 3178861)) (node (node (lf 8191210140627507527822) (lf 1135007169977434164) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1089988771729391762) (lf 107764958167108) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329235005) (lf 8117477227315245695044) (lf 68727329235005) (lf 68727329235005)) (lf 1008895937198424092))) (node (node (node (lf 1220741) (lf 138549404860528) (lf 1220741) (lf 1220741)) (node (lf 64325524299797) (lf 1135043453861691456) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827031) (lf 882782498684698636) (lf 1827031) (lf 1827031)) (lf 3326229)) (node (node (lf 82814444134824463330082835) (lf 819738699360550936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138551150198940) (lf 765688908842614796) (lf 138551150198940) (lf 138551150198940)) (node (lf 15772246187) (lf 1098959680724336660) (lf 15772246187) (lf 15772246187)) (lf 3227975)) (node (node (lf 33537051025429) (lf 7896134290838605381660) (lf 33537051025429) (lf 33537051025429)) (node (lf 99740291179273090748661770) (lf 105015306289202) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147507) (lf 1098986069003108408) (lf 8121147507) (lf 8121147507)) (lf 3424633)) (node (node (lf 1466531) (lf 109958679560244) (lf 1466531) (lf 1466531)) (node (lf 53332287348809) (lf 111063493050442) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664527069) (lf 909835982286176326) (lf 139104664527069) (lf 139104664527069)) (lf 117660831105076))) (node (node (node (lf 1646727) (lf 109955995041808) (lf 1646727) (lf 1646727)) (node (lf 135252682399894) (lf 136352864600136) (lf 135252682399894) (lf 135252682399894)) (node (lf 1892581) (lf 76972793987084) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 10182836931263069331460) (lf 10201169944) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 614467) (lf 76972794044428) (lf 614467) (lf 614467)) (node (lf 7584211047) (lf 93464394399786) (lf 7584211047) (lf 7584211047)) (lf 3227987)) (node (node (lf 121506840682645) (lf 102258474123310) (lf 121506840682645) (lf 121506840682645)) (node (lf 59928551710733) (lf 107764957872184) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528306077785) (lf 129749620686904) (lf 66528306077785) (lf 66528306077785)) (lf 136350381572163)) (node (node (lf 12550758539) (lf 1135024762163740724) (lf 12550758539) (lf 12550758539)) (node (lf 67626206978131) (lf 6980100184) (lf 67626206978131) (lf 67626206978131)) (node (lf 1007711) (lf 9003074068540780544074) (lf 1007711) (lf 1007711)) (lf 13087752250))) (node (node (node (lf 11476787339) (lf 981897974504865808) (lf 11476787339) (lf 11476787339)) (node (lf 33539064422427) (lf 1008923970718318668) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047258181) (lf 7748434233061047418900) (lf 7047258181) (lf 7047258181)) (lf 3162419)) (node (node (lf 14429659287) (lf 819740897712701468) (lf 14429659287) (lf 14429659287)) (node (lf 125357547602052) (lf 105013293285396) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852679219) (lf 7231970451485188653106) (lf 7852679219) (lf 7852679219)) (lf 3342685)) (node (node (lf 221199) (lf 14362001454) (lf 221199) (lf 221199)) (node (lf 15034073288) (lf 909830485197799484) (lf 15034073288) (lf 15034073288)) (node (lf 8255332411) (lf 909830485801779260) (lf 8255332411) (lf 8255332411)) (lf 138549404860432)) (node (node (lf 11142328850567594819598) (lf 117659958689846) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956382669815962) (lf 666609714423037964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067569) (lf 13423370312))))) (node (node (node (node (node (lf 90119) (lf 123156241842252) (lf 90119) (lf 90119)) (node (lf 63225878470707) (lf 900822184887844922) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725718605901) (lf 666609716570521612) (lf 68725718605901) (lf 68725718605901)) (lf 8657969249)) (node (node (lf 7453250302387237781643) (lf 917520) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916399648923) (lf 1135030259721961548) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564549) (lf 846758097833099284) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 14429905047) (lf 927827290380206108) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768226848834) (lf 1062954525352886292) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577896691) (lf 7453367409167124955186) (lf 16577896691) (lf 16577896691)) (lf 3473761)) (node (node (lf 86441664369572614215221262) (lf 16912449582) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 63228026216531) (lf 103361073111100) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980598971) (lf 103361073053756) (lf 16980598971) (lf 16980598971)) (lf 13087473688))) (node (node (node (lf 1335443) (lf 16644595832) (lf 1335443) (lf 1335443)) (node (lf 33538661834773) (lf 13825065024) (lf 33538661834773) (lf 33538661834773)) (node (lf 139103322218653) (lf 1098955282677432332) (lf 139103322218653) (lf 139103322218653)) (lf 3244301)) (node (node (lf 13892706439) (lf 837753097467363352) (lf 13892706439) (lf 13892706439)) (node (lf 35738221977629) (lf 138553498501216) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282196222757368004680) (lf 8707745989688981749780) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506497)) (node (node (lf 10537361555) (lf 1134992876326354972) (lf 10537361555) (lf 10537361555)) (node (lf 57730333745223) (lf 882798991828877354) (lf 57730333745223) (lf 57730333745223)) (node (lf 13724936101522781798452) (lf 990895278289027128) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3285391)) (node (node (lf 2214797329) (lf 1135009369000722484) (lf 2214797329) (lf 2214797329)) (node (lf 48934106488855) (lf 1098986069003329604) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792889672121417788) (lf 945863680867319876) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1335342))) (node (node (node (lf 1105927) (lf 10200743952) (lf 1105927) (lf 1105927)) (node (lf 31339772698647) (lf 1008916274136842312) (lf 31339772698647) (lf 31339772698647)) (node (lf 12987084341976450662432) (lf 7453376395475658784780) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3391773)) (node (node (lf 12013723795) (lf 9150404799263056248856) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 882810539720867852) (lf 516143) (lf 516143)) (node (lf 62129722662989) (lf 103358120001574) (lf 62129722662989) (lf 62129722662989)) (lf 3195211)) (node (node (lf 51131384569869) (lf 117658213859356) (lf 51131384569869) (lf 51131384569869)) (node (lf 129206509461643) (lf 1004410480989077554) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712130803) (lf 990902974870536248) (lf 16712130803) (lf 16712130803)) (lf 3219847)) (node (node (lf 160535408967684) (lf 7516815412) (lf 160535408967684) (lf 160535408967684)) (node (lf 66526426882073) (lf 1098989367538212938) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445872513900345131196) (lf 9003074066341757288518) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 138551552344116))) (node (node (node (lf 109961364422788) (lf 1008908577555300368) (lf 109961364422788) (lf 109961364422788)) (node (lf 66524816023607) (lf 13825065036) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925351) (lf 1098955282677825548) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 85772108734610) (lf 123155503644696) (lf 85772108734610) (lf 85772108734610)) (node (lf 1728707) (lf 105013292875796) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 7453367404769078444074) (lf 16040911055) (lf 16040911055)) (lf 3277145)) (node (node (lf 121508719730829) (lf 426030) (lf 121508719730829) (lf 121508719730829)) (node (lf 1695823) (lf 12818513976) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445950812216) (lf 882808886963765308) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 102265520603152)) (node (node (lf 1400973) (lf 8043618185729653817398) (lf 1400973) (lf 1400973)) (node (lf 121510733439179) (lf 120959097700444) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 129749620686936) (lf 2105591) (lf 2105591)) (lf 13086851136)))) (node (node (node (node (lf 1106053) (lf 13826023502) (lf 1106053) (lf 1106053)) (node (lf 11289920815357093109778) (lf 9298059835337991585850) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 53332555702301) (lf 6567806579146423091212) (lf 53332555702301) (lf 53332555702301)) (lf 17249050849)) (node (node (lf 9887580933094851559428) (lf 1008923970718318608) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7010609527555859234970) (lf 136353267253326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676933) (lf 990873288056438804) (lf 15906676933) (lf 15906676933)) (lf 3359035)) (node (node (lf 10330428900450345598996) (lf 1134992876326256668) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 98531217821735768159698950) (lf 12818251814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880275) (lf 882803390479368242) (lf 16577880275) (lf 16577880275)) (lf 3162467)) (node (node (lf 1564833) (lf 100060658843700) (lf 1564833) (lf 1564833)) (node (lf 12470404365078690807826) (lf 909834889686761540) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846250171) (lf 1098981670956892220) (lf 16846250171) (lf 16846250171)) (lf 89620667072540))) (node (node (node (lf 1409392645) (lf 119857707090010) (lf 1409392645) (lf 1409392645)) (node (lf 64324987412501) (lf 917568) (lf 64324987412501) (lf 64324987412501)) (node (lf 138553499295900) (lf 7748479264659274694668) (lf 138553499295900) (lf 138553499295900)) (lf 3440913)) (node (node (lf 149535729000462) (lf 10200973336) (lf 149535729000462) (lf 149535729000462)) (node (lf 11658900736126696767516) (lf 1008923971792142422) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7181262891) (lf 909808494495481876) (lf 7181262891) (lf 7181262891)) (lf 3195205)) (node (node (lf 12550627475) (lf 7896107269240841109532) (lf 12550627475) (lf 12550627475)) (node (lf 1646791) (lf 105014769680426) (lf 1646791) (lf 1646791)) (node (lf 1135043461982863588) (lf 891820483057057848) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3482023)) (node (node (lf 6509830161) (lf 119852807749684) (lf 6509830161) (lf 6509830161)) (node (lf 118211661586583) (lf 990900776048754758) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067180253) (lf 1062957271447437380) (lf 139105067180253) (lf 139105067180253)) (lf 102265520603188))) (node (node (node (lf 1171591) (lf 85766202163216) (lf 1171591) (lf 1171591)) (node (lf 65424633159703) (lf 8043708267617806041160) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 909804096448970764) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 14161436819) (lf 83567984508952) (lf 14161436819) (lf 14161436819)) (node (lf 11806492703664705601592) (lf 909832137485139980) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429788191944845590604) (lf 107759119400998) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3342667)) (node (node (lf 85837127663781805736230924) (lf 136349911810076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1053962173196812426) (lf 97862910935090) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880279) (lf 115454627168312) (lf 16577880279) (lf 16577880279)) (lf 3539325)) (node (node (lf 1324114368627269638) (lf 1135020364117164084) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 66526426767385) (lf 115455701016658) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445872510601273245884) (lf 990902974870650954) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 13087719478))) (node (node (node (lf 5033271307) (lf 927851479636181008) (lf 5033271307) (lf 5033271307)) (node (lf 66524279119897) (lf 14362001484) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925283) (lf 1098959680723795988) (lf 1925283) (lf 1925283)) (lf 3244331)) (node (node (lf 1237015) (lf 9150593950447406153752) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 882810540257738772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13577380161132323242088) (lf 846774590507515954) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3391835)) (node (node (lf 8117414157133615939724) (lf 524334) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16040714443) (lf 6980100152) (lf 16040714443) (lf 16040714443)) (node (lf 140754200477940) (lf 9002893916859104002108) (lf 140754200477940) (lf 140754200477940)) (lf 1335312)) (node (node (lf 1548429) (lf 1008906378532094006) (lf 1548429) (lf 1548429)) (node (lf 121510733373595) (lf 129755190755432) (lf 121510733373595) (lf 121510733373595)) (lf 2056431) (lf 119857706909760)))) (node (node (node (node (lf 1597573) (lf 1135020366734786638) (lf 1597573) (lf 1597573)) (node (lf 1089973376620322978) (lf 12483166266) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12839366271999406604316) (lf 9002812825677532119052) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3219847)) (node (node (lf 9887797112474236461060) (lf 702645109048705048) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 9224227823600260169882) (lf 119861129461846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 7231970434992514236436) (lf 7047274535) (lf 7047274535)) (lf 3178813)) (node (node (lf 10268893333) (lf 837755296893321244) (lf 10268893333) (lf 10268893333)) (node (lf 127008023109831) (lf 6376063014) (lf 127008023109831) (lf 127008023109831)) (node (lf 16309182643) (lf 9002956961756329164850) (lf 16309182643) (lf 16309182643)) (lf 3211625)) (node (node (lf 1237135) (lf 1008906378532012084) (lf 1237135) (lf 1237135)) (node (lf 120410953375891) (lf 107758515585092) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727732019293) (lf 8707755023276515573828) (lf 68727732019293) (lf 68727732019293)) (lf 10940022812))) (node (node (node (lf 4630683653) (lf 1135030262339436640) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864341) (lf 1117012562409111616) (lf 64325255864341) (lf 64325255864341)) (node (lf 778319) (lf 7305793435686459179020) (lf 778319) (lf 778319)) (lf 3424531)) (node (node (lf 5570207763) (lf 1116976278525083672) (lf 5570207763) (lf 5570207763)) (node (lf 16980091067) (lf 666609717040283660) (lf 16980091067) (lf 16980091067)) (node (lf 15906726059) (lf 1062930883168370708) (lf 15906726059) (lf 15906726059)) (lf 3342661)) (node (node (lf 14698373275) (lf 1008892084881031196) (lf 14698373275) (lf 14698373275)) (node (lf 58829979623499) (lf 93465468461098) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554908754148) (lf 990899676335603768) (lf 138554908754148) (lf 138554908754148)) (lf 3277173)) (node (node (lf 15100813465) (lf 109956263641140) (lf 15100813465) (lf 15100813465)) (node (lf 1108007568553951382) (lf 111063492919370) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719037) (lf 1062957271447568452) (lf 141304224719037) (lf 141304224719037)) (lf 548916))) (node (node (node (lf 13355901063) (lf 100059182432272) (lf 13355901063) (lf 13355901063)) (node (lf 104465887019158) (lf 119860189937736) (lf 104465887019158) (lf 104465887019158)) (node (lf 942183) (lf 9002920912068589207564) (lf 942183) (lf 942183)) (lf 3490079)) (node (node (lf 10182836931263069331474) (lf 83570400428056) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1597507) (lf 76972190007308) (lf 1597507) (lf 1597507)) (node (lf 138554371817700) (lf 846770192461004842) (lf 138554371817700) (lf 138554371817700)) (lf 3539279)) (node (node (lf 121506572230797) (lf 1008892085954936860) (lf 121506572230797) (lf 121506572230797)) (node (lf 42336231399437) (lf 105015977410616) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577650871) (lf 134148203937848) (lf 16577650871) (lf 16577650871)) (lf 3473791)) (node (node (lf 58827831894059) (lf 917556) (lf 58827831894059) (lf 58827831894059)) (node (lf 12691900403601495359512) (lf 120959097602136) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1056863) (lf 990902975675990090) (lf 1056863) (lf 1056863)) (lf 1116999922186387510))) (node (node (node (lf 10403029131) (lf 123151745384464) (lf 10403029131) (lf 10403029131)) (node (lf 1531963) (lf 16643981388) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 6936777493816350752788) (lf 1876069) (lf 1876069)) (lf 3359023)) (node (node (lf 10268893331) (lf 900805692213280796) (lf 10268893331) (lf 10268893331)) (node (lf 109964384813188) (lf 909808494965243924) (lf 109964384813188) (lf 109964384813188)) (node (lf 1657395039200706664) (lf 97863514652722) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3244381)) (node (node (lf 270351) (lf 13422362670) (lf 270351) (lf 270351)) (node (lf 16040714383) (lf 882808887433527356) (lf 16040714383) (lf 16040714383)) (node (lf 2056315) (lf 7748542341442337062972) (lf 2056315) (lf 2056315)) (lf 123156241842192)) (node (node (lf 129754989936780) (lf 109963377180726) (lf 129754989936780) (lf 129754989936780)) (node (lf 8191345281055680184474) (lf 1099008064269221996) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1958079) (lf 136352529055808)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (node (lf 3825639475) (lf 1135017065582231616) (lf 3825639475) (lf 3825639475)) (node (lf 12839492374438441746460) (lf 76971719983116) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 3326211)) (node (node (lf 3154255887) (lf 83567179055128) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311931) (lf 123159932829786) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 7305793440084505690132) (lf 16040911047) (lf 16040911047)) (lf 3375425)) (node (node (lf 3959660571) (lf 900805692213428252) (lf 3959660571) (lf 3959660571)) (node (lf 8486466154191170060422) (lf 134148203995174) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528306044981) (lf 891816085010481208) (lf 66528306044981) (lf 66528306044981)) (lf 3195245)) (node (node (lf 2214830105) (lf 102258876825652) (lf 2214830105) (lf 2214830105)) (node (lf 1089990970752647314) (lf 107759119622212) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68726792364093) (lf 909834883848290372) (lf 68726792364093) (lf 68726792364093)) (lf 89620667564060))) (node (node (node (lf 1613957) (lf 1135043456478969976) (lf 1613957) (lf 1613957)) (node (lf 7852171285) (lf 927851479636213832) (lf 7852171285) (lf 7852171285)) (node (lf 1827023) (lf 8117450174931155845132) (lf 1827023) (lf 1827023)) (lf 3424537)) (node (node (lf 10134659219) (lf 7379517368183718068248) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 860285394758287372) (lf 1564735) (lf 1564735)) (node (lf 9224444023324234301610) (lf 9003074038853966594068) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260743)) (node (node (lf 18143888187405) (lf 8043708243428550230044) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233316286277107722) (lf 860290894866645042) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8121147479) (lf 108857557303352) (lf 8121147479) (lf 8121147479)) (lf 3449251)) (node (node (lf 19596214276) (lf 1135017065582231604) (lf 19596214276) (lf 19596214276)) (node (lf 66526963769431) (lf 111057654505546) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664527037) (lf 8707773038774536716358) (lf 139104664527037) (lf 139104664527037)) (lf 119859854393396))) (node (node (node (lf 1253509) (lf 426000) (lf 1253509) (lf 1253509)) (node (lf 35737953558581) (lf 138551887888456) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 1062926485121859596) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 86321931657363) (lf 1008889885857775640) (lf 86321931657363) (lf 86321931657363)) (node (lf 680003) (lf 1062954524816015372) (lf 680003) (lf 680003)) (node (lf 7584211023) (lf 93465468141610) (lf 7584211023) (lf 7584211023)) (lf 3277139)) (node (node (lf 121506840682637) (lf 4295393326) (lf 121506840682637) (lf 121506840682637)) (node (lf 59929625468997) (lf 107758515421240) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528306077753) (lf 1099008059235991608) (lf 66528306077753) (lf 66528306077753)) (lf 89620398407696)) (node (node (lf 15772115115) (lf 123152819290164) (lf 15772115115) (lf 15772115115)) (node (lf 67626206978123) (lf 129755190755416) (lf 67626206978123) (lf 67626206978123)) (node (lf 974959) (lf 115455700959314) (lf 974959) (lf 974959)) (lf 102265521045562))) (node (node (node (lf 13624270987) (lf 113257214492688) (lf 13624270987) (lf 13624270987)) (node (lf 32439015923739) (lf 117655261069388) (lf 32439015923739) (lf 32439015923739)) (node (lf 860261) (lf 801722103438393364) (lf 860261) (lf 860261)) (lf 3227955)) (node (node (lf 12282159251) (lf 837755296490618908) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 81370236518420) (lf 1630279) (lf 1630279)) (node (lf 7986896979) (lf 846774592386596914) (lf 7986896979) (lf 7986896979)) (lf 3318163)) (node (node (lf 778267) (lf 14630469678) (lf 778267) (lf 778267)) (node (lf 1687752) (lf 105015977639996) (lf 1687752) (lf 1687752)) (node (lf 8255135803) (lf 8707773033276978577468) (lf 8255135803) (lf 8255135803)) (lf 138551552344080)) (node (node (lf 1466419) (lf 119858981978166) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 7231790286609372577804) (lf 1810525) (lf 1810525)) (lf 8658067553) (lf 1008916278633300040))))))
set_option maxRecDepth 524288 in
private def p23110 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd2a73cc69f1cef1d4c33b4e758e06191e3a586469ce7160c2c084749ce301ec1a64e6f82fa02b2736c585084a172a735c12107c939a627084f49ccf01ec1a74e65884a0aec2e64e63886206c472384451cb71a9c384c70b0e11391e0d882d49c8715fc092828285f3011417c4e418a2e033c10c41738a0e11d42a4853482e305c40c481728c2b116c30a84ce838b11fc0e24e2f893a01341864ccb80760272023c0471aa502061ab80808e431ab4178457586ce0dfa2b8c5750bce15c236fc6670cbd18762cc8365099d186670d86ac808f18646aa87211c8e355c23b81f11a4a3974331861d0d6a011c040c1f3183d011e02386191aaa123c69a82d90e4211dc1ab8d4505e20c84192837f06da34fa023c6191aaa11dc023848f1a6a020417586b50c3a198c39081c28c73166c26746198982011c72384930662390230ac71d0e8a1c3a023ce471aae11dc232846308be011c71786391a6a123c01f8d550056396c64680351cc6332c24b8e430cb6198430a86190e1e1b7c16e84ab08b51b7e36f8d449cc713ec27e8d4f019e33ca36fc6df069d396e023846508c6391c6ab8e2f0c7234d401f802b016611dc22f80c319e613f40e0865b0c2a19f410782771cb6078c66e4e5b9c8e355c023846508c638bc31c8d35007e00ac0618cf309fa11dc2478d550382196c30a80c51a9e1c3c16f84ad08b6125c6654e538062071a265c4ab099538be2328463047e08b46468cf3007a030c01546399cb6391c6ab846308be398c32d86150db218e401d803d183e32341ab83611a8a3544717834e8c73398c331861d0d6a198430c863900720b64023847708ca118c01580b31ca6323417880d90642042c0334e538166198c30e86b50cb6185436c82d91c8e355c23b80c3018a33cc6a784fd07220bc41d08e529cc700e423b81c49cb700e416c8e471aae11dc72d803d191a08fc71b8e618d6a187472fc6630389396e01c80471c8e355c23b846508c600ac72a86b50c3a198c0e2823f045a396c6464e5d8476071a72dc0c319e5395616c82f29ca7118c22e8321064a0c7c69f42f78366046a023c0470062307c17b81ef1a491c8624780391a690bde0238e471aae11dc01c823b1a6a123c6aa82f703811ae617784cf0d62199e39d8720808f390c00d804700a634fc7298d35091e355432d86150e1e199c665849505b6391c6ab847708ca11840e882430d7233742568e5508b5394e331861d0d6a0b6c23b832505e11ae60298d3f092a196c30a80470cc6187435a86b905b611dc17b8d55091e07b469a8c1f064a0c2c177836706ae13446a242f7801e391c23184c10926394c19082f69cb308ec72bc59b0a4d395627e821919e5394e32d86150d72014c69f849505b6011c185836706620dfa723c4911a6a00e42468d5508ee391c0e1408186420202728c6b50c3a393e33181c29c9b058c724c0410139391e331861d0d6a124469a803905b211dc7238d4506aa0bca723c4911a6a00e416c8d5308ee118c22e82f106420c9469f836d00a60c7236fc6df0e6e38bc29385991aa1390e23b81c28d8b155c083825a810302046a28e470d6a187433184771c8502066a98e4d1c921ad430e86630d5a185436282d908ee11740348025003200445b38b6b064a34fc18e831f06ce029419e84af095633746aa8081091a355c03380fd038a067411f8119191939365b38b6b006600dc60f8c8d1c7701dc71d4e4b8d8a185432d81c29c930b6423b82f29c8f0b6423b807b183e00cc1794e458d8a1d143564e4380f6307c01981c29c83009400882f69c7f1b143a2865a9c7b122c0e14e3b8032004403a8e3900cd0bae16c82ea9c73046408b819c9c6f121c01b82f29c6b02dc06d4e33891208fc0e34e318aae041c1db4e2f87b20f9c6a78e2d85be13ec05b83929c57198439386389c531b143a286249c4f010c17c4e2381e614fc08a85690e831904385874081db16141fc40e781da004c07344d185ca388a266c4d108a21332712c4ab06b2133a711c4bd010a0d32703c58f0521173e06080bf033917362e685e50b9d37f60de8dfc8d831bfc360466b9c0e19aa710c5e309ea1d4470fc7530e5138763a286c49c37185435c4e198e8a19aa70bc09d1c2b00840754e0b895a382a709c0fd0339339e25684ab19cd384630c86de8e2f129c30bc6170e2d1a0630c86808d77185c35d4e0f85c20bda706c6c90e761b7217dc2e105f50bf617082fc9c171c742674e09867a1b343394e078e8a1c72702c2e109220bf2701c0c301d51b3630e86cc8cff1d14333466f8cfe1cec3374e018e0e37fe3978630820b0404082802a93e7040c07f802a91b303e407b802a918f161409683f88c47027c05742d385820b4a310c4e10c0e10cc04f81af088a1c0438386230c421bb4318872d07ca02b41ae84f28a73030c10c45338a72118429948bd918e236413782631179236646389f304c22362463c26d04be09ac4634dfd8186143410c4dfb831606440b74df99bf234dc1ab8d469bf30d6c1b08d309bef37dc6a583631a6137de1ae83571a7537d61b18d629b0706340c9816e9ab708ec6ad4d819b0237d411a821f1a0536061188df6900b0b9c17282e11ade36046c18d8d06a60f6c4024df59bea37de11d822519f537d6677822d1a5937ce02182fc9be3010407542ed85b20bb26f7c1b105a1) (q (ReplayFast.packedGroup 6 0x39dc3164eff8afe0cd41f24efd93e6097277dc0a306d53be62c883fc9da3137c7684ef7813e3bd61698ed901593bce76e8ecd09e53b8626485fd082604842bc83350b4e3b841f24ef18dda1912328c6470ca139fe0a68e7f01593bbe09283e49ddb03ec12e4e6f9cde0532775c48f05e93ba630082d29dcf04b41fd4ee589be0da2771c57907c93b8634e874c9dbf3b04375c6df099d18f631e86ea8de71cc427a4643826e16441fd44f78c861bca278c4f70baa13c276ec1a31db718241694ed98c661a9a76bc60b05a53b5630582d31da7396c2224ed181420da2767c72d09e939d60a68e7508893b3635487329d973b1c22346418c821a9a764c4451d8f1c243984e9b8c6a02ba745c6d10c593a0e057863509e939fe6ff86489cd7384435943e38af20f8a731c6311d85397635a86549cb319d432b4e33809e01440ce4e238c361952704c1870e2137be05684f30c6b18d43994db586220ee2628c0a1015d1d6e067851704351d66007801b01d51c8624387208eaf123473f46b985b21ae2310c4010c411d561e38e228ea7122472c461d890218723a8c2c11cc51d2e1ae8db48e930d8c74d474780e638223a2c2c718a11cfe1608e8a85e70b64179473b895e3a0a397c4331cd51c2e01a8e328dff122472e42d585820b520fdc2c703f50d0616e83408de306b4311444588621112183c2db060d0c3616d830c84a70b1412941fd858e07f219ec2dd06791aae1608dee85a30b0416842cf85820b3a166c2c105990bbe16c82ee87230b7c1c8430985b60c22185c2db06150c3e16d830e871b0b7c1c6439585be0e521c7c2df071d0f9621983e486d310dc1b4464f8d56193a354c6ab0d51190e35586428c6b1aac31a41878e16061a325c70b0c951b5638586d48d3b1c2c37846338e1618ca320c70b0c81003634e800c8ccb1a74332462b8d3a18aa30dc6ff0c351bee37f86fa8dd31bfc37446298dfe18a2396c72f0e5919e63978678817b1cfc05e46838e7e1a0a39bc74b0e911bbe3a586ee8d231d2c34846598ea6196230fc7530c3d1bb63a986ec8dc71d4c37146d18ea61b42347c7530d1d1c9e39387368df31c9c37c46e78e4e1b9a34dc7270d351a36393868c8def1cec37b46c98e761b2234cc73b0d31189e39d86268d171d1c345445b8e8a116a309c7450c251b663a286d88bc71d5c2f147138eb6178a388c7590bc51c3e3aa85e28cb31d442f1445b8e1e116a32bc71308b51956388845a830f195c0c346538caa061a327c659030d18de32981868c3f193c0c340bd8c6e02f2006c61f0019186e30d800c8c27184c0064ec589023972141c2c305050a16161828487c710cc1f143ab886a0eaa1b5c43706d50cee16e833a867f0b7419f433985ba0ce21c9c2df0725110e21884429d6b10ec75a4ead85923ab2076c43b01d93a8e21c8ea29be70b846f94e9d887a3a72631c2c918c53a861738ea09d8706bc7444e478c16391a74cc4af1d3139ee1728e7a9ccf0b947334e3785b238da760c4851ca5390e1618e429ce30b947384e2f85b638ba17cc2e105f1389e1708e269c0f0b2470348c7884a231a1bcc43f06f10fd621d83f485eb0b8417a435185ca0d421a5c2e506950d2617283488a7306f429c42598596096212ec2cb04b90e661738398852f0b2414b429185920a42147c2c9051d08560de8214843306f410c439b85ce0e6a18fc2e3063d0eee21e83ba877310f41dc43b7887a0eda12bc2cb04ad096e165825a843b06f410e4217837a085a10dc1bd0435078e0dd81e2863b0b8c18e431b85c60c6a1a6c2e506990d3e172834e873f0b9c1cf43b3887a0eca1dac43d0769113621c844c87fb10ec1fe43f988760fe21fbc43b07ed0fee21d83fa9c6310f47184e41837a3902362c2cb0d893afe0228e049d7b059407347058e0a18fe39f863e8ca319440c34ebb806e0bc2749c0db1d260bc275cc4690a611a1e39f86869d6f04ac0b447398c761ce275ac13501d90bc616c82f09d670b2c2a680fb04b53ac62c284250b910e76173839c9d4f03f47534eaf83460a7408f814a8c9b0694386814b0d561932756c5870521111e21884469d570b2c07d82568e7b1cfc39e4c5786aa0d8c62b439d8a2e0e72754c129013205a2753c43d0aa60c4c1dc439d819e0e72752c439036e183c226429385920a4a751c1b7089919d634e86749d4303141cf4e1f85ce03141ce4c638b0e0a4a30ac4ad0c293156173839c8cef387c33b4c51813e07f214ac2c90529310e1648587052930fe095816e9873109c1c249b588fa129a1ebc3a307ad266e03681da916f22dc4cd8c3f06aa318a4cdc8b713360d4c621499b86b222de62a8c5106be30e2452c8bd114a22dc4c58271133522de13282691369229645e88b7114a099c4544e9f8bda17942b94e9d81fa0eda704c2dd095e382474c4db586b60d5c6da4e9b80660bca74cc07303b50bce24182f28d6b1bfc35a4e97816e00d411f8e331c56036231dc6ff0c753a562e085329d271adc31ec69d0c793a4623384690b253a3e0d7809f0c631c1c3978631015d3a3627082c7013e07ea395c7490e961caa745c60105a13a262188607088918e624086389d0f386432d4e859ce618342fc4e8380e6076233ec7450cf93a0624484851b7539fe23a852b09ad094616282509cfb0f0446e4e478582391a73dc12d0252) (ReplayFast.packedGroup 6 0x2dc28682f101b20874190810b1673004c00d8066965b00e40e286630c762f140f38ff505920b2c5968b3917ef02dc28680db17ee08725e2c039038a198c31d8bc5209602cc06d8bf7827240025e2c6630c762b9c24b82c9059602dc06d8139200613e42868bc497a72e3c01c8ae7092e3fd416482cb047e085410b80b3004213e4235850d03c62b8c59c8bd303862f1616c865b0db2116c1c984ad095e0f645fb901b17892e3e0ff82c905962e3c7bc9033047e2bba5c7cff517260b7c5638ae7092e0b2416582151ef2085c059802115de13e4235803503c60714592865b0db2116c1c984ad095e0f645d0901b171d12de16484b7206141561ed833ea0a7158c2535051957640a4567504f8a16315236fc59f0dbd413613c8b24a0970b241658ff5043a14345e9504982c6027272cc4af1cb23a625cec47f09162e7231bc6870c6d411e23384d6a0831234820504585920b2c061821c8e831d0408946779fa619dc3a25043896a39c2820c52f08d6135a81fc48d0b7a14ba4dac039136a071a81ec55b114a2d7281dc00f003603a281cc5bf0a6d26d632e8617136940de01d807b206b059c04e503385920b2c5d28fed168540c603c81e2a05f00e47a881c2a05b1ad4178502b8cca070a814c2c9204f12f404281e2a04b12b422d5023895e0cf2810c4670699407e23f8f290389407621b80a3030d2f6e1d1830696e72dcc80e8be30abe2f6a80ec5630ac22fca5b9cb6716da15745b9501b896a399a36fc485038e1b7c712501980ce405e00c809c9cc3398472a50159eaa052a809c06f0cc618a404a5011892a0c1a807c039201b11fc805c32905e140261f38e66a00f014c18f500580e612bc19f5003843a4006009802101393ffe2488ffd86620bd27fdc55d0a4937ce2488df29ff3014c0334ff78c6602ba7fac2c905963fce067851704393fc625a84d68cdf000c00281db0cde083a7f7c26704ca036439c85249fdb143410b49a7853a269a7f5c06d01292c562ca8536961f09e4586c4ad13352b9e5738b0d162a087c58746278c4e197a7f4c1631be13f9e2de85329fcb142c2de853691ff240447f829f121d3f8e2ae89d89fc3170c15e4fdf89220bd27eec03501b23e9e71581c6936b0c9424a89b4963300e47d34b15962a2c3c7eb89d90ac62c627edc0c501d1263608680d891572634455826513513f5e2f585f50ae52c762f585f50add2b9e16482cb042e08547bc850d01662b9c58e823f006a12240e386630cc218ec39380d91fae042c2ad88a5161d3f660e385250e4e19827ebc2c90596085c27c850d0a4a2c727eac50b1d413f4e27084f28e7f0aa439f4fd1858615ec32c4fcf9f9e26a414f89a09f9f0a8c1548a069f9b182477ac1ad1de93f2e01c8e5105d53cb628a8f2c9f9300d40df4fc7811a06840a64fc5836e03f422685e707713f0e25b84d69e63028c7984fc186c6328a7dfc17d015d3ef619489b49f7704dc2c883f89f7318442b74fb78c223eba7daced905a93ece08f857b05053ec615b8c429f5f06d42264fad835e3d4a7d5c1af088d094e2a280f504a53ea633286569f4f122c1784fa589be13ca7d1c26901e215041294fa19f4235742b08dec9f4315742b18d5e9f3f0f1c54c4f9b9f3623aa6ecc10707751c160d587049ba714fc2b34127824e05a26cec8b70e9636741b18dd881930334064819c98bf374c62f83571b5d3e761e58a5c9f370f2446d4f9986623d8a7cbc1a90552180413582d09f2b18042bc84071e253e4e164812b03393e46095829498e308ac6384f7381ea3dca7c7cf791b011a4634886a09e870ae47a14ed783623b5a777c57f1ddd318e0958c629f1b143429a4f8b835a3a343048e770d3e0b527c4c1a10bfa02347a74f458cb23d12737c1a10c66192c7374e019c0202b27c3c0f50a8a061c34482509e8f3d1c0564531891a14c27c2c0d3033e052a7c1c5790b4d3db67b6814a9f0300f40334f7f81fe095a7bec2011c853dee10082829ef3030c10a4f77820e0ee27bac0fd07710fde17382e507ed3dce2a282509e97137c31686330da21cc47a54f718036038a36bc64f0dad3dbe74580ae9edb192c34a465586d60da424a8655067d3dae31586b69ed3185c35745f18be2172a7b3c58f03be0a52797c2c91e5d3d9601e8e3300553d8e01f8e0e9ec3128418f4f5f81f6046a0b7c12d084605ba7aec45f08d614d27a6c1dd1e993d6e37787029eb31a741f24f5785a605347aac64b0d4d3d4e05080ac9ea33c1c1784f4f89923c6a7a6c211005504a6093812900553d2e1b5832709e93d262858e1e9e8f37fc32946d38dde1b4a7a2c72909e53c2e78580ae9e8704ac6214621824a15fc3104f418bce17b42e54f3f8c561c9279ec1e303ed3cee30785870b953ce619a8f378da20da279ac54f0bf13cce19a8f3189c60da2797c58b05263cb628885f89e57138c0fd4f29894e3c9e30b865c9e4b1a9c38484468cab1b3432a4f2380660252790c58f05293c7e2c284210b953c76309865b038d3c6e04f84e11bdd3c6608f829d02993ba61558ee89e2f027c0564f1583a63a32709c43d1c253c4e16985a70e6e1a82788c0e101be00aa787c1b11da93b2e76584f28e0b111c38281149e1b138477940438086383a779c6091de53c2e31f862e9e1305f477a4f078cca1ada782c3cb01623c0e70084469e03))) (q (ReplayFast.packedGroup 6 0x182c355443b8876231a730c48b1cc142b603684ad03b142ae1f3834ea153173c0754f778aae3dda853c54104a14296010801302be0272851c35505d5428609683f8a13f015c18d509d8322062c0b5509b893e0c7202ac055033939e611c822518fd35ee1668e790e8908265738b6d166a2d4413c824504112ad655a8ac69ad33cb410d4841834606b40d488409ac7358c1af83551af5358e6b483591ac5426649189ad01a6234284bc2010481425625e8085084a0d3a849c0a121233fdc35344e589ca11d2700c09f1c023b0a3a8c60b0ea1423e05084df06d53e5604183ef069d398601c8e608ad718342b54f59880e15e47c18f950e9a05d47ac508d834a052a78cc1a31e311ce601a823f0e71422e1928ebaa11302dc7ee47b1806a1ec2843c233038d421600082f0a1071b043315081a0ee1c6a81cc03b00f202724c6c0b71319409602080e89f7b123481c464188f24092089c1130c820b427b4c3291f7a3da4177507f8042038a83ec021069541ee06180e2a0c7418c72a5079846a276283bc47f205541d60188fc8a0e7143427b507186ae0ca4177506fa0c60bba836c5c10a6d1b5e36b83689e071b541b4443f9e0602ba21cc439087e0e02835c031038541a623f8e52a0cf14347b5c0c3043538d67f58f6b05e50c2e026849d06151ce627d87391c69419654783c715113e7e1e68f9ea0c71adc3158094a0c30d5c72a4351810a12f41a8505f8b2a0af282ec50d0435416e1b08e54a0b3030c07447398e72149a7fcc50d01863fe2795c0a31e55415e76782d4a0ab3b1c27a504b8c120b3a767cecf0d493d5e25a8348884f183c2138fae9e13104c04681a10bfa0aac7848f56a063164409b8294a037113c1784f138c0215e47895019865211f48294ffb88f63fea0e7c04d039d400e037835b20a9140e28185050505393e3148e4e9ff30ad410d4fe58b0a0fd27e4c47f03853e9e11c81410f613c1625a834c9d0f23741e68a729caf12f41a74dd988b20d025c4c06f06ba0242214c429025a10ba5bdc429085e2cfe09683fc8aeb15d458a4b219c62086258ac06f09560d7419e4b0b8992296a583c4ad03863a1c4cd4af586c60bba576c5571bb12ba622f845d06da0c7400c834c8d33071c15886990cbd1a060ee8133051d19be05d8225041e2ba40e342098cde114c0e0865b1c3219f4104466f841619bc3408661037d2bae01a8279016a076c3388e190d02196c1078453038d2ad655f8ab5043e2b0255dc50b07ce3a82104c20b0412116400581da956b00e424581c70cb6198c35a82d9040e00e42458e55157641441aa81e915bd078e2458039038d07560f181d515692ba633e865a956b07bc56341d583c607bc55a80d9157e075455d90510456122c01c81c70cc61ad40f58e5515a70d5456f41d5816a08ac57382c9059626444d181d512cd21660d18f5683ab075442c495d8cca1c8242cc48b00720b640e48f1c8f633e9c06d439381760e4a390c48b0072070a25bc2c902ce170415e43938a0a0e4a0f1c0d903c62cfc5ba8aed15860b6401c848b0456071c32d86630d6a12dc5c482f306aa2dec8148720896f00e42458b3f15da08ac0e3865b05b212dc390c207164113de2de848d0a6d081e57382c9059626444d18967040e1c820f1c0d9031e065427b8ac7157e2ad40b48039091608940e3865b0cca078a3aac3550956133a0f1c0b505b22b4c484875504f2078c55d47558592268a0f1cae70592081c14e895f0396072432b8613095201a40f144f781b213dc57780d9168602d401a822515662b9c16482bf0596079c59282790f6225744cf898903f2092c0e48fc90cb6184c42c80710ea913de1648ae915d608944d1827909ed2ba624580390592063c0ca8239134626b414e829f038e24244ed866302da109c31d86b510be275406e82f1035a182c7824639891a3f9227bc48b00722ba481484b709ee2bd458384a908be11ac1aa81c70cbe199c31c84cf162a2c2a3a1c6a90e85394601d8ff89bdf19f434b4b2d8c0a0b52569c2c9059626244c5829d11f91d560d68f468a4b0a9450441c586da0dfa06cc1ff01b2122c244903281b3071457c8b2d01b214945e28ae28a4b2cb457c81c501b22ad47fa8ad3016e00e411f84fb038e1d5433186610c761c9c29240d99fea2c0c5e68def047e02dc01c81c70cc618ec35a80d901b60bc408581391c6f0c845e94def978a2fca5fbc0391ca239525e9c03b2031149606c8525059609a413889ec8eab08fc3aa4bc585920b2c7f64b2d95f207fc5638aef178a2cb23aac1c709f602dc32d86630cc21b6431d8727072238d406c85250a4e067c2fd8754978b08fc8194b2d83e62e8459681ef16e92cb601a8ff517260b2416581c70cc6198431d8727165a2fdc5d24b8f895a133c1528e98965b13ec72b4af985920b2c7bc47218396075c22d44f7859240c219bc4c91bdd071616482cb1ef22e3c0e28ab505920b2c19b8fed16150cde7fa8af900720b64573849705920b2c27d8215042e008423581e315d20cdc390845b095a07cc583433786522bf20e2cb8f00720b6457384971fea2f4c0e2865b0cc6198431d86b50e4e2cb471b82f106522f2436c80b709f638d406c845b07220e4c2928527033e03cc19b857908121cbc2af84f702292cb601c81c50cc61ad431d8ff505920b2c5968ad315c6) (q (ReplayFast.packedGroup 6 0x28430484df1d05453e1ff87509f6b3ed40574115834e0452189c5850b0217b42b5852d21ae0c4c739514d8c0e3eaa1a2c34506f1452e30685c4a293177c27a514796e627628a2c08903a9450e2a583b89c6b0d8c71a5141894217e2507cfcf141d44fe308844ca27b06b4811513b89c23f2a894c1ad05a5287e7f786271fd5283e50f829b141d3f2e3018fca9c5700d40e38e2b01a9448e2858398a113137c8114e0f81423f32022c0451c1d0d2625d8348916f1a8c34f86870d1e22dc12850558c06415206ec48b2111035e06e800501ad13b619a84df0bfa1324203857909da1cc434e86d507ca05f60be83688e73122439c507188fa41c2853c1632251213e0d3884e84d309a48534efb89c63bea7f7c48520d5041e2ab81069ce312e47384c638572318a3dbc25f1fdd1b5e21b86d6840f1edc103509b86e6426a62dcdab18b60d5c6e74f9f9f3e448c552513994b229741df8a54a26f0c447bb50cfa19e2a8a89aca2d1246101451546f78dee1ac2899c409081e2a7a898c96d12de0a7447c512f87862a6a867d0cf11d13b263038ec909e53b367668ec6a25b127c1b984e8a0473b6c766cecd0fad3c1603990229d6b3ad47824f5183c6122c01c8f509e0f078c78382eaa25711fc6f64db788fe12142458db68a4f13f42935129808235e287fc4fb0a4d42ee1e1881890d70a7487f45178a2e21aa3c6d0bb0f193b3e3048ecf1db9449e2028a70a1ff047c42c456784d2159a846c1a904e23b1a82ad0d1094a41527e5c4a509e91e3646d90ff14b91e063c0878c9f370484202908c9e673e6c79988e69d8f182416a478589163f2a3c0c78104e21e124f3c121023e279a278cec709e13c967928e469d97181c76550f3946243cc46851258362182c2238e5b1dad448e54e83c111d5407e24b901ea1eb3b3476d4f9f9f3e43d447347d78c1213ca3c6c7d70f1944362f9910ca197127c86551218d06425a73ac2bb1cd936860c88197010e23626cec4b906de0d2245bc17b05051d2e0d78e748ddf22dc6ce874b06ca0d846d041258dde0492781cf030d4d39d6046840f1ce9447e02681d094170aa4505511d83161132493c2a10546249a88dc4231dcd348668e8d2b06aa34820a7c0d3029d1cfe28e85fb035a09b439f87431ba5213e0d4819f109d446625884d6a22f321c1158ceea22b06c4223511382560ad41494a0b8546282a888c4d508e93b4e39b85a099c3182c769486b819e0e7a425cce1109621ac1378844909709ac136884a99c3276442d82711085336e66d8cd906aa3382863c04d218d443e01d8066a21b0dcc7ba4f3382163e6c79983cf14b1442e2cf82b0a02f003c80b50e7886e439a872c5ef0be643923c0c78504ce1e023fbcd3f1aa60c9469a47d78fee09943eb4a078542281a884cd5d18460d8c69c5107807200d46514d79818a0392618cc311af20d5c6b3510586ae329a881c50d0431440613c8746a1ff0f1c52a50bba1760f141e78a9ca17742ec47550e9880a295a51dca3b136543661138cfa9edb34b4643822f19dd3d5686c88ea932743ac874491d85360a9c154891c829f0a9c7b68f55029d14fe29f8992a1fb23d4155896891f70a9c15488faa1f712e41a650f980ee01d40ce50f784023dca87ac3bf11c93cce7998aa4a1e70f3451647cd81a6244a3c2c78504d21f327b6c1a3054e0b42774c46908d613a22b3c0f10a82159a6f7c26b13b135fe6f782b09adb06f412c44e79dd20a9408f8f6c89cb139c2724c339afe30cc6b6411384d6044a878d0a31ee943be6aa8d3506c6307a089c1a901a60a9c08950ed80820392875c2e705c60eca874c10507713f062858534980f32dc7e08c069da706c41538ed2a1cf0cd436b50d78772435c1d950e587fa06441dd50e38a3a22ba870c68704a11d0605b87b08acf1d042b350df8042006c05450dd929a034c4eb464d8c9a111286dc669039d4366069894ea1af04041cf50d5994632ac1928cb4a14f03c48534c5587f60fd40988c549da7103c76950d38c163b4e76986aaa1a3181c22350cf87822a6a866c0391ca9432e18884e8a1930c9c6cb4df79bee309460d83551839431e24e830e85e70d541794107820e0972862c2b90b95073e24e81ce98cb376c63283571b6d0a1e0658286a187379c62e83631b591bbe37786a09c9f00c47278092a18338fc19f50bf806a070a85ec23f1cc128ee46b826f147542ee1e188e4a16f42dc55450b9826e0a5a85bc8e9079a2a8a85ac51d15550a1e143821a9f373ccc7cd46c18af21962334c6690d8238ba859c35d06d130b60d88c2ca163004485843ab86020eaa071c5cf01c530b63058f250d55025e2af8de88127025c0018092985330b41aa8c2898670d5c61950b18032019a857cdbb1bba0d5c6344e7186de39c2851c0530639422e27e80b5041d3d663008f589ed311f47b4466f8a0a19ba575c22715d5396616e8e589f0f10d47c346b989061ae26bdc1ad1af52ad606c8ab4a0e300cc8384fa780623e9a33bc4e10ced26d623e89b49def06b477b50878906428a700c1af1c01418601a9086a0b700cc830501d88fa422a80cc49720313ece019905a8eab120c3aa4f9d858e4072799c3cd1f393bfe0518f32824b049477f4f17835a3c5a76ac1af1da90bae24582ea9dd30a947d948c783463ba20b7c1b502dd1d2616c87488d57) (ReplayFast.packedGroup 6 0x1bae14e8edc8cdf0994766466b899e19ac74c44b7823e0a940a6433f88be11ac29b420f899e081e8bf87248337066c7cc80b8840723fc48e8927122d0736037814706b602520cdc1cd17be07c4101819b169a00e424581cd17be2dfc25b833f040e08940e3865b0cfa3864036827903b619bc74c845917922edc107850b07ce1896059839e896f12dc0cd8b4d16fe07345ef8203091a00e42458ad503da2cbc13c866f1792142c29b44b783362d345bf8225040600e424581cd17be0ba42ca85bd067e2b540ea81ed038e2cbc33082790d3619bc1588bc9027203146f8433f97ae066c5a6822506c23982101c20317c5081e0f48b2e840707345ef8203040e07cc56a420783362d34116803909160cfc5bf86ff1cc2196c1ab8bb72052081c597433f839a2f7c1648e6106c22f5c0b28fe08407066c5a6848b039a2f7c1748afd03aa02d47d381f116fd066e16482cb178a2f8c0cd823f1ef22bf20cdcff517922f145f184fb0072122c0cc82c90336063c0ca82cb1ef2085457e80b3132226b43db8b66839b0b241658b2517c607347f68b4c839b073470c865b090600e410181c6839b0734044833f165e120c174803903aa080c0e386610d3612dc09c816102c62dfc5eb8279221512de19f8b2f090600e410181c70cbe199c0e6808905d207540208b2517c612dc3aa8bb700f6027225bc595096e2dfc13c859f0cde3a645eb8bc915762eda25bc2c90579080e0e6808905d2075419f8b2f00722c945f18483059208945bf8161096e0af45eb859503860d7c37541cd867e2cbc256848305b22b9c56a8363006601b410181391fd618943148e190cc62c3485681cd038d080e19f8b2f15aa2c3c5bf806d00660d8c256848305b22b9c1648b431c322c3485681cd20be3b7a0e6c2050406116c0e6861296870b2438e905f23412c3e58782251c32196c760433f807207945bf82c9204e2edc1aa8b2517c6120c5a181e715aa01bc25582251d823b7c32d86631c3a18a419f809507b20a947ea866f17912d0e0f28b7f0592409c5db82e915fa089c8a2835509062b540378141012a18a472f4b2596862c941b1835506be2b545db8bd716bb010403d904896872d0c1b18b2496870ba40ea4b2585920b2c730823f045a2bf47bc8b4c95df08046774ac788724542559c43d1e6927ae796821c866f17f419b48e188c2135a0bbc48b1f6502c601e9164815702ac0bb80b08ad3180c35186a50e7a1cb48a485688fcf1804090840b10b1176620083350bb11f960508f6f211d17662228f5b07c90a0e2ec82828e271174234853689e313c476146798a9a15ca223c3cb088d193e3f387e50055189e3138def11c1189e13682711159178e23f81c08afb12d41a74501919e27ac13089aa8937122c23f8d38857f120c23e84871bd9023e01881c70c4e023a13dc8dd14de0f1c53b420d88de119426b41fb88da118c26b41d18a9a096a05ccae705920b2c5a180b903a22dd41128989048a2d720e8c0b903ca07bc0f88b25158e2e840dfcb0d1c32196c7f740b996860b240df8ac7006202e4115822d044a2bbc5d28b7503ca07c45928ba1090a3fbc331865f0c52199c0fd82bd0b2a17040e891a083f707c45d081e5164a00c409c81651fd607461b28b98837f079c0f7904c81730b2c15f8ae715662d0c5ae8245037e256c4c5865b0cfe19f442b8999035a027c270860903f608340048123017207440c3864f09361a9c389827b225107ee04f81ad08ae15f428081d10bc61964389804b0d3e19e4327912904fa07ea5a1c2c905962d0c8198ff301b23de410b8b9300622bbc27c8e97047e042c81e8fd8a09b41345ba51a38b9e00f485480e902a638e2424c1a9035a2122888d1110b8d468625684cea33f01b4309519d836e046a890d1210d25396e8a68e5b1d8d465604f8f46826b152c1d94131826a04c28bbc03b22ed168e8ca85a2a3371bdc20b51998d8a145c718519781a62752850c58908ea0d0c1fd45098a12142c85051958e9e1aa4169414f84d6053a8c9c48d09ad4626172848d231146468a8850b0a0e06641db4b0b94be2c2c5204131826200aa8c7c03d1af10eee0cb83ba9df304dc77c458d886610c454f45898b12163423a517b890e45ea83fc01120fd46362648ba2a31710dc2188a8aa31312d423a518780660cec72282eea30b10dc2198073095e0d028c1c1f116ed459e8b791670829460670d9011175945fe3328fee8dd712b4375433b886e10cc19d517d9cd60bc28bdc2f11cd645e6219843509f60e3220ac433086210528bbc07b005510562cc8414a2eb386c18451738db21b928b8c6e70d7d45be21b843309560ce2808c437086a404219dc06f06750bb601b82ed1cd645aa8b6c143082d45ae2198435016e0e3a8b4c33b22cf387437a5165818a00aa1cdc3eb073e0e6c2a78f74a2c712ac19f50d38362434a8b0c52b0a5a13928afc2cb0a9a17e272bc0851cad45762a5856ca2b730f4624832518b945661a98e60a2af3cb410b4ef19de23f1a7ecc4891fb1455641588270a3a1ee2289c1211f8d143e289850f0bf1454e53c89c30a3a29da8a8c5090a0e17e25b5c587052d163e733858f097a0a525b3cb6b16ce0672792c60b03623c92734c5490a8e11d20c0c6090de218d4734411585aa0604351863f0229444626991109f6b06b47da4e83835a)))) (q (q (ReplayFast.packedGroup 6 0xb8c81a8c48860710d4219839485af0b8416b87b9043e34d216bc2e11a160e1c6d882d7046a3ada16bc2e105ae07d41718d9305ca366c1738da51a160e1c6d884fb091211c4014821904362bb413b8ef90f7a1efc18183050712396467481e7187a1516018806f1e390e1e17083db0a8a328c88381f508e200a417182e70432086c5768387046634d21c3c2e705ca3be413b82e11b4a366c1718d9305ae1efc3de8387060618846d7877503e2359a3bac2e705c2369405b82e51b36397c7d38e590eea30f2310c48509563ea40e3454580520b8417290731fd2316c40143db85c20b9417386210a8a366c1ed8da48eeb07b467445458c420b9417385451b920d4c1fa454583ea0b8c17285450e7f36f41928dd08a8b0f6c31043f589162fda1edc3db05ca0b9c40d8d0707ee15141fa882b031217942268d048c4307d417082e308db36ac6e183251bc507d617082e51006317c23689a70f8218846d58dcf06aa37940fa8d8504623542310c5450c42100440d46218a8a18843bc8775084e101c3bf46218f82151431087c71f5e1fb42f3861121d6209c415873f10311f1e41c84071059188615d86208f8315143df8c4f080e10043e384270f81313e1708f511b55269e3dc846d18be058c401847105c20b944d382391c86328c657835509ee32da4d3c46d18be059c1708b751acd11b640189a705c20b944018c5b08c611b426b82e105ca316c62785bd1baa08ec3dc4dd585c20b946ea8db098bf317c4018029004a005c07587b91c8602744d3c2e105ca313c62d89a70b8607ea721c23b047232e262fc80308e20b841728c31189e13dc62d4c31804a005c04e49a785c20b94618491d934e247262dcc5f1c86366c1ae8c3c989f316c6278d9b06b630f275bc2e11a693a5e01280172091390e1aa8e429cbf11fc6d64c4f86a60d846274e4386c6313a5a1c029002e2d0a6eacc6106ae37526f3c61905e1362e2f685e50add127624e911e9ac715b4686c5ed0b8d1e9616282c70f492b562108d06924f2b544934d09835e3b22382c3c10e09341e17282e71fc934163cc8411103d1b4e77286d30e5d12de04684b699ab152c8754bef884615125f1c3c920a92f7e17182e7116f03f41da457f836e44fa2a2c12d07ed07463cc857f103e188445b81d10a8a1e1c75281fa8a8b069c3b841d18ee215fc40f81d1023a04ac3ee82c3025a206c21986210326208c26c85d90c1e22dc260880517be1514751878697bf061c39887d70fd917660fd88b68aff15fc3f644d985c60b9426c84df06f2203a2bfc1d103261dc431088b7025a206c09587dd0afe04742ec48b785c20b9437788028bb3130430581af05c60b94401882308021764407837909b23b22310c1d1025a206c09587dd116e207c3b887a91046188440148b783a2022409587dd03121dc43f6913f104e181445b829b0f7122de77a8805813e1ea2348c3cd07821a44413854b1031151617182e701e203cc2a2474f81421dc2348c3c121d620620e8c1d10f71169e1ab88028a8b1f3c576881883a30744415854505521fb22a2c47108c6074429b83f70a8a207c0da913f22aa20122a2c47108c6074429b882b07ee206c17082e5080636342a28d8b1ac6200a2a2c5ff080615e426085a70e9e08d435486ab0fd90746238846303a214d42e685450b0e2f7c7c8454588c611c40e885350052086c6c041d187ee206c2388029002e07443e7821918c61f742bf82010a8a1e1c074826102da06d43f6881f05361aac3488e428a8b080417381b309de1fb489f881904be0a6c40f8545116e1aaa0e8c60d08e200a40e8821b0b0e3e442e58bdf83da00a400b8c3f02e206cc07441d18052005c75980e902da062c0e84bd7a0ba1d6c06580ec979313247644bc183663e4a4d3c2ab04052476101891d134d2ede2fc83f10a1d2e9615a8eb68aaf12842ab9006974308e406e464d834a10143264b9997de0d8c56d49498802103c4a44b9386c60d5c5e04b7f8942152c80344b1896212cc2fc4b75891640ba5b3c2350462362246bc60d0ae5231646288d704ca09844d94b4d84663d425a3c10107d927c6285839e933317cc2f48572812f025c6f348d7916a097c46b48c59332231413589f096870594075472b806e0bba38dc09920fd18962de919289df03f41f6c54b076d0e662d0872b09dd0e2e1f38516801b003419083631f320cbc6858d051a1e11e424a8cf11fde3c9c829400d86c63e641b28d0d001a00be2258384801b2d0c7cc83631a160d74683800d010601fc05c8b47033a0e2c07e83991a0a0c9c6788563005e11e4253917f0e350e661b6909e871742c4006402f892e330a006c37f06c63e641ae8d0706ca34345a18cc307da3354036849706ce0db4682804d07160b6c1f390ab08d63a8463c802f07321b0c312800c87330c3c1d0839887173e641b18cc306ba341c1b68d05009a0b6c1b383651a1a2d0c1f68cd500da125c68480311fde196c70d86130c820e2c18743ed87da12f47ca8b2e96870d8c7cc8d0e87db12ec1f6834e965f409c0f282928a1f143c1cf4b2580fe0dc41a54b0fa2fe1b0a574c3ed06910bee574836d05f6003c008902106392bf628583e7073d2b56116823b047e31da493c927045608e46814927993a089464249178a9a3bb247fced9015518de078863704d11ede0d0808d1e35) (q (ReplayFast.packedGroup 6 0x65c05280a70162046a2ecc5d905520a9c4a845d993b60aac48445a78c12415a297d0931d8d13b624382f089cf02240fb443f814210fa26cc68b0cb912de308857288e3153412e44639bf230821fbd0af18ae368c1ae8c4487b70c841c242e78c061eda172c1a91d8d007e0698f9a802f005c00f42e388fa407424a8e5c83a31b6439a90fe82fb06bc31840298daa1a7419a817d1dc500967698702802f005c5ef865105c60b9c00b83b5031600a487585e7089a2f7c2388788802f07441728029004a005c1ed8ea5013a17621edc4e7103d07ee870869283a30744172881900523edc40f83bd00ca1ff20e8c2e5027200a440c81fb0c46207c0e887711d4a0a6441587ed06f6200c41181ad101e132484442e5903200a417284ed0d1214bc308837b0fda113442082c1031206341fb878701e61e64411881b0ee2203c26c88051006048487342e589da00a47db86888053118c1ed881905ca00a440f43db80ca00a423183da83f71ff41e18826805300a40128017013a200c21381fb08c6206436b82e3104620ac3fe84c90b4e12dc1918dc48daf200c0148089004a005c04e842706f6208c4158771101e137c05087ed035a0cda231ccd50dae1cfc213882708c6200a36bcc3100511a460d981690d0b064408d43d787ae0e8c05d850522e60e42328c6910f0d188e1df882689cf139c03282e51031139e22083db8d1220621cac6011f6900a6014862285cb0ef43fe42e18c1213d2014c02907b607ec40182e105c60b9c1ca865105ca0d743428c3a872b0b8c17385a7072a0d5c62c83a3189500a60148ad506f6200c27386d70ee1139e273880e8daf109c046879889cf0f6c2738335103500a640180290ee11a161d18c3685cb0b8417182e505ce1c3a328c36306aa139a2d3c2e105c60b9c6d483a31b2d12de17082e306524322014c5a707b602340d08651096e00a40ff881b02421ff421a83c3104e3acc3e787a50f5203d48ca465195aa2fbc3cc882b0f523e2441144b7896e14be3c383c50ff912de1bd84b70f0d139e17182e505ce311c1d18c4c896f03cc21a83ff05ca0b9c401882309ce1dc440781a1011a028426f852f10363be456a87dd10560b0c08f8651096d14be0908335159a1b5a276c827078e1e1a1edc3db100511c6348881e87b7206439f881907b61a1466a882708c707ec17190eb0be60b9417383b5032e0de40c885ed07fa335423884631036203c411882b0a5e0cd427684c90aba37721edc81921d60b8c17383b50be60b940cb8379032217b41fe83db058a03bc3ba819f1036203c4118121066a13643a786d68eeb2f7c3c3473f97be1e1c39f83cd103d1cfe66a88268d13207c1e08786805300a42d3862387fe207c3f681b110463a243838dff0f52188c3b845a78b4e1a1621387988b4f20ac401877110461ea42fe84c91fa61fb431a86f0872b0b8c17282e70729139e17182e505ce0f143cc87fd17de109c40d880306f620ac41181fb101e132419a83959b9a0e8c6df4029872a206439f80290d0a1a242d384e68e7f1fb415387b88c9b0484326470f9b320e8c6c8468985c20b8c1738d6507463582342c2e305ce30ac1d18c2e8c6f405489445fb811a3802273c2e305ca0b9c6b883a31aed0e5617182e715da33545ef8781072a335417182e7076a065c17290eb0be60de440a81910bda0ff4419853b01de0f6c12886890daa202c77f87aa872b43ac29d82e305ce2bb466a8bdf076a1e0407783db04a21a1c162839505c60b9c1da819705ca43ac2f98379032217b41fe853b1036203c41584330af217ec38784df10450f6e17182e715da1f3a1cac2e305ce0ed40c882e521d617b41fe8bdf19aa2bb43e788270f0e206c16286910866207c21387990ee2067c09088050c6d00a61ff82e305ca0b9c14c87b900522bb487583b519aa2f7c2f6819107fa0e543e788270f0e206c13486910d12207c32584270f3204847c243958f9e209c3c3881b1056455413485790bf6169439b868480531ee414c84710052118c5a18819072a14dc27387870e7e0f6c10c473f8e7e08fc3ba44e7872a20643dc8691078a207c3fe8771034e11c4231853710562d0c17082e51006139c3cc8bef06f6206c41181fb101e132419a90af047e32ca273c82b07fe0b94173813901a6139c2168ef90fb90e5640c87b916860b8c17383950f0e1a4440f84270f32200c3b880d3011a30141d18c00872b16ec2e0877f104e20642388029072a1dd410c854d0add0e561ff87bd103e0a641ca87708f7b20643dc8b4308e200a40db8f5f043208fc39f477f903242ec1e387fd00ca1e1a3bcc5790c0216923bac2e305ce345c1d18d128e7f0b8c1738c7d074631ea1edc3ff01f6046c0db8771103e0e5676a87ec87130c8c7a843878a9a0962182c67f09390b5e095828e83eb35cc1928d86803f007c012801705ce07d419083db05ae0c141c380670216353c60f90351d2e34945d08c8c870f07d416b8387064a0b946e882d7091600cc71e86630d6a416a1c3c30505c634fa182c305002e07d4190801f00cd0c1616b82e303ea00e424582e1070e042c1ed8025002e0b9c0e186630d6a0e248ad8305064a377c81a8e971b0e027465a8231027202dc715430585c20b8c8ad82e71b820c146b98e970462037465543898916416a1c3c2e305ca1cfa182c025002e) (ReplayFast.packedGroup 6 0x2084270817505323c3c76b81b120461a9c34f86a50daa39dc3968f311e560b841ac847910221d842028403a00a387470542078ede208401186070f4e138404f81af040e100c74d84f288071e9c270809f0c0e1fa424c86f30f4e027c0d78f6f0f4e027c24c87a70cf63a34768807305ba423c04f84e103fa125c26184c5035e1fb43038431058e10fc40283270806165c80286550e221b1c29e8716893306bc7fb43e3835e027c84842078f4e008c0ba8299024b204c76b40238046208409288190f4e027c27081750532205c3fc880d0c1244f47e6912906ba1e8a011c02302ea081c15d8794859f05d415d879c840f1e9c092809f1042008c2708175053220443c88609227a3f3489486a70daa3b441ae8792824b008c41081750ec2049415d877c824b1da42fe87a709c21d8c09286a50e5a1f5c264876a824b05d414c81bd059e3e5c12f875f1d561d92011c76f0f4e027c41084e102ea0a641f1859500463b3c304913d1f9a44a423c808d0d3e39dc7468027840e4682011c17503de07c409c8027003a008c00a87f1024a193a1f1c3e302720af40ba43e387c61e0441443e3904217f41d582770f4e13840ba8299058e194440c876d0ee61da421b80a3024215e42058f1305a61b4c26286a70d3e1a7436a8e770cb20f8c77d8f2b093213fa40cc8190fd513fe27f8e5890331e9c2fe81750532205689488138d4e18cc3784811857605d202ac05700a9203e0468e6e8a5f09b4297474f82561d3a2eac0ad0baa3cdc316480ba2423df2053c0a7005520160d78e6290070ecc7bb854f04311ff62fe84c91f051fbe2f985e90ad91fb62068bc88fcf069c74d8fca8cd319a424e40b1893e450200bc01701611f8e00b91768fbf005c88847dd802e42822c4c0170b1104c600b81308253005c0944313802e0c4a3edc0171cd11f6600b8efc8f9f005c8b047cb802e36823e4c0171e99139600b84e48f8f005c78847c5802e3d923e1c0171d091d5e00b875682e7005c0b947c1802e39ca3dfc01713e5168600b88d8820b005c082402b802e00aa23ac01708e900a620384df099217f42bc80290e9a1682141c6a30d3e1a1c34782828e0b03cc30587048d1713f4345477f837a1dfc3e547bd81da0af23ddc5fd1e9d1ee60d682d48f0f18043c342e189c20b823d9c03b2069111e0d584468f5f0d5c8c3443d887a46423d6c1b11cb51e6e30591148f1f00c437f4767890e3eca17dc47f20c1092e0d8884884930cac17d414f8352053a123c2c51f0d05d63b787eb104206b412587eb02ea0a6c3da41758fd606f40dd81751d5a1e9c3b387df0f5e06b427082471d8e09b412f82488f1309c41e68f248f07183c78f424b9db6092c3d3477f9d561e0a17ec09f1f990a062709022834b0694744424b89c2091a124c7c90f4a1f82123c6a50e5a1a9c31987a703761f5c3cd8f1682eb11cc0de84650f661dfc0ba87a7037a06ec30082fd04961d8c3dd87c3035a44a421a84e10d4e1a7c73b8247023a0924147825905021eba123c7a70ec6027c16381bd048e1e240c3424b88e606f423287b882eb06f40dd86c50f7a1e3c125811d051e05d43e287d90fc61ea614d87a882eb06f436287bd0f1e092c0ba847308ca180417e82d30d3e1ee4124ce77037a06ec08e828f0f4e0b1c3b187ad0f861ebc74684e10af609fc32c8745049233ba3c7c1bd0efe0bf45a08b1116b2091410f87ac8eff06f43e2877f1b01092e3de81bd0d8a1e9c16381bb0f1e1f1441e877d0fb2138430481ad04be3b1c353869f0f56092c32c829b0aee0a443f1478f8f7a06f4362847308ca0bf43c781a3118e1a9c34f8e770f72091a125c7a7058e06f40dd825f19de331c66b824b03f2061a123c7a7058e06f43b187ad0f86027c270818703fa092c1238cee8f1f1ef417e8601037a1b143d3877f1b021d8c3d687c30f1e44a427086e30d3e1eac7e887ae85fb0aa417e47bd88e606f423287b38f661ee629b8d808f571a7c73b86a7058e027c0d68745049e061a3d4c25f15dd0bf617e86e305520aac3c747a5837a0e1a3d1c6a70daa3cc23cfc0331fd51e6e26084e68f1303bc12b477b81fa450a140c53b1fa10936140824b049a3822297c1ad0b4d11be0d6852e869b06b476342fd8f661f1414f87ae824b06ec0fb829908de008c1a681250ef6204c3f9879f014206b404680ad1dea18b42ea86010da220f41b482fd066a20ba092c1bb03ee0a642378023069a049417e87890eda1df43b0876909be132477947898f121e543d1879109921e660d690888f1302340d0878909be028470783370ff11e2640b8f090fd1049614c8125056e1e6c3c4808d03421e6440b88110fce1fa23cdc76d0efa1dcc7708760824b1e6c3b687730ec21da43b384090ca2049476d479b8f1202340d0879910221fa43ed84090c1221aa3ccc4df0142383c05687ef1e7218b23c4c7950f361e4426f80a1066a06b47818eda85fb119400a842105fa1bba3c3c29f22511e060de81bb056e3ab23bfc47308ca14da371c1bd03760ad416b4689881e3c3a141c28304a10eae09b868886d718147da430186021b44371836b0bbe0eaa3bac07b1c911dc62ab8eec8e9f0ae40b6473f892e11fc253470f8a92128a36bc2a91271104620887508d27079414b468b845a3f62344c1bd0376164414b4651834606843b44623802e))) (q (ReplayFast.packedGroup 6 0xab449147d99ada1f62417c26f146120b6136826b11d520ae5ba8d3487570eac41588b304be230a415c26504d6265a414c25f1175209e455825f04d622fa412c3551a8d084e0ba82130529208e065819c849f093c552482186ba351a40fc12f051d206e73c8c99045633fa40ccaa7142a0a7c516421383be084c1494817820a0eda2ffc441227212661e48498804b17fc01284449023152c46b47d18fa2149a406c7db0a3a16a4293408381060d2a2ddc0b10b75188616e862082b339ec0ac40878322021c3df4809852a04bc2fd8290900b29cc0e5c9490395200e164819c90033a1c53b47f988ba3ae23fac5a1005614ec08d47eb8fea30a2145c2c905161faa3fac35d1be91fce6958c1906c634723f8c6ef040d0f361e689d48fd706743f4c0c70bf516462c890b88a632b1c29847e1a1ba23a23eacc5d0abe31822ddc055063d16c62d885ba8fa7154429341d783ae29ca0acc1590ddd0ec61d88c928b17183432840ef9c8203ba1d5c9b107562352259c4b30b1611d23e8cab30aa611d23e2c85b1086099442b47c391a228a41e08a2c835706ac42240979f42025a3dacc25183a0d6461045bb8b76149a3d5cc1f0aba308a3d2d10519651e8e5ff8c0b06aa300a2aac0b1063915462aa855108e912ee25d8526876308ac67c405780ae0ec23cac7950f46363c2b08d868f47157c2b18d888f4306cc0b4479d8f3a35ac1938d608f3b0c8c1948d748f2f2964874892c8f2b34b4694855d1a491e4e30685c68f23057c0ab819c8f1734b411f8c868427084c23a47818b662b1a3bfc379070104a6094819c8efb030c0154777908e217c06988528ee71f042e2476f8b420bda182c13107f1090e12183048edb031c084476b820a0ed23b4d17107a11d9637383d08ec712ac860407f810601fc3134761847e36222fdc5fb04311d7e2cf84cc8cd712b43354133826615be097802a8a8f15bc2a3821887630ec47b047238082045c08c86550e4602740a8857887970f2c792475d859603ec0ce4383814a0e0a391c0010caa01043e3809c8e3f183c210844c8e3b0eb41f483eb0a4e015484d4717836e03f408d471189164332379c02101d11b8e32786d382a2067221cc54b0ae5070624281c080ab10e402a40b1887202c2360c43922ad12c621c84b08d3b10e45db450f8872143a349c439178119ee21c89ea8cef10e48d14669887235a232ac43921f1194621c915e8c9f10e48544627887238e22fdc4391e5917e621c8f92819310e406445cf88721f122cbc4391e5d15e621c8e328a8710e43e1453d887238ea29dc4390b9d149e21c85f8833b10e40ce451f8366427408d451d8fb615ba071c43902a2038a262c61122b912661de8a9c88e72344476829f119511962348534887f0d8c3c24403801e3dc21f0c03d00ca41ea1efc03d01d50eae13089ee874f1a4c15e43a5874638ba17ec0311fb10b3e244822d0a4d094648989ff080a2802127c3c31531081e3138a23119e09bc4d541d79cfa29ba0e5d127126505ee2068750824b22841e6898481df200c08083b4800300043da4027881a3c3a00ac23f18e9000600080150ae1008e2fe84c91fa50006013802300021dbc0ba82990f4e0b1c41d87d509c203bc09287e1075620c421987f50f021824825883f0d3e1eac360412581de009c00087d51076008c3b782010f4e13840ba82990fea18248258d7b0d3e0a0c0c1824f1fa220fc15d87a1101218240ba82990f4e023477b40ef800220ec01380230ede005407741238c123ed2077c7a709c21f543ae8175053207bc3fa904b1f1635ec35181cb03921a1c07787e107561b8c41881210f4103be038817b0f4e06f4100812303ae094467d8c110a8612240188e22804f00043d28824804700040de8023070e3aac3c5826b0fe9008e01187eb0f4e1dbc0ba8299035a204c76d40238fe6097c3e94001800209b4131826f0efd000600a8175037a008c000851d0a3e03bc0f8802681df07bc0ba4027845a33e4608800d004d000600a802300020d9c0ba81bd19f633340f881ef1abe309c7f7865b1c3219fc70e8b0d162a08046a6849d06da350a011c1bd0376334c1168ce2802b1194239853508e6119429b801502ea0a6415d88010fd61a243cb4015802a201c00a88350eee05d414c87a700460b3c3f8808d05f9008e3d384e102ea0a6441b84c9227a1fc200ec09f10090056000837b02ea11cc232801520da15fa00ac01d002a019a000c17505321e9c011849901de049400040ef835e027c7b740019042081c24c87e9004606bc3d3860708621384768908f08063bfc0008ec91d960f7c1f0853c80031e9c04f88050f4e15e40d7840507be0f840008fad074e37fc38390d0800306bc3d3809f0c0e10fc17f860708621e9c27082c7037a000427a8e210e621ca429d83a51f3a39dc07784c503f9000623c8495064e389438e87230e3e386c31486171fd6129c00083bf061915e60d7809f1d1a3fdc33d453d85fe1e9c27082c7037a19dc2798f450e6214ec1d28f9d01de1316127825b07721f421d3c1af0f4e027c303843109c20b1c7d68f470c5a3d2c1d38e770cb207f412786688807126441082070fd23b4401187a70c0e1384262867b0e623a347e984f508f2100c1ac835d1c0113fe20785fa898b1e9c0d784c3813e3fda24cc769040e1df43b680230f4e) (q (ReplayFast.packedGroup 6 0x8d464e42e780ca0a4426080e7114a0b9c3b0878b100243cc5598ce1073514968008df0844308847b64291989201942fa84c1103e07a41488525129e0b9a12cc25904ae23ae2f3911c903f312403285f5103e07a44758b671efe20da475c42d2062080c475894f8ec2315c3c5481f989217d40f4894f124e2d9c4ec88370f2a207c101412f843204bc10b42919b0207a44ec82911805312603280e696cf36043408b669807080c3ca4b6784061e544ec45f580ca17d2418cd571a4a08f464645f58982134c26a81e916ce30146c088310c1e00040738a050f16300c2fa8499076e31240cc4c0381ce1e2c4188c030beb241415385f49807300c3624b67840e212c6278b671b02315e4528a051c6220b44824c4f93b2312c30189010f6e31361fe82711139240648082711129312e4d982711169208e41182148ec3390c3b04c49a1960eca3cec80f0d4d1d863b08c988ed703143b541f58f3a07d46b3473b806240aa0e7ce190cfe1cec67281cf1981311e1648214988b014c197909a893f127c8034c3f8cee05a21b5c09f06d51f8e00090010fc514fe2a0853e987b11340c591428beb17d444c4c3b8c0613ca61bc4490962135a618c83d11b212348c4911906f126a604c809b005525262d989490a6926864d089a9053a240a617c967053625b2615c9ad14120a844914c29832606340b440a7814a029a613c4b1225a149a48cc29b12313096272837e8cf7208c33d4c1d94320a9c4944c119d6a3d5a46dcf9511b5302e24c83b6980b1304600415d82ba054c0ce4c03940a38c2379c0110de524864908aaa9803217c4d6896713ae06b45664bf793b21e2645789ad0f122752173c9d91212217c4b389d705ce270a5e4cf790a7226ae28a8f908f33253449188530f3224ea360c7851add0a46148828f0bca06242264377842a1b0410b882306ee3ba2402c31706fd072e0e589ab10092ede53c8a21053e2842518c1b314612d065168ab305363d0c50a4a3981fa0edc2f38a38967b26b43a889d4959b13847664ab3945a0a9c4a54a398bda17cc3e844ff89fe270a502ca050a2d28c60b88c3f1ed5093e1279138940b40c43ad4971811a02aa19bc4df066d253e41e842d2062085a2facb41129d12662f685f30bea1f42127c499049d13fe4b3890913ae275427f885e91d7276c4b3890913ae217c7c489c288eb02c423a489f86ae0d8c6ed43fd92be25c4137889e84c716241fe422384c6088c136825f140919367928a7284c7088c4f682631461099e2b0856318cd08de305864c844727644d68267132108861108237044631da110cc9d0442340a2cbc597176e23aa215c34308551f063e085c68aa3154477649e98c622d5a475c5971565233647588d104da22ba054c01b0152208a455c5491599209e4558827119a09844f448ef9cce209246dc371033918c61128b3c888f06bc31884468b4718042d144bb8976399a206c23b1a790096206802491ab297446d82711439021e0cb8086916722cc51c88ef11a928e6137826b14712f065e08bc906c20d8c6ac4bc9984a0d7c61043499f2240c41a449b1988640c40414229845208f463a48b393b226c413888b291df09b4477482597ee2f241af882497ef34ec6ac83531a952fbe80090ec97bf026c04c87d8979334dc1ac8d30978334ec69b836518352e864998a21053a284204ecba101392ede0ef8474974301ec0f084be96e31e1469a4b438f0a347226cc56120f109d613a84d9038d2d061e3894696232d9c418405780ae0de2577c5c1085d2b562a8825c959b152c18f4ab39e4211d2519c527016215623b2c47d09063572294c6b30aba1d92291c52908a6148a48ed1371f3d1eae3d58c26879b0f344ec48319a4a08ec6ab45d99046086a292c5d9106226b2101c91d040614945194a2595660c7a507cfcf141e26fa444ca1d14be0aac49648839106211c1e38888935744cc4a54905945228c41e388d08daf1b5c4d589050556272242bc4d310ad248614f8a168daf1b5c51282ad12411b5e15386d695673a4405847d38b6616a43e947e983221fa2552c13107f92a7611c81e29447086c774866893e700dc74949f18056208e06388228a7714ec07449ef8c22183c29946798c2219e2461c2330f45118e6fc846311860d4c60e47f7917e1fda3d2cc91045633da3d1c7a30f4a0d741b18ca093d711fc79481c29007132455340cba206143406580c71006085a4d3c4bb069d265e11a8e6092a3236c4dd80d312591d5e3ab857092933ba456344bb897212ea1f6c9f107d924e61cb83ec8e7f420439f433f867e464a476c2711bdd238611f8fe291b3117482348cf95820d8c5b848c39bf2306a45fc8bf1a720c8c6a0451d89aa147245fc327065234ba424c039109122ee1b69021214521ae30685c88eff0cbc3bf47d385961f4a42dcf511a72157469e485789aa20321cdc913124622644a6839b11f12126018803517fd20fe1dc83b302022bf2406c60d101917be4a5894707822262251c5ed0bde128a41ec46b11c11fa60c581688c470634311439b83520e6a0ccc1990fd11ff620387fc907700cc71a483986623baa41bc06300ba00040154637834218da337c5fd0731151616e85448737138433740cd819a0e6a3e4c1bd0f91084e11c823b192904be0978212906b06cc754876e9067047c7c248319466) (ReplayFast.packedGroup 6 0x3bc63187510756219a18ac1751e82264c40b8315072e20047ae88ee862b00ac18a8384897312e42f385f30576088421380251e823e7c29682bf02ae05d42a485970bda141c2c5812f035602243e190cf0bf60eac3d488850e0a211a25cc42711ae3e7a1d5c8ff06990afe0d580251f320aec21382bf1e82235c5e08800857f06ac0128f990576109c1ff82bf11ae152c0eb87c31bee1fcc84a875116822cf215fc1ab004a3e6415d8427100230246fb4221835600947cc82bb084e173473289fd07fe15ac15f8f9f052243cc40083ab044237dc3f990950ea22d02110c175013602640b188171c82088215fc2bb004a27f42b585cd03563e642138d55057e12e4877816310622fda25ccf991a6a0aec2388c1f02c620c44e144718b2a04e41148d45212a2b5466e422980de1d5479f8f228443088411490d919290eae8cc8f9e8357009415d8471114a18346b18471114a183421383ab004a0aec296852b09aa119c2c185cb025e0ffc631850108e20aec452852b0a5a13542338583025e318c30680250b960ffc73a842707563e640ba81ab097e12e43e2808902c60754293854b10361f0c1358f0f053620a23e2c4d5084e0aec7cc802508e22294296852b0b06119c097860d0b9605d473a83ff18c606ac60484bf942605d40f384bf09ca0e020d5c3ab0356231474487010dda39dc41783330f8920be417899f1dde26ba417c82f1dde262413288a6905f265413288b08f8b1f14462838109ca12fc0e98e8d12cd140628089491e1e22b414d88c889ab11c445282bb0a5a05d40b988d687fb13541fe826d04d6228a2b6cbdf1bf60972238c82d057618342a6856d105e16ac2a68bdf1bf611c2417c60d004a0aec2e5854d05962f7c23881910316065c61f482d919a3064416882e9833276413889ac98170c845ba4c09a12a07da602c50d05ce4162509c2310ad1009615d8427004a0e124fec5e71a191ea64fe87a91425159630285649807161c8624c0191ba290453b8875022a28825fdc6630c76035a5c9c8a510491dce233845f1eba1dca53dc435086629ea5b3c5f506fd1bde37b8e548b8b362c2e24b118062404c8354ad58f3e3cfc8d049e989be27a202bc19700ad2b4e01e811a959f16f42984ab3865e0e12519c3350c5a1b4476841dd83ba0d32503c57f0b8215c23f3c09f09c21f9a2fec5fd09923e9208ac1a7079e181413881151f690c060508c51060218b24f4c0a1034e09c484689bf9d9a1a9c31986d5216602b24dec42701cd26de25681da936300cc83749a1a1ea0b824a7cb9315a62b3a4a4c26504d6263a49cc0c915f924762118fae845f08bc84543b9862e0ee20a4c1a1011a052248cc6d9071d240653b83cf11b922ee2a5856a913f1f1c08d485b93ae276c26489c290af26fc4de84c9136d083e242820e8f83161c30785c68a6f15c446b8536819b3f1406688b6863f02c418f45f1934217c41538918892705d424987c08a3b16f428e481f983a26da3f5c06f22c51f8e2d485b314651f7e2458e8085f3124417c44b382ea12ca15fc2bf08f212046dc446588ba11923e9c58518a917c6503891e8bd717ac2f847bd86be0fd226ccc5b1bee13641fb408387de020a3c5c89f06ba367a2b4c7eb1865092e7dd87bc83bb12942b441bb83220af414b81bb03ba16820d5c24b03551dfe65d836318111df6636836317f503be7bb80ee8bf7275445789d10e0a26b20d5c1af035512c662385fa88eb12c423a45f79082225a2fac1f1004915be2b18f68851f0a3c340856e8afb24044ec41278bea08c4093443d8b7a0cfa012c3310049021e83f8d7901da15f2012c0250efa41042d9848d06420194043820716e214d4400827b087a0dec7744087800200943be904100c601942698fe7091a07cc0f485f7010e229423145f7804a1df4820848d0bee1dfc00080250efa41042698065091a1f4c45285350a1a27a43c0477f804a1df4820806509a612343bf85f78bee0dbc4a4477fa082123400087d3114a30123bec9991fae000442b833f004b15c4012440d846210323b0c2131ed6360228ec4d30b721472071c19501c51bce7c782128dc7405c3f1434989a20d22318c2310c611a4e26889b08a730cbc45d44ff8c2210e2080c10112710b0e0de877c849b0b0c1264159834239fa0aac15502b113c602086e281c7062407142e385b60b8a247c1750fbd069674781a4810f021c56a4145879a051c0a28bfc879b321c693814318310b9e7b5853901f61a4a148c3cd115d084604d876e804b01942478c05004a0b9c148848f03d2276426088a51096312c30184d51fa61ccc3548c4b0c061bcc10889ad04e244a445c829f114d084616b8211106d135662689d8891f00946c0839b81861bcc41b4127846a3632012c29103e61fa410982e7107a130401281b5174a049c10d8c0104ae2292012c29103e605c41ff821313b20b9c19084c109aa123c012885b008d084e1cd82130f15135614882e722323fc40f98c290efd00964ec88b31096312c10381af09e234242af85db09c200944b444998bce1262173c291084e01945fb829103d23d0c00084d51f1e0e0489b82e7162113560f48f431b021d6c0f984d509a605c43f485b91622302c173c0651f3d0a4603284ff05220b9c588891d070117d66ad8d26896712cc14a44ff852213fa1cdc2330462))))) (q (q (q (ReplayFast.packedGroup 6 0x7c406cc0b909ce07a406c8b6d03360ca45ba40dd83aa0eac56040d9973a139c05c82c9031e065427e8b850072070c32d86630cfa1ad410480d902ee022406e8be7163a419c2de859681bb2e1411880b9059622947fa8bcd0216082c06e8b0284170b2c6fe904517e62dcc27c82fc841308c459a8ae716a20824122827908b2082a27ecb9d017213f4573803303364064194902d0e31154e1b083f489cf02e42738b9d09fa0b2404481f7204e154c4a785b5170a2ef42b78b028b6b02e427e8089059207dc813894f03360ca43c2456f82822c422a9c089129e00cc5738553170a2d5c24b856f0335154e16490670c62398227ec5531569139e05c8ae709ce03640ea803907562b0c56d8abf15be2b8c0fb823b092e13f40e9862120a1139e05c80890592139c813894f07e9165e0b482028b2312d4312458b891600e42b5c1c30cc61ad43a44553875607521d4c06d075108be2cd8279045d150e1f38e56845f35fc117407384f201cc4db453d83462cb2278c4e103f9070624a8327094d03a60618e0301d23dac0b28349014e0b9a06ac4f106aa0d7406a8f991881035601d802f89e20d547cc853d005e140465282390aa500be27883551f32150c6dc80b90a7a1214255800103ce33ac03981ef1ad600bc09c816302ae057c6528579006a2bac0e081c71a1e042c32d86630a1a386431d89b701aa09dc059821d005601d43ae402f890a079c6758073017207042618ca51a7236b401a81c70cc618ec4c68da700ca00ba0e0c1ef1ad6079c67580b9083e0c841978dad199e36540e0865b1c32386c4db83a504f2369c5028d0e8a8713c41aa8f990a7a150c652856b09f613f46d38d0f0b1640e46658ceb00d21c2c32d8e19136e163e13b875a8b17033c00080b902ae057c0b385791d5200aa2b5c70b0cc21c9c3a9855383de35aa2a1c5010a7b13c41aa83591f3236ca287cb47164113c62788c5309823e643c544f19f32367c1af8dd709e2367c2808cb11ba2042c01b84830a1e332c81c806919da070c32d86631c3218ec4db82771a9208cc4c68fdd1b9602d43ad8d14805f4004827802f01fa19546654525889216d4217450f8272059c6be8a9d04722fea278cf991b3e0d7c6eb850f1b3e14046588037090638dc17886b70cca32c46cf8a9d09e1143e7cc8d9f06be375c2808cb102ce35f45de82391ea20c8420f450182c61492279c23b13b513c60f78d7c89ab0eac27844cf890a133a071c3ab01c5130e1d58722887f0eac29e4291865e140201fc03f0521015e2f980568773154c1dc43cd85d221221a2c0a5068909fe0ad83ab0da5093613f824c841b08346184369859220220a4c0a102420cd40a486450da21bb41b485db0e5d067e0cf81a1034621120a2c145079a30840a08c8e81df17d421f8a19149203bc49484c11e1a25ca21fca1914921824260881f084e291c0d8886d12e6138427984c30e610c761db83b509420c721cfd00907ce11ac592839f214a0322109c54309aa32fc7cc8ca9087e150c65c850f197a32546378563203e07bc109454399723e6465483291979143e7cc8039195114061b690a289ab32f47cc8ca9091607cc64a8c0d20d6197430b8c6f203232e2267c35d00de3fbc3b184ab06ba2c44205820e899b41dc367443f887e303225fc07b000200ec371841f0b421e4225cc39d048a00b2238c36d208510ee25a83e721563674010839f0a1e11842dc8ff08777439459f83790bda0eea20fd10f17a6013c0288790883b381c2c8816508590eae0f783ab05920b2c3798b1d228d100e0628fe8875701047eb81ef03e60eac1eec1631c2d0eae2f58532875300cc831428d83660a3408d82b58366000415a8ba51d52026c2d04397910a3c3c434428d81be04ac16481b3051a0a4c3138075056a360a149c0010b9d0a3648b816501c2037c0d980010526029c2fc85a10d0205941648dfd04322f243f7846908c21444042828c852700040b282c906920a4c6fe821917921fbc23484610a220a362a1828c872337f42a3429382563a7c149428d9c8237f410c828d0a223ee45bd435182620e7a196c99910190c560de9029010a27c2171c0310e7d0afe2528180831b06340cb811a8523014c1968066805b3e646888d1b005a197430b8cc519f6406468c402d9a3611fc5aa87211f9241ac85f8d11005a305c64283310e46038c03342298a9a15aa071c403009e003c071815b0af108863e8831e835719c434d82b081df109c1c24093844206ac0128f990576165409c80ef16d235545b28d3509060a4415f90ef183e00cc11484711a8a35440b88f490876353c3a4883b0d5a1adc35986b119ba1b6431586f90cce0d4404a8093083a107c26784cd06da002c8a683dd0c0e116426d8d3f0e020e441d48658857f00940d5822101de0a446a98f991a6a35540cd82bb01320afc1af83551aa2351421285b502ae057c0b19123164a39c41a5834f06da2b1c2c785d9191a353c2548d3f19e6141417142bf9f3206ac0778d35004a3554213859503ce337401c84ad07b61ae2148c047057605d4408829110223e6469a8d550906011c15d90ef183e11c47a08dfb1f820eda148c09b01323d7429a81730a16205a077c221035600947cc82bb084e0afc044809b013212e4408831507fe10944008f5d1e660a448798e671a420a6c85b83810622) (q (ReplayFast.packedGroup 6 0xc22092c437086612ac1aa833912ba1b3a089c32517e903e60188b0681ef3a747ba81b70c2219f42bf40618986026c0e3405b80c2016c3e3876e814b08cc715400f80ca003c052837e801f0dfc02f8129001e06cc070811b01ee0004015819101321e840f281b30252003c070811b01ee000401584271ec6112407c828d0846049435b813101321f2c19981910f420a6407d871d0ab6042c6db811309ce21242fb827510b605720cbcc9f064e32920aec9d313b63d644e141139616295c50e8a5f1eb2290207cc1290366003c070811b01ee00040158099025211240d9800f01c2046c0c881250846109c00087a101f20db435b85bb05121f2a07cc129001e03840d9811b03221e847b1812501f6000411181dd01f21f2c0f58df681f33d8c094800f01c2108c09281b30226046c07d822303ba11242138d9d033203e446c883d056a156417240f9a1de22fc3aa400f8002003c00c80f902ba1dba094c05903660dfc052800101c2046c28f80f71351038600080e1022e04a2052c1b30002065c02780a5113d0d1e000805f00b204a20eeca6f1482288453b8a7510ea0f0c0ee431980020dd4029812885cb149c34e83470b2504c619f8570824b108c00081b301fa1c5c06f80e10cd2013c053831d1d4211a42a790f08227109c299401f8262228400f896f04d6259a00fc96f10aa04c445081a7024a0b9416686a70d4218cc39b801f0c2202ac4bc808d11f2109c48e898712fe1ff44c1401f92ce04c4450885513020f2c4bb81a705ca0b3435386d50c961a8c34181250f4e17d418c801f022625f422189870c1a0aec189914f0b95110e1728442822704c445082e50782449200fc96d0262228409288550f4e23e4073811301a6007c3b1897d033e25fc1ff854b057a1614306914b0a4e14643e7909712f625ac4c1908f05fe3dda18cc98102622284172831911f2039c069819f056e10444c343198262228442a8981079625dc2fa82e5024a0c644c38443804e25e218cc60d18060ffc76a42e590aa04c445081a7024a0a6417286a70e12259c61782a7055223e44c380250c1a109c63185870f2639b460189810a1a145c1ff860b0a1e3b0c867844285cb04c445082e5130504c64c18855024a25bc0d68131130218442bf83ff063223e41468427123a1f144bc898712fe13247894319824a15fc1ff81b712de182442a87d1130e1c7c4bc897f011a048442c82a712cd04c642a896f0c6e25ac09887ad04be259a098c06512ee25bc09287a7077a25f43bd84ef12ce097c3a483190c461ea409888f88f5303f40d98ad3025118de48b812482630a9c3e1412592de260c42a87a90fc6042c0988981024a1eb2098c7a9130625bc42a813112f20eac31b47e39142019409847d190aa3c244bc47c38d1225e23d4c96f0f52261231bc37b12f504c6098898512ee25bc4bd8855130612947414131930a25dc3e183cf11420f0c4be83c91302260c3018979019a25bc07e910d036e21543d3811b00be016406887d106ea0674094811d026604c447c913112fe102431b47d181fa0ed43118378819b03f40db836d06e203340ce47c592de25b4898829f084e261a3e1c98312de21544bb898503ba1ea613689668c870ccc321479f91ce465c4a5478b8f16230412f88ae8f23242414e89a28f1709ac13289908f03275c85a8aa88ec70a8441945838b0616b479e402d843e08d401647559376005600a8751842608ac0164015845a00523a4c96f130625ec2378854873f3bb403340b981720e7a21dc0b9087514ee05c853a852702e414944bf817212fa196c0b90659107e05c841e80ff02e403f42218172088239fc0b9159d0c7e05c831e8e5f02e449c472381721f8a38ec0b9104511d605c84748e3302e461b415d81720572382c0b9147119ee05c867a86ef02e41bb47018172309a379c0b911b512ee05c84ba8da702e43c846b78172289234ec0b9134d1a6605c87d08b7702e42dd469781721fd22d8c0b90b6114c605c85308aab02e42aa468181721e0233ec0b90e39015605c8054816302e4058467781721a72334c0b90ced195605c86688c9f02e432a463181722b1a313c0b90c9d17ee05c8e128bf302e431340c9817203222e7c0b90b9d15e605c85788a4f02e4293419d817206722fbc21f0466320463c832518f517ae10f82331901176e11a8212815302e45118021015117664ec84a5137516d60d380ae8b2f004470a456f807a380a27ec3291699139e05c8611064201642b88e9f09fe3f7c18f87f6875706b426f80a1137e0d32094c0b9036604a217ec0b900be1fd2165c13901ce0b248a9853304250b2646e80d31385044e079860b0782044a122d0fd12bd071e0008834800709e411284850b3e12b415886970d36386433081db0006071a105c239006a1a62104c2251ca507567018a3120b1067e0cf8f99192d067e5ba8c9b065232620cdc19b033e262c155899c833f0ab415389f48337244447e82a91229063e4458887099221d2099c05900be04ca05cc18f1ec602e20cac55f0425063e19880b882ef067c42785f681bb016402f802a81b304e43cf40b981ba02e40ea83ab15b502e606e80b9011203645818af916a22db410f81771732398206cc0d903e202e404480dd173242f45f98bc516a208ac73040dd89fa037427e80b9011205dc46783f482ef) (ReplayFast.packedGroup 6 0x387436c809b22f2005c5ca404f80a2013c13f40998172002c047811301322fac05e8b0100720a245dd877502c217345c1859b09e502f6047800b17d6044c01b8289177601ec29c8baf021e2fa204cc0bd011e044c01c809917c102f60478113017a00e411d40bd822600e404c40b9801600e405c4099890e026205cc113090e05fc0478ae115b202661af86f70829002e00581e3022602f404c8af10e16196c70e8ccb013701ec03c81688133026420181e28133044c04780bd17462e5427d91790db21cd404c875316ed02660f180bd01322bc40898b9522f21b7436481e5164e46145ae8b908133044c05e8b9522f21b6439a84fb172e02647fd8b9e813308fc089400b817a044c0478ba30902078c219816302ce2bc45bb859b047a002c5ca81d11c59002e05e811303c6059c5bb816315e2023c5d1823d0272002c593822f168a026c04c817502ae057c05c80cf172200ac8c280550d8e2c4c5c686bb0549002e11e859b086e10cc01a8ec50e72196c3318661172a387431d87270a86036c3a98b910016376205ec1e3017a0c8420f84c304e60ad41948bbf0986023c167812516110b3e047803705122fc215ac08f17c22bfc5dc8037051109ce20f86e3097e003c1b8837c817b023c05e8be103c6044c2808aff006e45ec1448bcb01722ee205ec1e300760f7405e808f161209cc57b81311c8a421a139c11303c601ec29c8af304e62c1205ec11303c6023c01b917b017a2fc45e7828901722efa0f1c17f03c62b22144c1311c8a0bca0f1c17f15ae05fc0898039017a2b720bfc17f0226078c01984810ad508b6144870a82ff05fc11640cd886e10d45378a4114ce0db40668135120108b615a8b9103c6044c16c836517360b945ca83e7045a145c5a2422d8226078c15a8b9105b20b945ca8365173608b4330872707ce10cc16784c9154108b6760822d07162d12172d17922fe1b8216cc1c9172e0db45c68273173d0ad609481e2854b10dc21a90c684eb0d741b18b90824f01bc21b843306b645a40934273886a10c4193855d0ed240420f1c08f03c62e8c0bfc17f1ec5078e047827282ff023c0bf81e3174609ce0198be1011e044c11dc0bd17e1078e190808f02260cac5d98bf104e62f820bfc33102fd060e39d86c282ff044c2408321086e10cc21a843104762e7c019817f03060d8c12487af17621ab43588bbf1c36199c18384550c3a2fa41f381e3039108ee1908113047600cc0c18249017a4604356423b82261204190832f171a2e5c11d901084e7404423d823b8aba386c38a81c083fb035c12441e386f62a020e4c43714cd060e0bf83210226121c3d78033011e10dc21984ed03921acc5f88bbf0df20d8c20a836d03062fa20e4c113090e1ebc019808f086e10cc27680bd0d662f845dc86f906c610541b68bd903070f9c535417f8642044c019917b179e02f45e54169964e46145c840bd886a10c405e4127886610c41ad916c821f0c9427680d78c32404205ec3290a5213b2047c5f503e6044c0f481f11dd6023c55e8ac9158a08ec0f1837f15ae196c70e8f51230a0c8c568836d1595023e08985f51dd607c40478b7717022d6411a8f5106522e1a047c11303e6049c2fa8eeb006212240f881e904761e3c33186b5011e02f41bf8385021e0ad482d8b6315ee158406b410f889608ec25a8f9506da05a40878af107122bca087c141121102f608981270f1e07a432d86d922f2387405e408f8f1e196c36c8e1d03d2023c8bc80bd96622f2c8c2843b1771023e068878f0cc61ba432d86d9047600c40f881e9086a10c48bc80bd1ea2023c19483d50ac22dba05ec2b508762e52047c78f0cb61b648bc86610d1a1c9c70c823b006212240bc8183030a0b647a88329079e1a2c7ec852308b22cdc036899b017a0a940878f0b011d02f670c80310bc205fc0bc8183030a01b40ec899b054a0a7c04780af0c5e18b405e8e770c2607f40e4827281af10d42188141021a0f5431e80d6824f17d40f98113024e3bac0f881e904ea2b2401882b484eb07a40f8827505ca0bac0a38ad10476456213acad917760d5c13a412783e217d40f981131dd60dfc1b68339024e2e6c5d78f51064a2fa219cc1f103d20b94175814715922b2c11d8f51064a2b72175cb77158a2d641b0899685cb0b945bb8ac51646121c1b083a885cb10cc218859d08321bf433281e384761e3c0f18ac88513199437e427580620ad413a8bbb16660a245c142b5964e2e445bb828985121bfa13ac7670d5a398470e823b06762df20e3c37d15d211242aa41138226071c5724113822607cc5fc41c782262fe45fa82b5178e20e45d381c704e90ad615a811317f220e45d3847117ea2b9483a866317ca1ad480742b597ea2ed40898bf910722e9c151c3252022386c3568b18851338fc8c2427589161eba10ec4f9043909262418af483bb0c841bf413186aa45ba089cbf502262b940988ba706c63fbc33186b505d6071e1948be48263044c5728031090a2fd40988bc704922ed458f815d892a10dc21a804d0386420c187413182262b94094c437162a45fc367411382263e645d34113824a2f1c03d811306be2fb43d98e4d01722e2c1098bd5153a196c36c916a822704945e3807b0a722ed40f781e717162cec08984ad0072121421b843505de3c1c35c86ad0546386470d89b7000e))) (q (ReplayFast.packedGroup 6 0x123408785bf0b5205d434c40e9896a123460884d6819b12d4005848d2326000430785a902e6149a041c00b1576020c1b6810306f603342c880e8819b03345d680cf17b9033604c806f06c60332074c00b157603a40ee4103886a10c454c808306da0dbc081800b157603a4068806f013214640bc85d7086220fc09a88b70bce1cfc0ee836311be27ec54281cd9002159a041c0e900162aec04181cd09a220fc09a8507207e3a540fb40838106002c0378099086e10c453683630b220772041c08315d201bc04c84370896112402a85550bea07741b18a6683bb0264037803317a22d4c5f08bf1017639ac806410380162aec0818e31039b10dc21a8a888207002c55d8433086a0db457681cd03aa040c54b41d5886a10c454c410386420d0c1f7837108961bcc3ae81031f0107360e6800b15760db4576843508620dec54c41cd80162aec21b8435039a38c452641cd80162aec219843508620dc41b68aed14c2298c1f7844b08461d7407341c780de02641b1836117d503a600580e9007a419c2868e0303aa416415c828d0a6504a66028e0281d314340de803d01d1049e2858fbc81f3001c8ba40cf813201bc019832503f901be067806f064203e2067cb9f00de2e5c1938b8d024e026406786f50dfa387433281291fde2e8a094cc4500a62e6c190800b091a071c2df85b30b5205d41bf831f0a4e08841b683ad09522e448018b94819f01bc5cb8327171a07340938b9b0132002c5d18365019e2ddc094829103ba16b42db80b0825302640948ba283bb002c3898290839b01bc5cb8327171a049c04c8b9b0642002c2198431038e16542df8b7706fe051c1b681cd0835071e005832111b241040e39006824f01bc190800b024e2e8c2de88d9172e2e7c1938b8d200e3f9c0e3c4ff070907161b68053038d049e03781dd00de0264093812982522e42093c127172d05ae219843512a629ec046888c824f0db45c680d7864e2e7a037c05101ae17d45d1809900a201bc06b816b038a049c0aa843308622a7c5518425100505562188a72824f01440aa80d703d600040e2809900de05ac578800b08622e6c84e8db50772141c0938b9123122e8c1b28a7283d70e040e2c09900de014406b816b086e10cc1bd84270bea2e8c0f18a9314d6132454a416b95e210dc0b5837b14ce10dc21981c5127e250c2fa8ba306ca13245cd8421128907160058437028605040468b9b16ee21fc2e085f5231a22020b5c00b086205ac49b814302822e6c5778b7682d7002c218816b12ae17d45d1836509922e6c4ac85c116ee08e4485416b801610c40a18141011a2e6c5bb88910b8217d48c6889282ab035c04c8435086205540b5895514fa0234447416b886e10d41bd893d14d2023443d415581ae014421b8433086a05540b5837b08462a420b5c433086a10c4556842514fa2ac42fa918d155d055606b805100de2e6c0e28171086e10d41bd81b50bea29a40aa816a81af01bc04c8433086a10c406b8a6114c6290c439808d125e078e211812d036a05aa06bc0d7013229040e8c871011a24b206bc43101ae2964219842314ad035e0288099086e10c45cd80d703a229441b68b9106b6291a0e8c051173601bc04c8437086606d40b5812d149e0db452281cd86b62e4206bc051173601bc04c800b086e10cc06b8427036a05ac0c9812d149e291410683651745035e0288b8d00de427404c800b086e10cc2188a6514a21ffc284812d039a123406b41cd87721f720e2c3ff02e20a6404c85e1086a10c453e8365155e223c89e8a3482ff0dec211834a824b08e483440f99fbe002a037c09902fe03e40378437086610c45278a51084628fc495808d10dd01be005806f024a0db40e28ba3087a002a0e2c275148103e604c817f001601bc09281c5174612145cd836501a2146421b81790bae3fbc267865b0cc62e4437d836d019e1fec50d897514a62c4c5bb82d31342079435182e3092e26e4593868304da190407c820504810716018800b00de04945cd81cd038a2e420e6c35b06761b3c31581cd230505fe04c832f00dd049619582f880df002c03781139d7e2e32067c4330862051c2cf841a80df033c03780d782262e8a037c0d7019e2e7c808806f024a2e42037c00b0d7a1b243618665086e10cc037833b230a0d041ad8b2708a22e6c0f5907316ee08245a24125896a002c24684351fe218942d485bf0b662e6c0ba8b77028e0e141bf842706de1a6449740d7819e035c089cb9f20221b0c332847920d5035e2fa8ba2819f3afc00540998016033c55b80991d7e2b2204cc1251596026456c8113065e035a04cc12515960ba401c8098824b049470d86ad15ae05a61918b18824b0a9455c411395ae0ca456e40bb8a0a02ec181410f801612347f840db865211f48be916a81af10dc06b40cf819e2b6421b8ad700a22b2456e832901722b2c19780d79482292c1a9836d15a1033e0288ac9006e02645658add017b0c9405cc0d7203902665648c45065e10dc218809915c20a24568829106da12845458ae90892149a04ccad71592002c21a84310b7a2b741948a5514b2112427f8530811f0f4c37386b3163101467ff800b9f320004005817f011e044c219843101322b245d18b9b0b3202e45c886e30272014420c822d15e102e61ac916680a310cc218813902a2056c20c85790dea) (q (ReplayFast.packedGroup 6 0x2464372406f865e394200bc01700122ec41978007009f10fc2618ccb009e3e02028c4350862023a019c43508620f4c21984350dca1b9c36c86b3071a114c1784017802e130c0034017800e01040718329001210d42188067065e2c6435986e707a2158c5b0400980660144004801680670a8c00b40099c361ab40b48033000e00ec0048bcb15fe130c7ed4033802e01bc019408397c207b4598406f802e02f41918b190d5a386c028c2a51635005e0288b97173e0c9c80886bd0d92001c04d8009172a0004665806f15e2013c00b406f80a22e7c589847f006a0572004c00b1ffe00240378b96801301bc00486db0d760a940288b12801301bc0058437086610d48b5838f071a00240598457061e1afc373808306420c9c58282f901ad020e21a843107a6042c0039025000e002c6f98af080df10dc219843500de0c8c041838f071a001405c4083886e10d436d8e110d761acc1838309089e4212037c0830d5a386c0374083886610d4041916b01760e3c1c6800508a60bc4190800715fe2d3c020843f0986038c16140838db61aec037c2a5162d001e037808301d2036c0038aff006702f45ee4007800e03a406d809900de00cc21b8433086a0c8c043838f071a02e600484531bce0c22043c06f01d2036c1918099006610dc21a86db1c221aec359901b060d001e07480db0016021c05c80070896033c041806f15f602f45e740e9810e02e4003844906da2ba4058829081b7002c04380b9000e112c0678083013201bc0198af3175a2eac06d8bb0819f0f9c592872e8173020c05c8b05013201bc04180b916020d8457f80e90652290205cc09900de03a405c8363000e021c219837f06de0db406781031f8a300453886110a96040433b40cf813201bc07480b906c6001c5108083086a29ec53f81e3019e24d2093c2651f6903a6003843706f617d40e38a668173021c0378437017203a45ec8be9065202f45d7836d149503a6003800b010e12d40748faf00de02641b08143126502e604c806f006610cc21881c717d62f845f8812723364032043c099010e072405c833b1c3a1ab4388806e8173021c0e4808300de0264219843117762bdc0a184170df21acc3884087810601bc04c808702aa2bfc5dc835706761b2c70880b922d62f2a05cc09900de0d5c19d8e1d0d5a2f741f483eb000e020c57f81e30892112c037800b08fa1cac19083250af22eb418f8c4501710556003808708420ffc037809902aa0d5c19d8e1d0d5a41c404c806f06ae00cc00585190bc217741448a790cde29d20aac007010e108404181e307fe01bc04c800b0a3217740bc81850bae2bdc0aa8bc306c624cc53c81410b4a063c7fb874c82ab01bc21b85f502aa07345254155800e021c21085f5001612340418af7089610d4820871916c6015c2a5810d02362392043c00700de02640058433086a021c1ab8363178612342de8a972082152c38c4007800e055205cc3e9075a149429340078132001c04684311109001e04c806f0862001c49b8363086e250421a895501060e1419085f506222c245d980b917e1033e04c85e1028605045d780cf1d9d049e04180991612050c5f54007810605e40c285d70862001c0b88299024e071c43b8a2121220b4a093c083000e07c40b84007800e03e62fa8384800f0e142198431153e462c19083ff027201bc04c800b0a3217842ee843508621094003817314fa2a0c543831101f22f0c337847d0f5d03e604c806f006610dc21a848304921ebc35689b101f22ea2003c42523160c841ff8139010602640378033086e10d41b683e7024e120c1b182490d5a386c4d8800706122bcc1768baa824f020c037800b0a3217842ee85d708622c245d980b915460e64553408380de0264041812703d60d5c1b18bc303aa17d41be41d5824e020c0f581c900160264037835706c62f0c2de8429085e07740ea816502ea123431c8263062e0eea0f5c12702a90776093858c82d7383405d4127813210dc2198127001e05ac0ee887d127e023453541dd82d6020c21b81dd02e6299a0b5c16b06f6077609381dd036e002c38f81eb0a6603de2a580f683d710d453741dd82d6020c037809900160d5c1b181c91786108441e84f682d7049c00781b7010601bc04c800b1faa05ac2778e9d0bce11347f3808706ae0d8c5e141c980de02641ab83611775049e041812706f607240b9c06f01320d5c1b185f51785049e041806f0132049c1ab836306c22f0c5dd8ebd17722df40b981cd86522efa0b9c00b0b7a020c8398b4b091a10d48c98fc31fce1c6420e8b2b0a9609e45064127810e05cc041812701cd05ce21180e6824f446c0da85e50899021e2198a708107021c04180cd0015043e3ac800f207503364f780cd0a6615fc7d780e6819b109c75280e6810f10dc2188a8b0106021c0e3836d021e03342188f7713f5043e1b6837106de020c04381c7019a03440058431021e3f541f98345100e17e4093854b007a264a093c431150a002c28c81790bae073446f410f86da020c04381c7019a10cc21883b3076a17b40c883f9153d040e1d988eb0769033621a843114f9021e00584b501d2123404180cd0a16387c7ea812707e20fcc0ba84990d3211d41b790fb223200447ba8025010d033600584b5019a03a624685b309ad0336005808301d20dbc06681d5096a) (ReplayFast.packedGroup 6 0x405c033804f00d201e402187f7006600d485f83290cb634c466c8e19095e3a6413b81f31a7607bc68e8cc904722bac24b862119e21dc410e406f9f3211fc665807900de130c0328043217e196c70c8b751a62336474c81ef04ee17c468e406f9f32332c85885f500de01e403481ef02ee059c6908cdb16ea11fc6988d3b199234bc24b804d02d2196c70c8e1b0cfe073c0398e99061a12740fc827d048d05a685f8bef0085059e23f89330f0a2d0c6988cd91a76339c5d0827703b619ac70c82ad0cb6178a0b0c9f7143a097c4dd415d91d209ac4eb415b947623b445a826d11e10556270809f0f7602b4319873105c213d43018a3c82a7068c0d6884c82a3226c1358924826b117423485490a6d04c6164819e825315343ec4113823e3dea087c4d1097a1bca084c19f0466445a082c0590d2d03660ba82110d2102c607389510085016e2fa805b01de170c0ba851d0b7a30e40f98a5d03a21eaa040c0e72132010a02dc3210066016c77588be80b716bc2e185bd0b7202c4247805b0a9e401a02dc5b90b5e1c02023c5e70bda17cc7c886548067011c02d810906420bd469a837f006604146aa87f706da02046a2403382120c841bf804706420bd469a803906ce354c3fb836d1a8a00cc6aa81f303d207c460f8cdd1a4a3c143a386cf04ee18ac06c8ba0806712ac266833d162a01a40198c1e8213043c415410585d213041aa835f21de35146a8807b0dc605fc139405b8002011c7fe8ab3070a0e046a98d350fee17d423e8d55022643bc1aa835f007635146a8837100f61b8c5ae816702ae057c369813900b6010c6928579020a1efc084876d016633cc11389f282272acc0238ffd0fee2dc2087c0471ff9043613689d682070dec4438103151a29d41998a2f021a003c4a6808d035a02842ea8ef4821b23a4517810d118a09c433c8aa88207040c517410d86f60434081c299020625342138349124104361bd8a8d0666043435386d51e62007a086c887035a0b32081c29905560a745558693142d04060468fcc80130dd400440ff842a26ac10c40e9806a08e436f40e3916a132445c40db890a2c42021c0431f323222021c04301c6324a021cc910b162ff402180e906aa322c06d827281db0cbc0e24043991e010c5fe8f990aa63222021c1f30086322464987bd191d010e198804281c717d407140e98f0a0ca464640e399223bac644847d03e60f343908663191a1ad480540df80021174233855081b70cc46058c88806f00dc3fc40d7828a24ca067c3c91f55033607981a7060102f67808c50817701941bf40b983121a12053c5f503ed029609a850b21ad026e60d832918450066008801900fe019a04cc2330bb5021e04d850d056e086c0638217010e17cc12e408783de143415b821b0042085c3ad8e310b822f5c04385b70b7e16b40de86510ee60d3c377806504f6081c04c40878a1a16dc2d681bd010e14b40538c250ca1021e053850d050e170405c8f8d073a03b4248845f08ee02ec01b82550b6e16fc2d682bb056e419c10d80b30042006c18f81ef1672042c08d81b7049e011c04380a50f2e1e146d540a5a2b611b486a8143014902ee2f9850d056e086c009801b073d02e671882b70eb5029e15b8fec8137143415b821b0026381204ccd511aaa307c2678d44811f226c44b826d112900ae15d80930a1a00ac10b821b01fe419c17b4087869e316a015c12b1e86024c28681bd036600ac06182e700fa173a015c1e70f41009601282bb0055020e7028013209d00ae04180870056024c6148346810f020c0ba852d012607dc0d980df010e1f6c7a081e102a60a4a043c52b0a5a14da041c06101250016002824c80ef00147044075800a194a02ac005030d0146002861e8083001432c40378b6e16b4293402b8fd2170484e400b8c1a1712004c31d0635001e50782d711110016005802b08fa00e47258005000e00245d68017177246140988082805700145ee400b800a002c5cb8491000a00240038bad00562e5a019c00100de0cbc01d8032800b01040038005002f01ec29c4005800e01040028017006e01bc085805106522efc14481f317e101060048041002e0ca45d840418012001400b8051021a2d8200bc009000e002c00b8df3171900ce2d08ccb001e0c641be4017802e001c000806f007600140688b5f173e0bec32d8e1d01361dbc6654017800e00cc00540058012001c0058005002e2bc45798033892200ae1958e26802f001c00b815b0056046483f402b800e056c7244017800a005c003802b000200cc020815100aa1f1a020c0050056001c7248033800e002c03a80770eba17ec6fe8f491be6026c5ca816b168900ae0158bef000d00ae00b80070082002c21b843102c614ec1ba80cd1515005e00481130015001600480070016001428580170082387c01980870056193c04780fd075e2de40b08d788057001c0208001018a043c015408f800e002c2858e1f0082002421b807500f601dc03c81290c9e17ec1d790a716922ebc5948ba906a64402043c1b7036a35e2019c007018a021c019815b1be1021e0038001018a0104053918a8067001c019819109a900ce003800b0a16387c0008041033a17ec38d8104802f2c14194800700122bcc037810b00a100160048007086610d4218801715f62bcc037810b160a0ca401983d3000a)))) (q (q (ReplayFast.packedGroup 6 0x28b40d68009034e0a6476d822913aa1a8c500915d0d0e097c87b8a98804727545168885004e28545538819103a002400287870d4a1cb434f868f0d4e18cc2bd81ad0992008c2d190230a42146c26d84dd0156195c045867503b23efc1424075929622140048027142a06ec516888511fe1baa013c009145a221400f89d5013e182401388e704d63ed2013c28d12960a9c4098edc801328bc004815d13ae097c0798a028013002454d80e1155201d43538709004e2a8c1df81d4804f03845548009021a009c89780ea804f038455480750d4e192c351873d0c0a04340048a9b004e25344438dd313ae1e0415381ab07fe108406740e1821a0194013894d13ae0a9c0048a9b14b6038455183bd185903860818027129a275c153810d110e06dc07080050c9202340ee4103821a00240818aa30c2205cc0328a5b200e15c47ef87f680130024086c02702450026004854b1022040c25b8aa282072aac0138411129900264438027129a0684554860500ea1a9c3848009036e2a8c22280af881e0012004c0af001203ae0328a5a8013009c000832101fa017c0e8800902f102be55480750d4e1c2430280af0e2e2a8a070c027129a221c0d5871f07fe033e5508513000902be4438065019e296a03ac0270a7a2532013c887145e06b403a8aab0c020384474800f1546009c1ff84450e0e37fc0bf80ae81c3275c517888700ea03ac555407581c2296c213807515462aa41e48a2f1552043479240e181c2019447440e181c22a8c21381110f0228bc55589d71f2e1a8439b82a9000a063c5508423123a17940818ee6822328bc0708aa3084e2aac4eb8f970d4e1b54308891d06f600145508a8d1dfe007a070c005145e275c1358f2502f6044c5554027945e221c0078aa3035e03840d9860b000a009c5508401088a1c3435481111556221c30591290552275a088c8870e9e285c09b9128804f00140078aa301c206cc096816d004e044455540278532009a09bc29b13ad04460028111025a04dc4a68a1703ae076c55181ab145d044600281111d4a2a8a088c13d129a04440c2413d910e06bc046840f145e04f4222870703bb37fc78b801e83b7221c08f81d70e96182c51741d7853a28ba0eac79b154506ae443800f129a06ac0ddc08d000906ae443813d1dee007a0aec10d155104f63058605154615fc5544111853204448928a2e8247039c3f080428227110408890b7219e009445d41118002038402c8065031a1ea403a85fe81e3047c13581a3054e03c4100828305a217442e981fb022503ce48b815c814744ec00f4075804a30e46c582bb10d501c63068d6280ab039c3bb804280a3182402a86a5225203cc0d682c1013e01d413e805080ab37fc378405180a218bc37840518c1218fc3788dff0c661a943989129058206b404f80f300aa09ac051805100e239dc27886091fa6008c17084c7136e125c338866d0d36185c15884a7027a0f1408840a38c1218b434f87291e2e44a47e98023011a06ac5864055813e048a020c37b017500160dd8a41000a019446e4005803e288402089f9000a09ac4e140058216001408381d70c9901060028a7304ca391c0028a7307c621d2002c1a9058229d430481d503b627e413280f105aa1a8c353869f0d0e39dc020861108723a7c43a8a6f04a63dcc0ff801f09c2027c746800500a9010673b86d501e206ec5208a7514ee0f1c2a082691f460dec53384df008215dc05190db211e21d2051c1ff01463cac7ce800583a6001408e82971421076e0ea810b0cf2041c13d41d583aa29dc138803283ab19e44a48032837706ec53a8a77094a21d451089c30a5e138400f41bb938606ec48b89f9144221d40d68a750c12097c16a86a70c661bc400f41bb91ba06ec51089c304d6019a0ddc3db084e29e443a8a21138603ae135817f072901f603e808506f100263ac862701d6031400440d981c206cc75480d88197170406581ba83a303841ef41cf80aa1a520e6c121011a3f1c42c86450ba21bb41f241c984e2289a0e3c09f034242444634155834202340aa41c19c06038482c419d98c20d8c6d840c98ac634f201fc19d01920d4201ccf99007e36ec01c81c1009e084c5a68d5e838337a41948dec8073071c6348dbb007237a46f6832903820d846f580ed1b8e125404b89ea838337a46dd832900721f7c0e082ee838f31a46dd8de91bba37b483881c18d5e185c66890191abd00fe0328ded007e36ec6af832f1bd2025c6e384fd136a084c1cd802c807f357c190803f1bd2025c6e38ded038e070438a8e1b0cfe334471783a5093a0e8425c8de0838f121489541c5852a128c25941bd8ae227620d3c60d004a3ac20c7c4070ef1061e2e3805b0b91005600a82350ea1061607081b302d905fe04f801e82eb282c0ba417980421daa0bac9b3053e2692070c00f00ca000402c87c70706038204bcfa1012e00ca089c2a10225036e1ae80da819b0f1406641738a9215ca0b5c6810e4505a6145867a829310240a4416782ea0a3a098c4130f3901e601187bb0e52022473b8f1503ed01ce10f8c7080df01bc49940679266039c033406f81ce04c2033c2c9008500d647688f304da22e2017c6e303e600d47cc8ccb00f200ec6db8d491aba34e466f802f0e4224cc32d865f1c32199c0f78b8f1a5100d603783211f3211fc01d8ccb2002) (q (ReplayFast.packedGroup 6 0x8c15b80f880b700940ca81330c1a004407185cb010e010c02d822b039633d2041ca99152e10144a3405b804a0654099860d003a1944293854b0022038c2e5803300b602e429587d307f2001437180830035016e14c80e7010203942f780430d56034c0b386a311ca1a1c87b82b7026d0046099801d01c61834293854b0ca20654296802500b602742e5857f089a021c3c581890afe039c00281ef00360bd4702808306f6033c008824b069605c204ec60d004a14b40998195003a016c2e080a5000a10841ff80e30a4e063c32880f3013a15a41998e5706d21fcc12f89e510c627fc48989e71de23bba04ec03b013902960ce811280b704cc306801d0a4e152c2a48651032a0094434892313da28a40d082c501ea016c2bf80f3140e10840028a2b024202941bd8a270012028426f90e6814b287480387f7046207d202dc15d01010076295852d004a18340c2801d07fe04142bf80ad10d2248c51388d101e218b4368805b05fe029450e80cd187a28a2052c52b0a5a00240568869030a289c0128923003a0ffc078862d0da23b44199805b05fe2d9c09980a5000a31542048a2a81e321a40888004815b009400e83ff020a15fc0bb852d0a5606145b381330c1a172c04382990012007c2f981950c120b4c34f8e77015a214c43c88471e56074c226818903162dac12d886501e2218a056c01d07fe14b4295818516ce04cc30685cb0532002400f809f015a040400240ad8a5a14ac0c28b670266183400e83ff0b960a64004802512761e6409e8e0e803b002400f8197015a008c00e8396815b05140cb852b0a5a002400f8185023a21a451381a1013e052c05681590c5a047c09086d1141228ac76884210c85052e08e88690376051208ec145032e14ac2968009003e0614012860903463b74353869f0c9639dc0d288791e56074c0a68089029e039c3bb819f02963abc043811d16d621920a7c52d0a5606145b3857f01e6170421080051b3a15a20a6c1a3032a053c0a68f19108e0474432857f0b82310a0d2c145032e002476e86a7037639ba0a2c1970a5614b40048185004a214c491893b0f3206b430482d31c1e1a9c36a81451da1065e295852d001206140ca8025032e214c491893b000a0eac12f826b1226245c44c4197853214ac2968009003e06145b38195054e21a45138197034a008a0cbc8690f0600140d38a2a832b04cc295852d004a1834484885f135a065414c829d134606740c28b67139600242e583ff032e1e0c00289d3034f28cc088419d8ca2149c1b481df031d065e4ea885f003e06940044195804a242400289ad00123b74353863312e2217a0b5ca2d14563e6c49141678f9a230209bc8cb01a6246a099c5ed11ad03e61e0813301f200940b3889881f3110407c81331e1e0ffc30685cb010e06c430582d30d461a1c0128eb3026e059e3448004826f246c489825f21ed04ce0128791004a044e14d82a71235031e0c680c682230684088410d800e1362084c5a90b0503be0618390818f01640de405b803e3bec513405590960152003c5f503e203e407781e9018e038c09b857113b2016c004896110ba001c301810d084e240a02dc0ef03d2031c07181370ae2042402f800f00b23aac0b382031d4a088c02d410981c615c407789d9021200cc1e788a9108622d415f889c821327641fe884b02b60afc3f388a881df038c063810881c717d4775833f09a612340d980f906fe031c2de85b3089a062c12b80e31d4a22943fb80ef03e6006a071c5a90b6612341b9819d02d5031e07c813301c6031c10c91030a2a14447dc88a5107a07c4089413381c6031c10c846108d611a410a8e41034e17d4803813308c207a40f881c4818f030c06385f501f2467459c40e38bea065c08380f90cf2065407d80e2832b03e4083867901c6003c0ca419781f2041c33c81b701c506562b7811a81c720b4071417d82fa45320c3c7ab04ce1f52082c187070102962a59143032e06448a583fb014903260ca8042812f025c2ae80c88003000408240d78002035a06ec00101b900fe000803e839300044d441bd80020bf2099c001026506ce000832c8357000455241a780021c120cec0010d31065e0008312831f00043ed418780021f3a0c2c00109c905fe00085a082f72a3c0e488e282f300cc7cf878d06f6220c13d890500120eac83288e282e31ed41b28820819f033c1d8416da1aa065c19183291959058e062803d03a23f6a0aec78b11a227b413089ac82a3058c017414586ba001209ec365000904de3ca81bc825b021c299410580be06dc08241138c1e061a088c08d1ea5043626087b701dd04260f88d80820704241188239008503ce1988fdf0ae103ae47d824481cb039c3cf804281ab035463240e38f1a00ca070c3350399035e2c48304812f00cc86180970abe067203fc2bd040607d200dcbc116ce2f0423184b50bea0e141b6836f00021fdc0f8801b0e1e1d5a00dc0d7007a006403f834f003601640b780e481af05c40a28851123e24c41b588f680ff01fc7c040cf8466087c641407f823200f4000807f06e21a5a055c0e311b9023e2be808f04de0542045c5650e862cb203acbc101ad009e1f3907d15f9008e4ea8027142a022c54f8075004600940048a2d110a06b414d8edb0d3e1a3c7be82291401022e011860d00ea00940138a15110a) (ReplayFast.packedGroup 6 0x13c75388051ee9013e00580070c1e016423285c70aee1f04210844b084e037c004801f09c20b1c1bb892713b2264429f890910be27444e986030342027c07a812100ed002e00580071e76183c2e585cd084e3a8c027907f1c920422027c60f1d46002c0038f3b084e013c2e585810b9a016429a810903ee124404287f100e9013e307804f1d46002c0038f3b1e821e0c2e68059084e40046f984bb20ba00143628b92809f3a94027800b00b205e2027c00b00b220b2005c1f11d4a002c4168427008a0a64091808102ee0b34352872d01ce010c058805b003e44ec026cf5513b1012e213820700cd01263278cca808b302c001403f80061d9475d80428063010c10980c90ac232d2015c1b700560044063402b836e18440b980210056401c02f80f30afe245c0078a5f0062046c0c680bb0ae23a7c4cc807f019601f41b44031801e165a015c0f701fa0fb42624027804e108472b84270b8216f401f40278b82009c06c8092804f009c2e0802b0b5616f4597803e805717042de802b006200fc25e808503ce3cf201fc6e303ed00c6015802707020dc41c28fb100ca018c02e81b90629009e01385c10312064408785bd03ed009e7ca819107020dc4369842b0701006e1b78d9d08420e0200cc9e10992277a00bc2bb00b1000e7cc80071a76126c0018139005e306c0188017008605040a1813f1a3a079466c806d003233c405a822b1d82196c331865f1c3a18a4333801b1a6237dc5c48b150996009c2a2804d0fc9006e69b80ed1a5e0b6c30d804d199100667cc80071a76000c09c802f1836006c69980170086050468e81e519b212b40a180190b1e266a00ccd331a6e19cc70c86cd0cb63b041158cf10a2e0e2c1ec801880373e6424d80071a76000c09c802f1836005c0218141027604fc69c80b70035009e036865b0cc6386470e8629215a2c5404884e3017a1d1200dc2df1a3a079466c84ad00622d6c8358cc9037e196c24b845b233e140c024804b039d005e7cc849b000e34ec0018139005e306c0138d370036005a013c02f1836009c0f28cd9007e34cc06281d1231d00fe0038d3b095a34e401e803f09360b7c835865b08b614147018cf0807f125c6644027800e34ec0178c1b1a7207dc66484971a3a00c401e83df01ce070406280bf023233c4699810f044a14143108d30802f051c68e81e519b212b4835820f0cb616642058e190db234f44cd827702c6419c699839319e1000e7cc849b004e306c0f78d1d00060544017804302be055c11c8579039202cc3d8400383de34740f38cd9000e34ec24d8d391a6e167c0018cf11992125c01f801700f634bc02280430472082c3a090bf04ee34cc32d82431fe501160618837009d00fe68e8d3b1a6e167c698882505ba03a4712866b0c2a010c392827709f2419c33287610bc5009e7cc8089004e34dc00d803f03ca34747cc80071a76167c018849b1a7241ac72786630cc2197c314869b0cce02543af806b09d63ed415982af0472103411282770086419c678403f8112009c00d8031000e34ec50f8cd8804f02240038027008a07dc0b28033006202240038d39007e24cc07688bf1a5e12544f5855b1d2a025a022c033000e126c69c803f01da13442a188bf1a5e0d9c69984950746060c183403f9a76036c6984027800e34ec8bf86cf0d8600cc044803f06420cbc697805306ce01140028df7004e34cc1d28cc8808b00cc02180451a71014e69c84950066010c1838b1507420e8c6988d3307ce448c022cd3d0ae2238201fc033008600c40038d3b007e34740f28cd906fe0d9c0298b0f0089014e0448d3b1a6237dc58a8e291fd501161bf8367006603b445f8d2f0616332201fc089000e34ec69c8299024a07dc32d8e1b1c3a15d469880ed09a2150c45f8d2f06ce34cc24a8bda80330064698401d847e010a00cc35d0fd5004600c85f90986001c008837f06e201140414011800e06dc01e80190bf215e4261800f008a0f7c062837f000a00741b88c5b1bee03542b1803f1d3e00440d5842c807f3a5450989d8803b15c41b8810c8033006400e8ea2803303040c985e906fe00fc1bc801901b900fe01e8053036e045c1bf836d0892183c2f381930986011401f80838dde001201fc8d9107a401c01f83b680e3028419b405b802215c2005c01100150166008800700e1009616489328047210c21088dd116204447458efe803b06240c881930cd2046a008c52d004a18340998195003a00442e08023014a067461540238022170429681330c1a007429385490ca206542958025004604bc08140238a960164019855b01ce03bc70f8759021603cc6778d2300460f5c68f832f11550166079805880470c84011405982ba019402c816100470c7c0fa4011802214b4099860d003a149c071854b0a9219440ca852b004a172c14c80870046057402d806500b2058418f82f50bed016e0688e1f0eb2027402d913504be094202dc05b04be28044ff82371225016e4348a2d02d6191c3818ec30011008e099801d01c618342e58299004a14b4293854b0a9219440ca852b0a32016c0688e1f0eb202740118a2b13da202c15b8a08804714b4099801d0c1a149c2a480250a96004407185cb00b614ac70f8759013a0a6404190d30045027601e80d6810700940ca81330c1a0074293854b0022038c2e580330106))) (q (q (ReplayFast.packedGroup 6 0x7bc42480010bea01140028db70386198c35a8233064200241788ca50ac6328a004c8491b6e070c32e861700121e140118c0680132ffc65282e318d500067b18000800f07040164003800a000c118821f19f90006004800100220e12000c009000207bc002801900c200ba000c8490012001c00280b9031a36dc0e1865b0cc6386435a8015070a06dc009875d002e440c08180cf03ca0034007800b057a09dc0008069136d0036039800d181d005e0028099002e0074001803f06c6026a00ac015001200a400d8eab0445006e0028029003204b404c4015801202e4002805b0ae2266474f8385036e003c3088679002618c410c83a7020500267cc80251672009c004801b03ce07bc5e9841f002a011c2b680fe8037001c6db88490386198c35a801b2162001c002823311aa230c29c816c8013009c8588b390056001c6db88490386198c35a80090037000c019900d2211002659c8005070a184433c85730012006c4134027800a00a41188233033e009c46a88bd013205b408390070aae127c01b4027800a00a41188233033e07bc10f8031070e009c63c8c7f0652209a018cb390ae2417413b9103020e001c00282310466067c0f280310f0a05b409a900680632ffc65381bf18e500ae01d81e703de2f4c09480ff00290066118801880530fd400140278bd61e92011c77f20321df2010cc1306c6340200ec0990065006e5bf85f70fed0066119819e802f026400e8d5e802b040c0024009a206151a002c9ad000a0024304885f0036006400b800b069a44a447682650cf2066a002c6a70c66217c00c8015002e002c002890f139204440114005802a005c352872d0012006400289330bfa00a2002c00910be3c24002401b802a005c005801b008222e200dc01b0032217c01088951e12237200dc0170036276400c885f0016278c45a890d004e231c09889c68037006400a885f002e002c00d89e3121a0dec46389cd0d4e18cc08889c68037005400b800b0036019445c401b8042006a014c37b120d008603280148037156c00b800b0032217c44a8f090595006600a801706f6005c007800b003222e401089ce8033272c300801910be06b484991288033005c0078015001600644e689cf13821324014801b12c900a642f89cd035a05ec76684e112c9006600b800f0016006445c80219392005c00589e310be27a41d589d904ca19e44ce4019853e217c14c8017001e0054005801908e626945db89e907562764132801b0cf2256a00cc017036a0064308812b1ece3a7c8898f9102e613a432884b121be05a200cc85f001211bc42f89d9002e003c0d688ed040e438c0388029011205bc4584015802e00544ec800900160064015802112d1006600a89d90012005c005885f0062006442f89631e1223d2018c01513b2002400b800f003e008642f8021002d00562ad885f0012005c005801514be045425288b9001e243c01880eb02aa2722018c01700160054004885f14be12940d689a112d10056004860910be005489486a50e5a028c4dd40158ab6217c00481ad002e002c15580151206003c46a8857159a258200ac55b10be002400b800b022a129400a800f030203aa00ac85f0012005444e401790be27540d78009003e138400b89db0fda001200bc009003e13844ea81af002e27643c48be300ca26ea00bc9ad13aa016400b829912123b5405789d4804f0a6402c89e3055605d4146890c804b40ec7c0401b90be006c14c89ad0bea06b403c89ad001622e433c899d04ca0eac011401b935a182400584e10036027c894913d1f9a1a9c264835d0daa3b44011c37b139d006e4218861035213241404019935a182400c8385001e00ac00d84c9038e24ca00dc007035a138489e829900f21b5a00cc09f09c2006c010802310ae111c00c89c48047008c4d640218036027c27089ad0042008e2da86350fad00864d686090016006c2ad809f0b6a049c3168e7709fe3a340108679131d0086264805113b9006e46e84e1135a016c0d68007117202ac010913c802b0e14005800709c22764301801b18761ccc35489ad0f7242348948015040e00d4010c29900f1006e05587e710ad00560a981ad001e210a009c01300422ce40bf80110235002e005801500ca004200ac9bd0017006c00a800b0086016c416400b8016016c1ff8427004a42643f0804d12a212943bb8841022a20b41a685a70d4e177c4578899101e08f404540158036002c21083ff084e0dec02d801500aa008c037819f009a42640228027011e03840bd40238036109c02a837b0016108401189d9009a010c103808f02f60a9c0a48a368047006c213805506f6002c21080230086081c047817b0292009c4d6826f11a5009e13682711161008e213837b00164264022808f02f609b4138802307f90056005805b06f6006c22583ff0c1e109c14c85c1004e015415b801513b226b401886050fc244a4353880f011e0eac48340158b8202a400a402780b6012c00dc06500160dfc013801b0b621704225860f084e001408d805b01f6015c0cc9037002a2764484885f011a061a00dc0271f32002c00d85f30b823ee400281ef000e1e8c62d83f711c20352013cf9900b2002c003844b0c1e109c0278493004e01940298049005e03ec1114053800e002400287a30ad2035411c85d8809f0164003846513fa) (ReplayFast.packedGroup 2 0xf41188f99043e17d419080a70012000c01087848013419c3e48dfc800f0004198800100ca0034004800500020114118801f02b622f4425809f000e3a5400582591166181c0be881521e5001e01e80070009003600480010ae2156c0f78005008a087c190800b16ea343c60a82e31985002e7fc83e08013)) (q (ReplayFast.packedGroup 1 0x1c00c8f9906420174004800b16ea000a005c05d07c2030c0e44009800a01141188f99046a17d41908009186a00e436083631add002600280450032) (ReplayFast.packedGroup 0 0x28001008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23110 : (runProg 6 (evenMask 217) (s23110,get4 s23110 0) p23110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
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
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h42 h68 h82 h84 h86 h88 h90 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u104 (R u88 (R u68 Z398 68) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s23110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4594 u42 42) u102 102) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1236,(R (R Z5634 u42 42) u106 106),Z1236,Z1236⟩,⟨Z2350,Z6892,Z2350,Z2350⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z237 65),(R Z4882 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1465,(R Z5807 u102 102),Z1465,Z1465⟩,⟨(R u49 Z2546 49),(R Z7104 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3559⟩,⟨⟨(R u79 Z551 79),(R (R Z5104 u90 90) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1770,Z6155,Z1770,Z1770⟩,⟨(R u49 Z2927 49),Z7586,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3758⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5490 u42 42) u87 87) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R Z6515 u108 108),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R u127 Z3151 127),Z7711,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4662 u42 42) u106 106) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1291,(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),Z1291,Z1291⟩,⟨Z2377,(R Z6978 u92 92),Z2377,Z2377⟩,Z3335⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4959 u42 42) u87 87) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1506,(R (R (R Z5844 u42 42) u106 106) u120 120),Z1506,Z1506⟩,⟨(R u113 Z2634 113),Z7129,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3615⟩,⟨⟨(R u15 Z622 15),(R (R Z5139 u96 96) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1818,Z6306,Z1818,Z1818⟩,⟨Z2983,(R Z7635 u92 92),Z2983,Z2983⟩,Z3813⟩,⟨⟨(R u15 Z760 15),(R Z5522 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2189,Z6562,Z2189,Z2189⟩,⟨Z3198,Z7746,Z3198,Z3198⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4733 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1311,(R (R (R Z5754 u42 42) u102 102) u106 106),Z1311,Z1311⟩,⟨Z2454,(R Z6998 u116 116),Z2454,Z2454⟩,Z3437⟩,⟨⟨(R u65 Z437 65),(R (R Z4984 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6054 u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2753,(R Z7297 u83 83),Z2753,Z2753⟩,Z3649⟩,⟨⟨Z688,Z5168,Z688,Z688⟩,⟨Z1897,Z6407,Z1897,Z1897⟩,⟨(R u63 Z3025 63),(R (R Z7657 u92 92) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3863⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R Z5551 u90 90) u102 102),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22)⟩,⟨Z2249,Z6622,Z2249,Z2249⟩,⟨Z3222,(R Z7782 u108 108),Z3222,Z3222⟩,(R Z4408 u90 90)⟩⟩,⟨⟨⟨(R u68 Z182 68),(R (R Z4825 u72 72) u90 90),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1397,Z5774,Z1397,Z1397⟩,⟨(R u113 Z2527 113),(R Z7030 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3493⟩,⟨⟨Z496,(R Z5027 u102 102),Z496,Z496⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6095,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2815 63),(R Z7432 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3706⟩,⟨⟨Z714,(R (R Z5421 u87 87) u90 90),Z714,Z714⟩,⟨Z1942,(R Z6459 u92 92),Z1942,Z1942⟩,⟨Z3087,Z7688,Z3087,Z3087⟩,(R Z3978 u72 72)⟩,⟨⟨(R u86 Z1059 86),(R Z5583 u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2304,(R Z6683 u108 108),Z2304,Z2304⟩,⟨(R u63 Z3244 63),Z7842,(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4614 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1256 u17 17),(R (R (R Z5656 u42 42) u96 96) u106 106),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2357,(R Z6898 u116 116),Z2357,Z2357⟩,(R u63 Z3273 63)⟩,⟨⟨Z247,(R (R (R Z4887 u42 42) u72 72) u106 106),Z247,Z247⟩,⟨Z1482,(R (R Z5817 u42 42) u106 106),Z1482,Z1482⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7108 u92 92),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3578⟩,⟨⟨Z562,(R (R (R Z5108 u42 42) u90 90) u106 106),Z562,Z562⟩,⟨Z1787,Z6163,Z1787,Z1787⟩,⟨(R u113 Z2943 113),Z7591,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3762⟩,⟨⟨(R u79 Z742 79),(R Z5509 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2096,Z6526,Z2096,Z2096⟩,⟨(R u127 Z3162 127),(R Z7726 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4670 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1295,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1295,Z1295⟩,⟨(R (R Z2395 u102 102) u106 106),Z6982,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3378⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4968 u90 90) u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1513,(R (R (R Z5850 u42 42) u106 106) u120 120),Z1513,Z1513⟩,⟨Z2700,Z7136,Z2700,Z2700⟩,Z3619⟩,⟨⟨(R u79 Z646 79),(R Z5148 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1832,Z6315,Z1832,Z1832⟩,⟨(R Z2991 u42 42),(R (R Z7640 u92 92) u116 116),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3826⟩,⟨⟨(R u15 Z764 15),(R (R Z5532 u90 90) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2203,Z6571,Z2203,Z2203⟩,⟨Z3208,Z7757,Z3208,Z3208⟩,(R (R (R Z4344 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4747 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1350,(R (R Z5758 u102 102) u120 120),Z1350,Z1350⟩,⟨(R u104 Z2494 104),(R Z7004 u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3455⟩,⟨⟨(R u65 Z447 65),(R Z4993 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6063,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2767,(R (R Z7333 u83 83) u92 92),Z2767,Z2767⟩,Z3665⟩,⟨⟨Z693,(R (R Z5173 u42 42) u106 106),Z693,Z693⟩,⟨(R Z1918 u102 102),Z6415,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3049 127),(R (R Z7664 u92 92) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3874⟩,⟨⟨Z934,(R (R Z5558 u90 90) u102 102),Z934,Z934⟩,⟨Z2259,(R Z6654 u108 108),Z2259,Z2259⟩,⟨Z3226,(R Z7803 u108 108),Z3226,Z3226⟩,Z4422⟩⟩,⟨⟨⟨Z194,(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),Z194,Z194⟩,⟨Z1404,(R Z5790 u102 102),Z1404,Z1404⟩,⟨(R u113 Z2531 113),Z7036,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3505⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R (R Z5039 u42 42) u106 106) u120 120),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1712,Z6110,Z1712,Z1712⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7448 u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3730⟩,⟨⟨Z718,(R (R Z5430 u87 87) u90 90),Z718,Z718⟩,⟨(R Z2001 u40 40),(R (R Z6475 u92 92) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3096,Z7693,Z3096,Z3096⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z5598 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2327,(R Z6691 u116 116),Z2327,Z2327⟩,⟨(R u127 Z3250 127),(R Z7848 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4522 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4630,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1273,(R (R (R Z5673 u42 42) u102 102) u106 106),Z1273,Z1273⟩,⟨Z2364,(R Z6959 u92 92),Z2364,Z2364⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z270 u22 22),(R (R Z4898 u72 72) u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1495,Z5823,Z1495,Z1495⟩,⟨(R u113 Z2575 113),(R (R Z7115 u92 92) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3591⟩,⟨⟨(R Z587 u4 4),(R Z5116 u96 96),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1796,(R Z6251 u83 83),Z1796,Z1796⟩,⟨(R u113 Z2953 113),Z7596,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3773⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5514 u42 42) u90 90) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2107 u42 42),Z6539,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3166 127),Z7733,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4702,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1299 18),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6987 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3395⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R Z4974 u90 90),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨(R Z1525 u22 22),Z5859,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2727 113),(R Z7149 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3635⟩,⟨⟨(R u79 Z657 79),Z5155,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z6331 u108 108),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R Z3013 u90 90),(R Z7644 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3831⟩,⟨⟨(R u15 Z768 15),(R (R Z5538 u90 90) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2235,(R Z6591 u116 116),Z2235,Z2235⟩,⟨Z3213,(R Z7762 u108 108),Z3213,Z3213⟩,(R Z4375 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4758 u72 72),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1364,Z5764,Z1364,Z1364⟩,⟨(R u49 Z2510 49),Z7012,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3462⟩,⟨⟨Z459,(R (R (R Z5005 u42 42) u96 96) u106 106),Z459,Z459⟩,⟨Z1629,Z6071,Z1629,Z1629⟩,⟨(R Z2779 u22 22),(R Z7397 u83 83),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3680⟩,⟨⟨Z702,(R (R Z5177 u42 42) u106 106),Z702,Z702⟩,⟨Z1923,(R Z6438 u116 116),Z1923,Z1923⟩,⟨(R u127 Z3057 127),(R (R Z7678 u92 92) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3880⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R (R Z5566 u42 42) u90 90) u106 106),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2263 u42 42),Z6667,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3232 63),(R (R Z7809 u108 108) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4446⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1413,(R (R (R Z5797 u42 42) u102 102) u106 106),Z1413,Z1413⟩,⟨(R u113 Z2537 113),(R Z7070 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3522⟩,⟨⟨(R u15 Z518 15),(R Z5054 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1736 u42 42),Z6131,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7568 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3739⟩,⟨⟨Z722,(R (R Z5462 u87 87) u96 96),Z722,Z722⟩,⟨(R u104 Z2007 104),(R Z6486 u92 92),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),Z7697,(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩,(R (R (R Z4024 u42 42) u72 72) u106 106)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5605 u96 96) u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2338,(R Z6703 u116 116),Z2338,Z2338⟩,(R u127 Z3256 127),(R Z4538 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4652 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1285 u90 90),(R (R Z5708 u96 96) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2371 u42 42),(R Z6971 u92 92),(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3324⟩,⟨⟨(R u86 Z281 86),(R (R Z4914 u42 42) u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1500,(R (R Z5839 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u49 Z2608 49),(R Z7123 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3601⟩,⟨⟨(R u68 Z602 68),Z5128,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1809,(R (R Z6282 u83 83) u116 116),Z1809,Z1809⟩,⟨Z2965,(R Z7626 u108 108),Z2965,Z2965⟩,Z3799⟩,⟨⟨(R u79 Z752 79),(R (R Z5518 u90 90) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2130 u106 106),Z6554,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3194,Z7742,Z3194,Z3194⟩,(R (R Z4164 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4720,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1305 18),(R Z5748 u96 96),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6993,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3417⟩,⟨⟨(R u1 Z420 1),(R Z4978 u90 90),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1536,(R Z6039 u83 83),Z1536,Z1536⟩,⟨(R u113 Z2738 113),(R Z7166 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3642⟩,⟨⟨Z671,(R Z5164 u102 102),Z671,Z671⟩,⟨Z1892,Z6346,Z1892,Z1892⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7649 u92 92) u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3848⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5543 u90 90),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z2240 u108 108),(R Z6611 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3217,(R Z7767 u116 116),Z3217,Z3217⟩,(R (R (R Z4396 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R Z4814 u72 72) u90 90),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5770 u42 42) u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u49 Z2518 49),Z7025,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3467⟩,⟨⟨(R Z483 u42 42),(R Z5010 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6087,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,(R Z7424 u92 92),Z2806,Z2806⟩,Z3697⟩,⟨⟨Z707,Z5189,Z707,Z707⟩,⟨Z1932,(R Z6451 u92 92),Z1932,Z1932⟩,⟨Z3068,(R Z7683 u92 92),Z3068,Z3068⟩,Z3885⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z5570 u42 42) u90 90) u106 106),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2295,(R Z6675 u108 108),Z2295,Z2295⟩,⟨(R u63 Z3237 63),Z7813,(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4876 u42 42) u72 72) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1452,(R (R (R Z5801 u42 42) u102 102) u106 106),Z1452,Z1452⟩,⟨(R u49 Z2542 49),Z7097,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3540⟩,⟨⟨(R u79 Z543 79),(R (R (R Z5095 u42 42) u87 87) u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1761 u102 102),Z6146,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2912,(R Z7576 u92 92),Z2912,Z2912⟩,Z3746⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z5474 u42 42) u87 87) u102 102) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2029,Z6499,Z2029,Z2029⟩,⟨(R u63 Z3127 63),(R Z7707 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4036 u72 72)⟩,⟨⟨Z1141,(R (R (R Z5618 u42 42) u102 102) u106 106),Z1141,Z1141⟩,⟨Z2344,Z6711,Z2344,Z2344⟩,(R u127 Z3263 127),(R Z4550 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4596 u42 42) u102 102) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1241,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1241,Z1241⟩,⟨Z2351,Z6893,Z2351,Z2351⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1470,(R (R Z5811 u102 102) u120 120),Z1470,Z1470⟩,⟨(R u49 Z2547 49),Z7105,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3566⟩,⟨⟨(R u79 Z555 79),(R Z5105 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1773,(R Z6158 u116 116),Z1773,Z1773⟩,⟨(R u49 Z2929 49),Z7587,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3759⟩,⟨⟨(R u15 Z737 15),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z6519,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u127 Z3152 127),Z7722,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1292,(R (R Z5723 u96 96) u102 102),Z1292,Z1292⟩,⟨Z2378,(R (R Z6979 u92 92) u116 116),Z2378,Z2378⟩,Z3341⟩,⟨⟨(R u15 Z320 15),(R Z4964 u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1507,(R (R (R Z5847 u42 42) u106 106) u120 120),Z1507,Z1507⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7132 u108 108),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3616⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1820,Z6307,Z1820,Z1820⟩,⟨(R Z2988 u42 42),(R Z7637 u92 92),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3816⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5525 u42 42) u90 90) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2191,Z6563,Z2191,Z2191⟩,⟨Z3199,Z7747,Z3199,Z3199⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4737 u72 72) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R Z5755 u102 102),Z1341,Z1341⟩,⟨Z2477,Z6999,Z2477,Z2477⟩,Z3439⟩,⟨⟨(R u65 Z440 65),Z4987,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6058,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2755,(R Z7322 u83 83),Z2755,Z2755⟩,Z3651⟩,⟨⟨Z689,(R Z5169 u120 120),Z689,Z689⟩,⟨Z1911,Z6410,Z1911,Z1911⟩,⟨(R u63 Z3031 63),(R Z7659 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3864⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R (R Z5552 u42 42) u90 90) u102 102) u106 106),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2250,Z6623,Z2250,Z2250⟩,⟨Z3223,(R Z7787 u108 108),Z3223,Z3223⟩,(R (R Z4410 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1398,Z5775,Z1398,Z1398⟩,⟨(R u113 Z2528 113),Z7032,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3495⟩,⟨⟨(R Z506 u90 90),(R (R Z5029 u42 42) u106 106),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6098,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2826 63),(R Z7433 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3716⟩,⟨⟨Z715,(R (R (R Z5422 u87 87) u90 90) u102 102),Z715,Z715⟩,⟨Z1943,(R Z6463 u92 92),Z1943,Z1943⟩,⟨Z3091,Z7689,Z3091,Z3091⟩,(R (R Z3994 u72 72) u90 90)⟩,⟨⟨(R Z1075 u87 87),(R (R Z5585 u90 90) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2318,(R Z6686 u108 108),Z2318,Z2318⟩,⟨(R u63 Z3247 63),(R (R Z7843 u108 108) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4616 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1257 u17 17),(R (R Z5660 u96 96) u120 120),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2358,Z6899,Z2358,Z2358⟩,(R u63 Z3274 63)⟩,⟨⟨Z251,(R (R (R Z4888 u42 42) u72 72) u106 106),Z251,Z251⟩,⟨Z1490,(R (R Z5819 u42 42) u106 106),Z1490,Z1490⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7110 u92 92),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3582⟩,⟨⟨Z565,(R Z5111 u90 90),Z565,Z565⟩,⟨Z1788,Z6166,Z1788,Z1788⟩,⟨(R u113 Z2946 113),(R Z7592 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3763⟩,⟨⟨(R u79 Z743 79),(R (R Z5510 u90 90) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2099,Z6531,Z2099,Z2099⟩,⟨(R u127 Z3163 127),Z7728,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4672 u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z1296 18),(R (R (R Z5733 u42 42) u96 96) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6983,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3380⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R Z4969 u90 90),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1516,(R (R (R Z5851 u42 42) u106 106) u120 120),Z1516,Z1516⟩,⟨(R u49 Z2706 49),(R Z7140 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3620⟩,⟨⟨(R u79 Z647 79),Z5149,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 Z1845 104),Z6319,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2992,(R Z7641 u92 92),Z2992,Z2992⟩,Z3827⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5533 u90 90) u96 96) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2214,Z6579,Z2214,Z2214⟩,⟨Z3209,(R Z7759 u108 108),Z3209,Z3209⟩,(R Z4364 u87 87)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4749 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1355,(R (R Z5761 u42 42) u106 106),Z1355,Z1355⟩,⟨(R u104 Z2495 104),Z7007,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3456⟩,⟨⟨(R u65 Z449 65),(R (R Z4995 u42 42) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6067,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2776 u22 22),(R (R (R Z7338 u83 83) u92 92) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3666⟩,⟨⟨Z694,(R (R Z5174 u42 42) u106 106),Z694,Z694⟩,⟨(R Z1919 u102 102),Z6419,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3050 127),(R Z7665 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3875⟩,⟨⟨Z935,(R (R (R Z5559 u42 42) u90 90) u106 106),Z935,Z935⟩,⟨Z2260,(R Z6655 u108 108),Z2260,Z2260⟩,⟨Z3227,(R Z7805 u116 116),Z3227,Z3227⟩,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4857 u72 72) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1406,(R Z5791 u102 102),Z1406,Z1406⟩,⟨(R u113 Z2534 113),(R Z7058 u83 83),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3517⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5040 u42 42) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1733 u42 42),Z6118,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2870,(R Z7450 u116 116),Z2870,Z2870⟩,Z3732⟩,⟨⟨Z719,(R (R (R Z5436 u42 42) u87 87) u106 106),Z719,Z719⟩,⟨(R Z2002 u40 40),(R (R Z6476 u92 92) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7694 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R (R Z4014 u72 72) u102 102)⟩,⟨⟨(R u86 Z1111 86),(R (R Z5599 u96 96) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2328,Z6695,Z2328,Z2328⟩,⟨(R u127 Z3252 127),Z7851,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R (R Z4526 u42 42) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4638 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1280,(R (R Z5687 u42 42) u106 106),Z1280,Z1280⟩,⟨Z2368,Z6960,Z2368,Z2368⟩,Z3317⟩,⟨⟨(R Z271 u22 22),(R Z4900 u72 72),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1496,(R Z5829 u120 120),Z1496,Z1496⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7116 u92 92),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3593⟩,⟨⟨Z588,(R (R Z5120 u42 42) u106 106),Z588,Z588⟩,⟨Z1799,(R Z6255 u83 83),Z1799,Z1799⟩,⟨(R u113 Z2955 113),Z7604,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3774⟩,⟨⟨(R u79 Z748 79),(R Z5515 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2108 u42 42),Z6546,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3175,(R Z7736 u108 108),Z3175,Z3175⟩,(R Z4154 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4704,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z1302 18),(R (R (R Z5737 u42 42) u96 96) u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6990,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3397⟩,⟨⟨Z406,(R Z4975 u90 90),Z406,Z406⟩,⟨(R Z1526 u22 22),Z5915,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2731 113),Z7150,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3637⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5158 u42 42) u102 102) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,Z6335,Z1871,Z1871⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7646 u92 92),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3832⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2236 u108 108),Z6595,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3214,(R Z7763 u116 116),Z3214,Z3214⟩,(R (R Z4378 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1366,(R Z5765 u120 120),Z1366,Z1366⟩,⟨(R u49 Z2511 49),(R Z7013 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3463⟩,⟨⟨Z471,(R Z5007 u96 96),Z471,Z471⟩,⟨(R Z1630 u24 24),Z6078,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u86 Z2788 86),(R Z7411 u92 92),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3682⟩,⟨⟨Z704,Z5178,Z704,Z704⟩,⟨Z1929,Z6443,Z1929,Z1929⟩,⟨(R u127 Z3061 127),(R (R (R Z7679 u92 92) u108 108) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3881⟩,⟨⟨Z1023,(R (R (R Z5567 u42 42) u90 90) u106 106),Z1023,Z1023⟩,⟨(R Z2264 u42 42),Z6670,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u63 Z3233 63),(R Z7810 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4862 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1416 u20 20),(R (R (R Z5798 u42 42) u102 102) u106 106),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2538 113),Z7072,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3524⟩,⟨⟨(R u15 Z519 15),Z5056,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1737 u42 42),Z6135,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7573 u92 92) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3741⟩,⟨⟨Z723,(R (R Z5464 u87 87) u102 102),Z723,Z723⟩,⟨(R u104 Z2009 104),(R Z6490 u92 92),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z7700 u108 108),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩,(R Z4030 u72 72)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z5606 u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2339,(R Z6706 u116 116),Z2339,Z2339⟩,(R u127 Z3257 127),(R (R Z4542 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4656 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1286 u90 90),(R Z5709 u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2372,(R Z6972 u92 92),Z2372,Z2372⟩,Z3325⟩,⟨⟨(R u86 Z290 86),Z4919,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1501,(R (R (R Z5840 u42 42) u106 106) u120 120),Z1501,Z1501⟩,⟨(R u49 Z2609 49),(R Z7125 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3602⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z5131 u42 42) u106 106),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1813,(R (R Z6283 u83 83) u116 116),Z1813,Z1813⟩,⟨Z2972,(R Z7631 u116 116),Z2972,Z2972⟩,Z3800⟩,⟨⟨(R u79 Z754 79),(R Z5519 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2131 u106 106),Z6555,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3195,(R Z7743 u108 108),Z3195,Z3195⟩,Z4170⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4722 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u18 Z1306 18),(R (R Z5750 u96 96) u120 120),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6995,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3418⟩,⟨⟨(R u1 Z426 1),Z4979,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u86 Z1546 86),Z6042,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2743 113),(R Z7170 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3644⟩,⟨⟨Z676,(R (R Z5165 u42 42) u106 106),Z676,Z676⟩,⟨Z1893,Z6347,Z1893,Z1893⟩,⟨Z3018,(R Z7650 u92 92),Z3018,Z3018⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5544 u42 42) u90 90) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2241,Z6615,Z2241,Z2241⟩,⟨Z3219,Z7768,Z3219,Z3219⟩,(R Z4398 u90 90)⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R Z1390 u92 92),(R (R (R Z5771 u42 42) u106 106) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7027 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3488⟩,⟨⟨(R Z484 u42 42),(R (R Z5014 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6090 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2808 63),(R Z7426 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3699⟩,⟨⟨Z708,(R (R Z5418 u87 87) u90 90),Z708,Z708⟩,⟨Z1933,(R Z6453 u92 92),Z1933,Z1933⟩,⟨Z3071,(R Z7684 u92 92),Z3071,Z3071⟩,Z3886⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z5571 u42 42) u90 90) u106 106),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2300,(R (R Z6678 u108 108) u116 116),Z2300,Z2300⟩,⟨(R u63 Z3238 63),(R Z7815 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4482⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4877 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1454,(R Z5802 u102 102),Z1454,Z1454⟩,⟨(R u49 Z2543 49),Z7098,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3542⟩,⟨⟨(R u79 Z544 79),(R Z5101 u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1762 u106 106),Z6147,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2920 49),(R Z7577 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3747⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5481 u42 42) u87 87) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2061 104),Z6502,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3128 63),Z7708,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R Z1153 u24 24),(R Z5621 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2345,(R Z6885 u83 83),Z2345,Z2345⟩,(R u63 Z3265 63),Z4559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4604 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1242,(R (R Z5636 u42 42) u106 106),Z1242,Z1242⟩,⟨Z2352,Z6895,Z2352,Z2352⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,(R Z5812 u102 102),Z1471,Z1471⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7106,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3574⟩,⟨⟨(R u79 Z556 79),(R (R Z5106 u90 90) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1774,(R Z6159 u116 116),Z1774,Z1774⟩,⟨(R u49 Z2932 49),Z7588,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3760⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5492 u42 42) u87 87) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R Z6522 u116 116),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R u127 Z3153 127),(R Z7723 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4080 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4666 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 Z1293 18),(R (R Z5724 u96 96) u102 102),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2384,(R Z6980 u92 92),Z2384,Z2384⟩,Z3372⟩,⟨⟨(R u79 Z341 79),(R Z4966 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1510,(R (R Z5848 u42 42) u106 106),Z1510,Z1510⟩,⟨Z2664,(R Z7134 u116 116),Z2664,Z2664⟩,Z3617⟩,⟨⟨(R u15 Z634 15),(R Z5146 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1821,Z6310,Z1821,Z1821⟩,⟨(R Z2989 u42 42),(R (R Z7638 u92 92) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3817⟩,⟨⟨(R u15 Z762 15),(R (R Z5529 u90 90) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2197,Z6566,Z2197,Z2197⟩,⟨Z3200,(R Z7754 u108 108),Z3200,Z3200⟩,(R Z4320 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4740 u72 72) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1343,(R Z5756 u102 102),Z1343,Z1343⟩,⟨(R Z2478 u40 40),Z7000,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3451⟩,⟨⟨(R u65 Z441 65),(R Z4988 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6059,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2764,(R Z7331 u83 83),Z2764,Z2764⟩,Z3661⟩,⟨⟨Z690,Z5171,Z690,Z690⟩,⟨Z1912,Z6411,Z1912,Z1912⟩,⟨(R u63 Z3037 63),(R (R Z7662 u92 92) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3866⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R Z5555 u90 90) u102 102),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z2251,Z6626,Z2251,Z2251⟩,⟨Z3224,(R Z7794 u116 116),Z3224,Z3224⟩,(R Z4418 u90 90)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1400,Z5779,Z1400,Z1400⟩,⟨(R u113 Z2529 113),(R Z7034 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3496⟩,⟨⟨(R Z507 u106 106),(R (R Z5036 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6099,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2846 127),Z7444,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3725⟩,⟨⟨Z716,(R (R Z5423 u87 87) u90 90),Z716,Z716⟩,⟨Z1944,(R (R Z6473 u92 92) u108 108),Z1944,Z1944⟩,⟨Z3093,Z7691,Z3093,Z3093⟩,(R Z3998 u72 72)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5591 u42 42) u106 106),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2319,(R Z6687 u108 108),Z2319,Z2319⟩,⟨(R u127 Z3248 127),(R Z7844 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4518 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4618 u102 102),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1259 u17 17),Z5666,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2362,Z6900,Z2362,Z2362⟩,(R u127 Z3291 127)⟩,⟨⟨Z262,(R Z4889 u72 72),Z262,Z262⟩,⟨Z1491,(R (R (R Z5820 u42 42) u106 106) u120 120),Z1491,Z1491⟩,⟨(R u113 Z2572 113),(R (R Z7113 u92 92) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3585⟩,⟨⟨Z581,(R (R Z5112 u90 90) u120 120),Z581,Z581⟩,⟨Z1789,(R Z6242 u83 83),Z1789,Z1789⟩,⟨(R u113 Z2947 113),Z7593,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3764⟩,⟨⟨(R u79 Z744 79),(R Z5511 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2104 u42 42),Z6535,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3164 127),Z7729,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4116⟩⟩,⟨⟨⟨Z35,Z4696,Z35,Z35⟩,⟨(R u18 Z1297 18),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6984,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3392⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4970 u90 90) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1519,Z5853,Z1519,Z1519⟩,⟨(R u49 Z2707 49),(R Z7142 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3632⟩,⟨⟨(R u79 Z648 79),(R (R Z5150 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u68 Z1848 68),Z6326,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z3002,(R Z7642 u92 92),Z3002,Z3002⟩,Z3829⟩,⟨⟨(R u15 Z766 15),(R (R (R (R Z5535 u42 42) u90 90) u96 96) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2229,(R Z6583 u108 108),Z2229,Z2229⟩,⟨Z3210,(R (R Z7760 u108 108) u116 116),Z3210,Z3210⟩,(R Z4370 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4754 u72 72) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1356,Z5762,Z1356,Z1356⟩,⟨(R Z2503 u108 108),Z7010,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3458⟩,⟨⟨(R u65 Z450 65),(R Z5002 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1627 u24 24),Z6069,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2777 u22 22),(R (R Z7342 u83 83) u92 92),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3668⟩,⟨⟨Z695,(R (R (R Z5175 u42 42) u106 106) u120 120),Z695,Z695⟩,⟨(R Z1920 u102 102),(R Z6430 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3051 127),(R Z7666 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3878⟩,⟨⟨Z936,(R (R Z5563 u90 90) u120 120),Z936,Z936⟩,⟨Z2261,(R Z6662 u116 116),Z2261,Z2261⟩,⟨Z3228,Z7806,Z3228,Z3228⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4859 u72 72) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1407,(R Z5792 u102 102),Z1407,Z1407⟩,⟨(R u113 Z2535 113),(R Z7066 u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3519⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z5041 u42 42) u106 106),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1734 u42 42),Z6126,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2880 u40 40),(R Z7465 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3733⟩,⟨⟨Z720,(R (R (R Z5447 u42 42) u87 87) u106 106),Z720,Z720⟩,⟨(R u104 Z2004 104),(R (R Z6482 u92 92) u116 116),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z3119 u92 92) u116 116),Z7695,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,(R Z4018 u72 72)⟩,⟨⟨(R u86 Z1112 86),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2329,Z6699,Z2329,Z2329⟩,⟨(R u127 Z3253 127),(R Z7852 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R (R Z4528 u42 42) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1282 u90 90),(R (R Z5689 u42 42) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2369 u42 42),Z6961,(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3318⟩,⟨⟨(R Z272 u22 22),(R Z4907 u90 90),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1497,Z5831,Z1497,Z1497⟩,⟨(R u49 Z2597 49),(R Z7117 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3595⟩,⟨⟨(R Z590 u4 4),Z5126,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1800,(R (R Z6274 u83 83) u108 108),Z1800,Z1800⟩,⟨(R u113 Z2956 113),(R Z7609 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3793⟩,⟨⟨(R u79 Z749 79),(R Z5516 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2109,Z6547,Z2109,Z2109⟩,⟨Z3177,(R Z7738 u116 116),Z3177,Z3177⟩,Z4158⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4710 u120 120),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1303 18),(R Z5739 u96 96),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6991,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3399⟩,⟨⟨(R u1 Z414 1),(R (R Z4976 u90 90) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u86 Z1534 86),Z6030,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2732 113),(R (R Z7164 u108 108) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3639⟩,⟨⟨(R u79 Z659 79),(R Z5159 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1873,(R Z6338 u116 116),Z1873,Z1873⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7647 u92 92) u108 108),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3842⟩,⟨⟨(R u79 Z788 79),(R (R Z5540 u90 90) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2237 u108 108),Z6599,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3215,Z7764,Z3215,Z3215⟩,(R (R (R Z4394 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1383,(R (R Z5768 u42 42) u106 106),Z1383,Z1383⟩,⟨(R u49 Z2514 49),Z7014,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3464⟩,⟨⟨Z480,(R Z5008 u96 96),Z480,Z480⟩,⟨(R Z1631 u24 24),(R Z6082 u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u86 Z2797 86),Z7413,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3686⟩,⟨⟨Z705,Z5179,Z705,Z705⟩,⟨Z1930,Z6446,Z1930,Z1930⟩,⟨(R u127 Z3062 127),(R (R Z7680 u92 92) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3883⟩,⟨⟨Z1037,(R (R (R Z5568 u42 42) u90 90) u106 106),Z1037,Z1037⟩,⟨(R Z2265 u42 42),Z6671,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u63 Z3234 63),(R Z7811 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z4869 u42 42) u72 72) u102 102) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1420 u20 20),(R (R (R (R Z5799 u42 42) u102 102) u106 106) u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2540 113),(R Z7095 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3525⟩,⟨⟨(R u15 Z531 15),(R (R Z5088 u87 87) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6138,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7574 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3742⟩,⟨⟨(R u15 Z726 15),(R Z5465 u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2010 104),Z6494,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R Z7702 u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u86 Z1122 86),(R Z5607 u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2342,(R Z6707 u116 116),Z2342,Z2342⟩,(R u127 Z3259 127),(R Z4546 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4659 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1287,(R (R (R Z5710 u42 42) u96 96) u106 106),Z1287,Z1287⟩,⟨(R Z2373 u42 42),(R Z6974 u92 92),(R Z2373 u42 42),(R Z2373 u42 42)⟩,Z3326⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4952 u87 87) u90 90),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1503,(R (R Z5841 u42 42) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2610 49),Z7127,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩,⟨⟨Z618,Z5137,Z618,Z618⟩,⟨Z1814,(R Z6290 u83 83),Z1814,Z1814⟩,⟨Z2978,(R Z7633 u92 92),Z2978,Z2978⟩,Z3810⟩,⟨⟨(R u79 Z757 79),(R Z5520 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2133 u106 106),(R Z6558 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3196,Z7744,Z3196,Z3196⟩,Z4174⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4726 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1307,(R Z5752 u96 96),Z1307,Z1307⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6996 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3420⟩,⟨⟨Z429,(R Z4980 u96 96),Z429,Z429⟩,⟨(R (R Z1549 u90 90) u96 96),Z6043,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2745 113),(R Z7171 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3645⟩,⟨⟨Z677,Z5166,Z677,Z677⟩,⟨Z1894,(R Z6402 u92 92),Z1894,Z1894⟩,⟨(R u63 Z3019 63),(R Z7651 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5548 u90 90) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2247,(R Z6618 u116 116),Z2247,Z2247⟩,⟨Z3220,(R Z7771 u108 108),Z3220,Z3220⟩,(R Z4400 u90 90)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R (R Z4816 u72 72) u90 90),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5772 u42 42) u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u113 Z2525 113),(R (R Z7028 u108 108) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3489⟩,⟨⟨(R Z485 u42 42),(R (R (R Z5022 u42 42) u102 102) u106 106),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6091 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2811 63),(R (R Z7429 u92 92) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3701⟩,⟨⟨Z710,(R (R Z5419 u87 87) u90 90),Z710,Z710⟩,⟨Z1934,(R Z6454 u92 92),Z1934,Z1934⟩,⟨Z3085,(R (R Z7685 u92 92) u116 116),Z3085,Z3085⟩,Z3967⟩,⟨⟨(R u86 Z1057 86),(R Z5576 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2301,(R (R Z6679 u108 108) u116 116),Z2301,Z2301⟩,⟨(R u63 Z3239 63),Z7817,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R (R Z4488 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4878 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1455,(R Z5803 u102 102),Z1455,Z1455⟩,⟨(R u49 Z2544 49),Z7101,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3553⟩,⟨⟨(R u79 Z545 79),(R Z5102 u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6150 u108 108),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2921 49),Z7578,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3749⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5488 u42 42) u87 87) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),Z6503,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u63 Z3137 63),(R Z7709 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4046 u72 72)⟩,⟨⟨(R Z1154 u24 24),(R (R Z5632 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2347,(R Z6889 u92 92),Z2347,Z2347⟩,(R u63 Z3266 63),(R (R Z4564 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4606 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1248,(R Z5653 u96 96),Z1248,Z1248⟩,⟨Z2356,(R Z6896 u108 108),Z2356,Z2356⟩,(R u63 Z3272 63)⟩,⟨⟨Z244,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z244,Z244⟩,⟨Z1479,(R Z5813 u102 102),Z1479,Z1479⟩,⟨(R u49 Z2549 49),(R Z7107 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3575⟩,⟨⟨(R u79 Z557 79),(R Z5107 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1786,Z6162,Z1786,Z1786⟩,⟨(R u113 Z2940 113),Z7589,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3761⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5493 u42 42) u87 87) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2095,(R Z6523 u116 116),Z2095,Z2095⟩,⟨(R u127 Z3154 127),(R (R Z7724 u108 108) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4096 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4668 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1294,(R (R (R Z5725 u42 42) u96 96) u106 106),Z1294,Z1294⟩,⟨Z2390,(R Z6981 u92 92),Z2390,Z2390⟩,Z3375⟩,⟨⟨(R u79 Z344 79),(R Z4967 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1512,(R (R Z5849 u42 42) u106 106),Z1512,Z1512⟩,⟨(R Z2671 u20 20),Z7135,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3618⟩,⟨⟨(R u79 Z645 79),(R Z5147 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1826,Z6311,Z1826,Z1826⟩,⟨(R Z2990 u42 42),(R Z7639 u92 92),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3823⟩,⟨⟨(R u15 Z763 15),(R Z5531 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2198,Z6567,Z2198,Z2198⟩,⟨Z3201,(R Z7756 u116 116),Z3201,Z3201⟩,(R (R (R Z4342 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4744 u42 42) u72 72) u106 106),Z88,Z88⟩,⟨Z1349,(R Z5757 u102 102),Z1349,Z1349⟩,⟨(R Z2479 u40 40),Z7001,(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3452⟩,⟨⟨(R u65 Z446 65),Z4989,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6062,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2765,(R (R Z7332 u83 83) u92 92),Z2765,Z2765⟩,Z3663⟩,⟨⟨Z691,(R (R Z5172 u42 42) u106 106),Z691,Z691⟩,⟨Z1913,Z6412,Z1913,Z1913⟩,⟨(R u127 Z3045 127),(R Z7663 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3868⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R (R Z5556 u90 90) u102 102) u120 120),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z2252,Z6627,Z2252,Z2252⟩,⟨Z3225,Z7796,Z3225,Z3225⟩,(R Z4420 u90 90)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R Z4845 u72 72),(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1401,(R (R (R Z5789 u42 42) u102 102) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2530 113),(R Z7035 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3498⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5038 u42 42) u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6106 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2849 127),Z7445,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3729⟩,⟨⟨Z717,(R (R (R (R Z5424 u42 42) u87 87) u90 90) u106 106),Z717,Z717⟩,⟨Z1977,(R (R Z6474 u92 92) u108 108),Z1977,Z1977⟩,⟨Z3094,(R Z7692 u108 108),Z3094,Z3094⟩,(R Z4002 u72 72)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z5593,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2326,(R Z6690 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3249 127),(R (R Z7846 u108 108) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4520 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4624 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1260 u17 17),Z5671,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2363,Z6933,Z2363,Z2363⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z268 u22 22),(R Z4890 u72 72),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1494,(R (R Z5821 u42 42) u106 106),Z1494,Z1494⟩,⟨(R u113 Z2573 113),(R Z7114 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3589⟩,⟨⟨(R Z586 u4 4),(R Z5114 u90 90),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1791,(R (R Z6246 u83 83) u92 92),Z1791,Z1791⟩,⟨(R u113 Z2952 113),(R Z7594 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3765⟩,⟨⟨(R u79 Z745 79),(R (R Z5512 u90 90) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2105 u42 42),Z6538,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3165 127),(R Z7731 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4134 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4698 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1298,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z1298,Z1298⟩,⟨(R (R Z2400 u102 102) u106 106),Z6986,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3394⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z4972 u42 42) u90 90) u106 106),(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R Z1524 u22 22),(R Z5857 u120 120),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2719 49),(R Z7147 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3633⟩,⟨⟨(R u79 Z656 79),Z5151,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z6330 u108 108),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R Z3012 u106 106),(R Z7643 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3830⟩,⟨⟨(R u15 Z767 15),(R (R Z5537 u90 90) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2230,Z6587,Z2230,Z2230⟩,⟨Z3211,(R Z7761 u108 108),Z3211,Z3211⟩,(R Z4374 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4757 u72 72) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1361,Z5763,Z1361,Z1361⟩,⟨(R u49 Z2509 49),(R Z7011 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3460⟩,⟨⟨(R u65 Z452 65),(R (R Z5003 u96 96) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1628 u24 24),Z6070,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2778 u22 22),(R (R Z7359 u83 83) u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3670⟩,⟨⟨Z697,(R (R Z5176 u42 42) u106 106),Z697,Z697⟩,⟨(R Z1922 u102 102),(R Z6431 u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3056 127),(R (R Z7673 u92 92) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3879⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z5565 u90 90),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2262,(R Z6663 u116 116),Z2262,Z2262⟩,⟨Z3229,(R Z7808 u108 108),Z3229,Z3229⟩,(R (R Z4444 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4860 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1410,(R (R (R Z5796 u42 42) u102 102) u106 106),Z1410,Z1410⟩,⟨(R u113 Z2536 113),(R Z7067 u83 83),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3521⟩,⟨⟨Z512,Z5052,Z512,Z512⟩,⟨Z1735,Z6130,Z1735,Z1735⟩,⟨(R Z2881 u24 24),(R Z7567 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3735⟩,⟨⟨Z721,(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),Z721,Z721⟩,⟨(R u104 Z2006 104),(R (R Z6483 u92 92) u116 116),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z3120 u92 92) u108 108),Z7696,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,(R (R (R Z4022 u42 42) u72 72) u106 106)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R Z5604 u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2330,(R Z6702 u116 116),Z2330,Z2330⟩,(R u127 Z3254 127),(R Z4534 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4646,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1283 u90 90),(R (R (R Z5690 u42 42) u106 106) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2370 u42 42),Z6970,(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3320⟩,⟨⟨(R Z273 u22 22),(R Z4910 u96 96),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1499,(R (R Z5838 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u49 Z2598 49),Z7118,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3598⟩,⟨⟨(R u68 Z593 68),(R Z5127 u96 96),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1808,(R (R Z6275 u83 83) u108 108),Z1808,Z1808⟩,⟨(R u113 Z2958 113),Z7622,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3794⟩,⟨⟨(R u79 Z751 79),(R Z5517 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2122,(R Z6551 u108 108),Z2122,Z2122⟩,⟨Z3185,Z7739,Z3185,Z3185⟩,(R (R Z4162 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1304,(R Z5745 u96 96),Z1304,Z1304⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6992,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3405⟩,⟨⟨(R u1 Z415 1),(R Z4977 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u86 Z1535 86),Z6031,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2733 113),(R Z7165 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3641⟩,⟨⟨(R u79 Z660 79),(R Z5161 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1879,(R Z6339 u116 116),Z1879,Z1879⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7648 u92 92),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3847⟩,⟨⟨(R u79 Z791 79),(R (R Z5542 u90 90) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2238 u108 108),(R Z6610 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3216,(R Z7766 u116 116),Z3216,Z3216⟩,(R (R (R Z4395 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4813 u72 72) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5769 u42 42) u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u49 Z2515 49),Z7015,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3465⟩,⟨⟨(R Z482 u42 42),(R (R Z5009 u96 96) u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1659,(R Z6083 u108 108),Z1659,Z1659⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7423 u92 92),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3688⟩,⟨⟨Z706,(R Z5187 u120 120),Z706,Z706⟩,⟨Z1931,(R Z6450 u92 92),Z1931,Z1931⟩,⟨(R u127 Z3063 127),(R (R Z7681 u92 92) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3884⟩,⟨⟨Z1038,(R (R (R (R Z5569 u42 42) u90 90) u106 106) u120 120),Z1038,Z1038⟩,⟨(R Z2266 u42 42),(R Z6674 u108 108),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3235 63),(R Z7812 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4872 u72 72) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1447,(R (R (R Z5800 u42 42) u102 102) u106 106),Z1447,Z1447⟩,⟨Z2541,Z7096,Z2541,Z2541⟩,Z3536⟩,⟨⟨(R u79 Z539 79),(R Z5092 u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6139,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7575 u92 92) u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3745⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2013 104),Z6495,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3124,Z7706,Z3124,Z3124⟩,(R Z4034 u72 72)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5610 u42 42) u106 106),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2343,Z6710,Z2343,Z2343⟩,(R u127 Z3261 127),(R Z4548 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4660 u42 42) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z1290 18),(R Z5716 u96 96),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2374 u42 42),(R (R Z6977 u92 92) u108 108),(R Z2374 u42 42),(R Z2374 u42 42)⟩,Z3327⟩,⟨⟨(R u15 Z308 15),(R (R Z4955 u87 87) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1504,(R (R Z5843 u42 42) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2632 113),Z7128,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3614⟩,⟨⟨(R u15 Z621 15),(R Z5138 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1815,(R Z6291 u83 83),Z1815,Z1815⟩,⟨Z2980,(R Z7634 u92 92),Z2980,Z2980⟩,Z3811⟩,⟨⟨(R u15 Z759 15),(R (R Z5521 u90 90) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2134 u106 106),(R Z6559 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3197,(R Z7745 u116 116),Z3197,Z3197⟩,(R Z4178 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4730,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u18 Z1308 18),(R Z5753 u102 102),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6997,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3434⟩,⟨⟨(R u65 Z434 65),Z4981,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,Z6050,Z1553,Z1553⟩,⟨Z2750,Z7172,Z2750,Z2750⟩,Z3647⟩,⟨⟨Z682,Z5167,Z682,Z682⟩,⟨Z1896,Z6406,Z1896,Z1896⟩,⟨(R u63 Z3024 63),(R (R Z7655 u92 92) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3861⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R Z5550 u90 90),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,⟨Z2248,(R Z6619 u116 116),Z2248,Z2248⟩,⟨Z3221,Z7774,Z3221,Z3221⟩,(R Z4404 u90 90)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R (R (R (R Z4819 u42 42) u72 72) u90 90) u106 106),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1395,(R (R Z5773 u42 42) u106 106),Z1395,Z1395⟩,⟨(R u113 Z2526 113),(R Z7029 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3491⟩,⟨⟨Z486,(R Z5025 u102 102),Z486,Z486⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6094,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2814 63),(R (R Z7431 u92 92) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3703⟩,⟨⟨Z712,(R (R (R Z5420 u87 87) u90 90) u96 96),Z712,Z712⟩,⟨Z1941,(R Z6455 u92 92),Z1941,Z1941⟩,⟨Z3086,(R Z7687 u92 92),Z3086,Z3086⟩,(R Z3974 u72 72)⟩,⟨⟨(R u86 Z1058 86),(R (R Z5581 u90 90) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2303,(R Z6682 u108 108),Z2303,Z2303⟩,⟨(R u63 Z3241 63),(R (R Z7834 u108 108) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4880 u72 72) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1464,(R (R Z5804 u102 102) u120 120),Z1464,Z1464⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7102 u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3557⟩,⟨⟨(R u79 Z550 79),(R Z5103 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1765,(R Z6151 u108 108),Z1765,Z1765⟩,⟨(R u49 Z2926 49),(R Z7583 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3756⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5489 u42 42) u87 87) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R Z6514 u108 108),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R u63 Z3140 63),Z7710,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4048 u72 72)⟩,⟨⟨Z1235,(R (R Z5633 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2348,Z6891,Z2348,Z2348⟩,(R u63 Z3267 63),Z4574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23110 ok23110)
