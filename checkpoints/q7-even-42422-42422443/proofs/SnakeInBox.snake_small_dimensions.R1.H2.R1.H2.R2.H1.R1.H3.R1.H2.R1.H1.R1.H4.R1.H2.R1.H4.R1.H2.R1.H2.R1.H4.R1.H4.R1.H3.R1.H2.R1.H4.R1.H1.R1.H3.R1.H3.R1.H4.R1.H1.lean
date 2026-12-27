import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s34722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 103366038847538) (lf 57349)) (node (lf 1319063) (lf 1080973869248479267) (lf 1319063) (lf 1319063)) (node (lf 59929625468941) (lf 1008908577555300396) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507057823949) (lf 1540191) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624270987) (lf 3440975) (lf 15839232108) (lf 13624270987)) (node (lf 61026049777679) (lf 1008885487811002384) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832672917) (lf 9298086853637220974644) (lf 14832672917) (lf 14832672917)) (node (lf 13724936103172250566708) (lf 6979633160) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5570207763) (lf 3506553) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 6715398552731947221016) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057741) (lf 9298086866831360507980) (lf 68725987057741) (lf 68725987057741)) (node (lf 2072701) (lf 9002776796880513089548) (lf 2072701) (lf 2072701))) (node (node (lf 10805780629) (lf 878304192388087836) (lf 10805780629) (lf 10805780629)) (node (lf 56630151028807) (lf 1116978477548273692) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315726437) (lf 1004423672578670604) (lf 7315726437) (lf 7315726437)) (node (lf 1056889) (lf 103364025974804) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1597579) (lf 3408175) (lf 134152364916786) (lf 1597579)) (node (lf 2214830097) (lf 981897981551394894) (lf 2214830097) (lf 2214830097)) (node (lf 1062962225558880396) (lf 1008919572671741996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 1062957277017636932) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017453136196747268) (lf 3490139) (lf 8117477227315245695044) (lf 81000834017453136196747268)) (node (lf 63225878454323) (lf 7527172381168909221904) (lf 63225878454323) (lf 63225878454323)) (node (lf 2040023) (lf 7896107283534492270646) (lf 2040023) (lf 2040023)) (node (lf 9298276040563618513076) (lf 111063291478024) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29139004497941) (lf 107212852977692) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393267) (lf 7527091320773662916632) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733389981) (lf 9298140911126400680014) (lf 121510733389981) (lf 121510733389981)) (node (lf 139105067180221) (lf 882808890453426188) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12550627475) (lf 131954482479148) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489772093634) (lf 7379535384781250838556) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986798631) (lf 14965735462) (lf 7986798631) (lf 7986798631)) (node (lf 3285391) (lf 120956211920916) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3473723) (lf 107759119401016) (lf 1006706695)) (node (lf 319523) (lf 1080987068958376032) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 7600959373956556062766) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723052) (lf 852063) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140973575) (lf 3260771) (lf 13288407110) (lf 1140973575)) (node (lf 1089973376486105234) (lf 8265123208911926280208) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16711753881) (lf 9298239977124063477814) (lf 16711753881) (lf 16711753881)) (node (lf 9150697582724241866934) (lf 13556596744) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516071190661) (lf 927848735286345744) (lf 99516071190661) (lf 99516071190661)) (node (lf 138551150198940) (lf 8855337958876459368472) (lf 138551150198940) (lf 138551150198940)) (node (lf 778327) (lf 9298276029010826690656) (lf 778327) (lf 778327)) (node (lf 9445872510601273245884) (lf 8117477196528920117260) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10478164982626875768844) (lf 963877534721294388) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 50033081294923) (lf 8855355975473992138780) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 11409285162) (lf 1925227) (lf 1925227)) (node (lf 3244301) (lf 107764756545574) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205138888510980100) (lf 3162439) (lf 1099008059235991608) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 7895891089861657165840) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16309182611) (lf 9150404814656219037748) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 76969572139016) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 3408241) (lf 14764802140) (lf 1187857)) (node (lf 16443220149) (lf 8264843990133075312664) (lf 16443220149) (lf 16443220149)) (node (lf 138003542139083) (lf 9150503904843137646664) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 7231790286609372577804) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282175639) (lf 900827138058944536) (lf 12282175639) (lf 12282175639)) (node (lf 1630403) (lf 8855419023669752184856) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 122609640030216) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 9932423188) (lf 2056431) (lf 2056431))) (node (node (lf 6936696433977169445004) (lf 1008913531129298998) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129206509461643) (lf 9298275991627431346204) (lf 129206509461643) (lf 129206509461643)) (node (lf 1941613) (lf 122608700391480) (lf 1941613) (lf 1941613)) (node (lf 3424537) (lf 120953259130918) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548869) (lf 3326247) (lf 1062947375842525234) (lf 548869)) (node (lf 1269911) (lf 1135017065582231587) (lf 1269911) (lf 1269911)) (node (lf 12249124504285601103884) (lf 1008916274136809516) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1135039063399416036) (lf 122610311987292) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7453250302387237781643) (lf 3195219) (lf 120958896373852) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 7379481334988652527632) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672278) (lf 9298122882434240004148) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549875) (lf 882803388063301640) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (node (lf 3825639449) (lf 9150368770466037219352) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861196) (lf 8265123241897275113548) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 70926889492573) (lf 7748434228663000907788) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3959660571) (lf 963877533110681628) (lf 3959660571) (lf 3959660571)) (node (lf 56630687948871) (lf 8264925057125391384604) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 122605478920212) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 7453367392674450538516) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 872488965) (lf 3309875) (lf 107764756545592) (lf 872488965)) (node (lf 270361) (lf 1080977173353726030) (lf 270361) (lf 270361)) (node (lf 1695823) (lf 1135026961187029036) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 13288333382) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720901) (lf 3293533) (lf 13154189380) (lf 86321394720901)) (node (lf 102816619602099) (lf 8855337954478412857360) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101255833) (lf 9298059833138968330294) (lf 15101255833) (lf 15101255833)) (node (lf 8121147447) (lf 12617318408) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836929063844724740) (lf 113262784528419) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001260109995) (lf 8855256894083166552088) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101304989) (lf 9150666037728258162766) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719037) (lf 1062952875548573708) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698373275) (lf 918841538044854318) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 7527172387765978988572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135255904018630) (lf 1564710) (lf 135255904018630) (lf 135255904018630)) (node (lf 3350935) (lf 945837292588253204) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 990902974870536248) (lf 4765048839)) (node (lf 1876149) (lf 1135030264486920288) (lf 1876149) (lf 1876149)) (node (lf 63228026216531) (lf 7600977388355065577518) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952557) (lf 16376127604) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301723143) (lf 3211625) (lf 990900776652734534) (lf 5301723143)) (node (lf 64325255864371) (lf 9150593946049359642640) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626206978131) (lf 8265042167208377647162) (lf 67626206978131) (lf 67626206978131)) (node (lf 70926621024313) (lf 14764703752) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10537312389) (lf 1008913528579162128) (lf 10537312389) (lf 10537312389)) (node (lf 1564847) (lf 7896125281440327368728) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 122605478772744) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 120955675049996) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186381) (lf 1008913530995081268) (lf 103914386186381) (lf 103914386186381)) (node (lf 58829979639883) (lf 9150512887853136592924) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960491) (lf 1099000916034355242) (lf 7449960491) (lf 7449960491)) (node (lf 3375377) (lf 12617318438) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1138699) (lf 3342663) (lf 107764756840516) (lf 1138699)) (node (lf 102266259726474) (lf 9150269686876188377104) (lf 102266259726474) (lf 102266259726474)) (node (lf 1728709) (lf 8043681235024925491252) (lf 1728709) (lf 1728709)) (node (lf 16846315699) (lf 9395339272) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 3506545) (lf 16375513192) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 783709901133545496) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 8855401035659521736776) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266907) (lf 765688905285812236) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159239) (lf 981891931351760920) (lf 12282159239) (lf 12282159239)) (node (lf 55530505183301) (lf 9150593950447406153752) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892581) (lf 134155384815624) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 93468420816916) (lf 2023647) (lf 2023647))) (node (node (lf 8117414155484147122316) (lf 900827140340645946) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8634058123378647646346) (lf 918833285130780716) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68726792478797) (lf 1826872) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391773) (lf 846774597889441834) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 7305793456577180106802) (lf 1106053)) (node (lf 1237135) (lf 963882483530252364) (lf 1237135) (lf 1237135)) (node (lf 121509793849485) (lf 927853678659469356) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399366860) (lf 134155385405556) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 24740957888523) (lf 3342675) (lf 134153036005480) (lf 24740957888523)) (node (lf 1433745) (lf 8264952072126085890064) (lf 1433745) (lf 1433745)) (node (lf 14430134423) (lf 9150593965840568942644) (lf 14430134423) (lf 14430134423)) (node (lf 16980582645) (lf 12616925192) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750364184) (lf 7600869289869380583448) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15101305051) (lf 8855446073854818779212) (lf 15101305051) (lf 15101305051)) (node (lf 14020102025499227619420) (lf 103363488710668) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3959644171) (lf 1008913529384468508) (lf 3959644171) (lf 3959644171)) (node (lf 127007486189767) (lf 8264952078723155656732) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941733) (lf 1004410478975811604) (lf 1941733) (lf 1941733)) (node (lf 17249018081) (lf 8707745989688981749780) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 115461338054712) (lf 4630618117)) (node (lf 794657) (lf 1008923977362178134) (lf 794657) (lf 794657)) (node (lf 12322848423038629232654) (lf 1117024657037197356) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040911023) (lf 1004418179181199434) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 3440993) (lf 8707854102468317904964) (lf 702640716170477700)) (node (lf 133603213615283) (lf 8043699229632225706000) (lf 133603213615283) (lf 133603213615283)) (node (lf 2040033) (lf 9298077847537477845046) (lf 2040033) (lf 2040033)) (node (lf 16712130791) (lf 13153894408) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516071190675) (lf 878285499884830736) (lf 99516071190675) (lf 99516071190675)) (node (lf 9224227824150619963546) (lf 7527109335172172431384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353229) (lf 9150593984532266614870) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527037) (lf 107761535320076) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51129237069845) (lf 1080971124630487086) (lf 51129237069845) (lf 51129237069845)) (node (lf 57729259986953) (lf 8265042150715703230492) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 122610311200806) (lf 62129454227529) (lf 62129454227529)) (node (lf 3383707) (lf 93462246801446) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13745036271623) (lf 3522881) (lf 852024) (lf 13745036271623)) (node (lf 10847144907794593103878) (lf 5756068777307456864272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12470404365078690807826) (lf 9150512897748741242926) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7852679219) (lf 1062972121699680338) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 3342697) (lf 129755928952906) (lf 11745239183)) (node (lf 1387172460663054356) (lf 9298275985030361579536) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 67626072694811) (lf 8265069188806141919290) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872528070710259417144) (lf 990907372917112840) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1237015) (lf 1135014318145765392) (lf 1237015) (lf 1237015)) (node (lf 21475885088) (lf 9150503878454858579992) (lf 21475885088) (lf 21475885088)) (node (lf 12987084341976450695200) (lf 12818251784) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909407) (lf 945832894541742092) (lf 909407) (lf 909407))) (node (node (lf 103914654638229) (lf 1116999922052169780) (lf 103914654638229) (lf 103914654638229)) (node (lf 99740291233316286277107722) (lf 8855419025868775440412) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726091) (lf 1004410480989077554) (lf 15906726091) (lf 15906726091)) (node (lf 3522833) (lf 107759119400998) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2885804043) (lf 3162443) (lf 13289095238) (lf 2885804043)) (node (lf 1053944579064422538) (lf 8043483056850111528976) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14161584277) (lf 9298059832039456702516) (lf 14161584277) (lf 14161584277)) (node (lf 68727597867123) (lf 1098955282677071880) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224996691971768328) (lf 3277173) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11437512781245968597014) (lf 918817891967926296) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956382669815962) (lf 8855446071655795523656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 9395552268) (lf 16980599003) (lf 16980599003))) (node (node (lf 1253401) (lf 1080971123154092056) (lf 1253401) (lf 1253401)) (node (lf 11953940559313576148996) (lf 9298275989428408090648) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925351) (lf 122604942196748) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 8707664924895688933396) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 1008913531397734458) (lf 270351) (lf 270351)) (node (lf 59928551710789) (lf 1080962874132037676) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 12818645048) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522845) (lf 882808892466692138) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 115460666966066) (lf 1138823)) (node (lf 1826959) (lf 1117004870861127756) (lf 1826959) (lf 1826959)) (node (lf 130305886822541) (lf 1080976068271767596) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 14966882372) (lf 7584211023) (lf 7584211023))) (node (node (lf 42334217707533) (lf 3490135) (lf 7748524331441874059332) (lf 42334217707533)) (node (lf 16107552912) (lf 8264961079325340647440) (lf 16107552912) (lf 16107552912)) (node (lf 135804116066455) (lf 7379535399074901999670) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114357) (lf 129749620293640) (lf 16712114357) (lf 16712114357))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 1414197357163462682) (lf 8855247886883911794712) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 14832853197) (lf 9298276018015710412876) (lf 14832853197) (lf 14832853197)) (node (lf 139105067245805) (lf 990868890009927692) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361555) (lf 107214061027372) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 7600878299267658596380) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449944167) (lf 1004418175557320724) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 111060607123476) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3277113) (lf 134153036005432) (lf 13221601413)) (node (lf 10805780625) (lf 1008926176385433690) (lf 10805780625) (lf 10805780625)) (node (lf 113813078204559) (lf 8264952088618760306734) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 14966997074) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918820095354028164) (lf 3539297) (lf 8117477228414757322822) (lf 918820095354028164)) (node (lf 133603213598867) (lf 8043708236831480463376) (lf 133603213598867) (lf 133603213598867)) (node (lf 2039961) (lf 8855446061760190873654) (lf 2039961) (lf 2039961)) (node (lf 16577880247) (lf 909835981346619400) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147925139) (lf 878301992559493136) (lf 12147925139) (lf 12147925139)) (node (lf 139100906021021) (lf 7600959361861928157208) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976811278492) (lf 9298239996915272777818) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513900345131196) (lf 9002893890470824935436) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127537679366701088780) (lf 900818886352986164) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1477237857281687560) (lf 7600977378459460927516) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13282160193960349040712) (lf 122608164356138) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3260681) (lf 108856349229094) (lf 3260681) (lf 3260681)))) (node (node (node (lf 40133852209157) (lf 3227973) (lf 120953259130936) (lf 40133852209157)) (node (lf 58827831877675) (lf 6862873421732043227152) (lf 58827831877675) (lf 58827831877675)) (node (lf 16309215443) (lf 7379517383576880857140) (lf 16309215443) (lf 16309215443)) (node (lf 7718199347) (lf 1099008066416705644) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 3342701) (lf 120960372670546) (lf 11745222791)) (node (lf 12148170901) (lf 6715317487938654404632) (lf 12148170901) (lf 12148170901)) (node (lf 104576584825608357357895706) (lf 7896125307828606435400) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754200477940) (lf 134148204068872) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3691175955) (lf 878297595049787416) (lf 3691175955) (lf 3691175955)) (node (lf 581699) (lf 9298086838244058185752) (lf 581699) (lf 581699)) (node (lf 1153045214564941984) (lf 122608700391432) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105583) (lf 9003001976861882023948) (lf 2105583) (lf 2105583))) (node (node (lf 103914386137229) (lf 918841538581725238) (lf 103914386137229) (lf 103914386137229)) (node (lf 113813212455051) (lf 9150593952646429409308) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250187) (lf 1004423675128807474) (lf 16846250187) (lf 16846250187)) (node (lf 3293461) (lf 14764703782) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10403029131) (lf 3391821) (lf 1062960575351193674) (lf 10403029131)) (node (lf 1351139264859291660) (lf 9297861653864642740240) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 2007237) (lf 9150503893848021368884) (lf 2007237) (lf 2007237)) (node (lf 112434676557187077582389300) (lf 9932275720) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161174) (lf 1008889885857513496) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555816989) (lf 9298239987019668127816) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 1062926485121449996) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330320810210796666888) (lf 878297595318222876) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 15369609413) (lf 918820090991181852) (lf 15369609413) (lf 15369609413)) (node (lf 1925315) (lf 1004410478438940684) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 1062930883168108564) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 927851487487967304) (lf 188431) (lf 188431)) (node (lf 59928551710733) (lf 1008906378532012076) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091627) (lf 134155384815672) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473695) (lf 108863060230186) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 11945836594) (lf 90117)) (node (lf 1319055) (lf 1080973869248479299) (lf 1319055) (lf 1319055)) (node (lf 12249124504285601153092) (lf 918844280247222316) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104396091597) (lf 1827004) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476885643) (lf 3457359) (lf 16376103028) (lf 11476885643)) (node (lf 1360147563759878158) (lf 1080943082922672144) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16443285653) (lf 8265105214304626065460) (lf 16443285653) (lf 16443285653)) (node (lf 139104933028083) (lf 93462246801416) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570256915) (lf 3539321) (lf 5570256915) (lf 5570256915)) (node (lf 3825655833) (lf 7379481339386699038744) (lf 3825655833) (lf 3825655833)) (node (lf 53332555702301) (lf 8043744298613848326220) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727732084845) (lf 801717703244398604) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 87971199107220) (lf 900827138327379996) (lf 87971199107220) (lf 87971199107220)) (node (lf 43435608825863) (lf 1134992876326191132) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852597349) (lf 1062954524816015372) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 1062952876085444628) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597587) (lf 3162419) (lf 945853785262669874) (lf 1597587)) (node (lf 270365) (lf 1008919572671741987) (lf 270365) (lf 270365)) (node (lf 1062970472097464460) (lf 1117005965339246636) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110620845065368920025317422) (lf 1062972120760156228) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321394720907) (lf 3178845) (lf 8707773037675025088580) (lf 86321394720907)) (node (lf 63225878437907) (lf 7600959357463881646096) (lf 63225878437907) (lf 63225878437907)) (node (lf 1761433) (lf 8265042165009354391606) (lf 1761433) (lf 1761433)) (node (lf 2023543) (lf 1540104) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 107214463729699) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399583387) (lf 7600878297068635340824) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 8855446074954330406990) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067049149) (lf 12617613324) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698111123) (lf 878300895061114926) (lf 14698111123) (lf 14698111123)) (node (lf 7896134315035445444742) (lf 7527109337371195686940) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 122608700391462) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 9932963860) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 1062957271447273528) (lf 2617319431)) (node (lf 352291) (lf 1117015865977405536) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 8265042160611307880494) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200723048) (lf 1826920) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3154255887) (lf 3309923) (lf 129755660517446) (lf 3154255887)) (node (lf 1089973376620322962) (lf 8855419019271705673744) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1117015867253129368) (lf 9298276005921082507318) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2039929) (lf 990902974870536200) (lf 2039929) (lf 2039929))) (node (node (lf 10268876933) (lf 963877532305375248) (lf 10268876933) (lf 10268876933)) (node (lf 138551150149788) (lf 9150485864056349065240) (lf 138551150149788) (lf 138551150149788)) (node (lf 778319) (lf 9298276037806919712880) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 909804097522712588) (lf 1056891) (lf 1056891))) (node (node (lf 86322065875085) (lf 981891933230809140) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829174317131) (lf 9150503880653881835548) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449976939) (lf 1004418177033715754) (lf 7449976939) (lf 7449976939)) (node (lf 3260685) (lf 1540134) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205143286557491204) (lf 3211591) (lf 891820490975920196) (lf 9740205143286557491204)) (node (lf 102816082649227) (lf 8043465042451602014224) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 9150422829054728552500) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 103363488350216) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 3441009) (lf 129757136912476) (lf 9346855575561)) (node (lf 16443154581) (lf 8855139800492854706200) (lf 16443154581) (lf 16443154581)) (node (lf 121510733373595) (lf 9298077857433082495048) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 81373255860236) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429659287) (lf 918841536568459288) (lf 14429659287) (lf 14429659287)) (node (lf 1663171) (lf 9150566928849641881624) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 122610311200776) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 81370840088596) (lf 2056415) (lf 2056415))) (node (node (lf 8117288054694580748428) (lf 1080971125167358006) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058124478226456770) (lf 1008901980485435436) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930667) (lf 122609103093816) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490073) (lf 1098999263142838310) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 12617924658) (lf 155655)) (node (lf 1269903) (lf 1135017065582231619) (lf 1269903) (lf 1269903)) (node (lf 130305886871749) (lf 1080973869248479276) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152652) (lf 12819333224) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1155085) (lf 3227987) (lf 1062970470955843676) (lf 1155085)) (node (lf 16040452239) (lf 6715425569931664982032) (lf 16040452239) (lf 16040452239)) (node (lf 12618104422856248573974) (lf 8265123228703135580212) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664576181) (lf 891810587452260360) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 8120639541) (lf 6715425574329711493144) (lf 8120639541) (lf 8120639541)) (node (lf 12839366271999406604316) (lf 8855419052257054507084) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 68727329366109) (lf 8117369110137863028748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 981891931620196380) (lf 6107144219) (lf 6107144219)) (node (lf 98531217785703672605851654) (lf 7379508363183486566428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 105013293023252) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 107762072190996) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409359877) (lf 3326259) (lf 108864268189752) (lf 1409359877)) (node (lf 6509830169) (lf 1117005970372755534) (lf 6509830169) (lf 6509830169)) (node (lf 61028197556239) (lf 1080987063388209196) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943823) (lf 1062972120894373958) (lf 16040943823) (lf 16040943823))) (node (node (lf 112709673787525) (lf 3318163) (lf 129755526299716) (lf 112709673787525)) (node (lf 100617462112403) (lf 9150485859658302554128) (lf 100617462112403) (lf 100617462112403)) (node (lf 16711868617) (lf 8043699250522946633782) (lf 16711868617) (lf 16711868617)) (node (lf 7986896951) (lf 129754989428744) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182836931262867980292) (lf 119859854393379) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010609527555859234970) (lf 9150404799263056248856) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218701) (lf 9298276019115222040654) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224653533) (lf 1098981672567603212) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8043618171440365453450) (lf 927848737299611694) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1646665) (lf 7600959364060951412764) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 778278) (lf 66528037642343) (lf 66528037642343)) (node (lf 3416479) (lf 990873288862040084) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 1062960569982206008) (lf 13355835527)) (node (lf 1876101) (lf 1117024662070427760) (lf 1876101) (lf 1876101)) (node (lf 50033618214931) (lf 8043699246124900122670) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541484) (lf 16375513183) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301985295) (lf 3228009) (lf 8707854103567829532742) (lf 5301985295)) (node (lf 64324987412501) (lf 9298167898639304491024) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278171) (lf 9150485882748046737466) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872528070710259515496) (lf 851976) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12147990677) (lf 1080971122617221136) (lf 12147990677) (lf 12147990677)) (node (lf 21475295264) (lf 8043699234030272217112) (lf 21475295264) (lf 21475295264)) (node (lf 1827023) (lf 14965587976) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 9396092940) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 1080971125033140276) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233317385855918146) (lf 8043744272225569259548) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7181262891) (lf 122607492333618) (lf 7181262891) (lf 7181262891)) (node (lf 3408145) (lf 129754989428774) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1812045835) (lf 3375433) (lf 1062957276816310340) (lf 1812045835)) (node (lf 128655344124075) (lf 9297843639466133225488) (lf 128655344124075) (lf 128655344124075)) (node (lf 2007251) (lf 8265042163909842763828) (lf 2007251) (lf 2007251)) (node (lf 16309182643) (lf 990868890009567240) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224988445433233416) (lf 3539313) (lf 134156257230956) (lf 1224988445433233416)) (node (lf 31339772698647) (lf 810731499300421656) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191345281055680184474) (lf 9298122893429356281928) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 76969572352012) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 1008889885857439768) (lf 14429642887) (lf 14429642887)) (node (lf 11953940561512800755778) (lf 9298167903037351002136) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925349) (lf 122604942049292) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 97866467393556) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615890572) (lf 927848738104918074) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8634058124478159274122) (lf 927840484519739436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 115461539381304) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440925) (lf 103365501976618) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 107764085456946) (lf 1138821)) (node (lf 1564823) (lf 981896882039767116) (lf 1564823) (lf 1564823)) (node (lf 130305886871693) (lf 963882476215304236) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 1004413780731969604) (lf 1957999) (lf 1957999))) (node (node (lf 24740152582149) (lf 3359063) (lf 1099008064067895404) (lf 24740152582149)) (node (lf 1974447) (lf 8855247882485865283600) (lf 1974447) (lf 1974447)) (node (lf 16577650887) (lf 9298167918430513791028) (lf 16577650887) (lf 16577650887)) (node (lf 139104933028021) (lf 458760) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 7896017195049270280216) (lf 1531963) (lf 1531963)) (node (lf 123709890977997) (lf 9150593979034708475980) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020102025499227553884) (lf 882782497342423052) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 6107127819) (lf 1080971123422527516) (lf 6107127819) (lf 6107127819)) (node (lf 113812943986823) (lf 9150395794262824747036) (lf 113812943986823) (lf 113812943986823)) (node (lf 2007269) (lf 1004413777510744084) (lf 2007269) (lf 2007269)) (node (lf 17248952545) (lf 108861583835156) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 120958896275512) (lf 4630683653)) (node (lf 10805813401) (lf 1080981571400237142) (lf 10805813401) (lf 10805813401)) (node (lf 12322920488879339945998) (lf 1135039055815114796) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040714415) (lf 1062972121162809418) (lf 16040714415) (lf 16040714415))) (node (node (lf 7526974222789667537028) (lf 3473761) (lf 1062957271447568452) (lf 7526974222789667537028)) (node (lf 102816619585683) (lf 8265060158517142978576) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843353) (lf 8265069186607118663734) (lf 1843353) (lf 1843353)) (node (lf 16712130775) (lf 945863679390810120) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876947) (lf 878287698908119056) (lf 10268876947) (lf 10268876947)) (node (lf 9224227823600260169882) (lf 8264979098121896673304) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832738461) (lf 8855446081551400173658) (lf 14832738461) (lf 14832738461)) (node (lf 139104664395965) (lf 8117450174931155845132) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 18143888187405) (lf 1116999921649516590) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259970569) (lf 8855337961075482624028) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 129757338239014) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178761) (lf 103365501861926) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852209159) (lf 3547567) (lf 15838576696) (lf 40133852209159)) (node (lf 10847144912192639614982) (lf 684626311150501904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470512451469747699730) (lf 8265105211006091182126) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986896979) (lf 1099000918718709842) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892722831) (lf 3178861) (lf 134153975529546) (lf 13892722831)) (node (lf 12685058227) (lf 702645107706527768) (lf 12685058227) (lf 12685058227)) (node (lf 67626072629275) (lf 9150566947541339553850) (lf 67626072629275) (lf 67626072629275)) (node (lf 13872528070710125199416) (lf 115455700910088) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1677910035) (lf 878287699444989976) (lf 1677910035) (lf 1677910035)) (node (lf 175930450837536) (lf 9298077831044803428376) (lf 175930450837536) (lf 175930450837536)) (node (lf 12987084341976450695200) (lf 14965735432) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14093889000144529899614) (lf 9002956940865608237068) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 103914654638221) (lf 1135014320561684532) (lf 103914654638221) (lf 103914654638221)) (node (lf 99740291233317385788735498) (lf 9150566931048665137180) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726059) (lf 1004413779524010034) (lf 15906726059) (lf 15906726059)) (node (lf 3178773) (lf 13288128550) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2885902347) (lf 3195211) (lf 108864268468294) (lf 2885902347)) (node (lf 59926403964941) (lf 8264843985735028801552) (lf 59926403964941) (lf 59926403964941)) (node (lf 1810629) (lf 8043699249423435006004) (lf 1810629) (lf 1810629)) (node (lf 68727597867109) (lf 81367618715656) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956877) (lf 3309941) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418967) (lf 927825091356885016) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 9150593976835685220424) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 945832893064986636) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 1116999920173121560) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953940561512599404548) (lf 810733698323677212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990887) (lf 105015978065932) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 103364025581588) (lf 2105473) (lf 2105473))) (node (node (lf 778273) (lf 1080971125435793466) (lf 778273) (lf 778273)) (node (lf 42336231399437) (lf 1116991671687872556) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630988) (lf 129755190755384) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359007) (lf 12617859114) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 120958225186866) (lf 1204359)) (node (lf 8191210140627507527822) (lf 1135019264605519907) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 130306960629901) (lf 1117004865827602476) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584210991) (lf 1004418178778546244) (lf 7584210991) (lf 7584210991))) (node (node (lf 42334217805837) (lf 3539287) (lf 8117459212916736180292) (lf 42334217805837)) (node (lf 1466419) (lf 9150404794865009737744) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 8043618185729653817398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 134148203675656) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944596496403) (lf 3506559) (lf 15944596496403) (lf 15944596496403)) (node (lf 1414197357163397146) (lf 9150395792063801491480) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 16980353243) (lf 8265105228598277226574) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245789) (lf 76972793724940) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361547) (lf 109964249595948) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 8264961085922410414108) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 1004423673115541524) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 8117477200926966628372) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1220741) (lf 3359035) (lf 909834881834975288) (lf 1220741)) (node (lf 15100813465) (lf 1080983770423492698) (lf 15100813465) (lf 15100813465)) (node (lf 131405532684431) (lf 9150395804158429397038) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084186217) (lf 14764728412) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 918820095555379332) (lf 3162467) (lf 909835983359918150) (lf 918820095555379332)) (node (lf 837769598330101906) (lf 8265069165716397735952) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16711950537) (lf 9150593966940080570422) (lf 16711950537) (lf 16711950537)) (node (lf 16577781975) (lf 13288128520) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657349) (lf 878304191582781456) (lf 86321931657349) (lf 86321931657349)) (node (lf 139100905971869) (lf 7896107267041817853976) (lf 139100905971869) (lf 139100905971869)) (node (lf 1826911) (lf 9298276025712291807322) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 108861046964236) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478164982626875818004) (lf 900827139937992756) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13490512069) (lf 7896125283639350624284) (lf 13490512069) (lf 13490512069)) (node (lf 13282196222757368004680) (lf 1004410480452206634) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293449) (lf 458790) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852274697) (lf 3260741) (lf 1062970465587003448) (lf 40133852274697)) (node (lf 58827026554891) (lf 7379382255796850196496) (lf 58827026554891) (lf 58827026554891)) (node (lf 14430134419) (lf 7527091336166825705524) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 666609712007053320) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 3211631) (lf 14093713490) (lf 13892706439)) (node (lf 16443154611) (lf 7379400274593406222360) (lf 16443154611) (lf 16443154611)) (node (lf 104576584825607806998102042) (lf 8043699260418551283784) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056315) (lf 666609713215078412) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 878300893584719896) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 8855401009271242670104) (lf 614467) (lf 614467)) (node (lf 843877) (lf 122608834625544) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 1062926485121990668) (lf 2105567) (lf 2105567))) (node (node (lf 121506572181645) (lf 927848737836482614) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314784459) (lf 9298167905236374257692) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250155) (lf 1062972119552196658) (lf 16846250155) (lf 16846250155)) (node (lf 3326229) (lf 852006) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11476770955) (lf 3490125) (lf 14094401618) (lf 11476770955)) (node (lf 1351139264859291660) (lf 819734300642869264) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1613973) (lf 9298077846437966217268) (lf 1613973) (lf 1613973)) (node (lf 13724936103172250681396) (lf 990873288056143880) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 135252682399894) (lf 1080947480969183256) (lf 135252682399894) (lf 135252682399894)) (node (lf 68725718605901) (lf 9298276015816687157320) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250171) (lf 1098955282677284876) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598996) (lf 878300893853155356) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8412634141899923931268) (lf 963856087935975452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 12818939916) (lf 1990851) (lf 1990851)) (node (lf 1056893) (lf 882808890990297108) (lf 1056893) (lf 1056893))) (node (node (lf 778255) (lf 963880284506996808) (lf 778255) (lf 778255)) (node (lf 59929625468997) (lf 1116992771199516716) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873101) (lf 107764958855236) (lf 132507057873101) (lf 132507057873101)) (node (lf 3490079) (lf 111062083518506) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 945853783786061874) (lf 155653)) (node (lf 1564833) (lf 1080973874818842696) (lf 1564833) (lf 1564833)) (node (lf 12249052438445024641036) (lf 927851479636181036) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127590605) (lf 115461540249682) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624369291) (lf 3490127) (lf 990907379359645778) (lf 13624369291)) (node (lf 1360147563759845390) (lf 1116971880478507024) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1098999269451923604) (lf 8855401024664405458996) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712114419) (lf 103365501861896) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570453523) (lf 3187075) (lf 5570453523) (lf 5570453523)) (node (lf 8120639543) (lf 7527055291976643887128) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057693) (lf 8265105227498765598796) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 846774595876175884) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269787) (lf 918841536836894748) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 7379481341585722294300) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258181) (lf 1062972117002059788) (lf 7047258181) (lf 7047258181)) (node (lf 1056881) (lf 1098981673104474132) (lf 1056881) (lf 1056881)))) (node (node (node (lf 873778601320824964) (lf 3195187) (lf 990889781536456754) (lf 873778601320824964)) (node (lf 6509830173) (lf 1008919572671742019) (lf 6509830173) (lf 6509830173)) (node (lf 8707854107422429315212) (lf 1080981565829988396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194347) (lf 1098986074036666436) (lf 16175194347) (lf 16175194347))) (node (node (lf 112709673787531) (lf 3244381) (lf 115461874925636) (lf 112709673787531)) (node (lf 92487031301390908245950482) (lf 8043681215233716191248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101255881) (lf 8855337975369133785142) (lf 15101255881) (lf 15101255881)) (node (lf 8121147507) (lf 115461338054664) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182728842672787832836) (lf 107214597963811) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393259) (lf 8043600154838469885976) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101305037) (lf 9150593980134220103758) (lf 15101305037) (lf 15101305037)) (node (lf 141304224719085) (lf 945859285236727820) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627467) (lf 878301994572759086) (lf 12550627467) (lf 12550627467)) (node (lf 8486430125394151096454) (lf 8264979100320919928860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 122608834625574) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 129752305074196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 13288128568) (lf 4764803079)) (node (lf 417827) (lf 1135030259721961507) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 9150485876150976970798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200706664) (lf 15838576735) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301739535) (lf 3342691) (lf 134153707094086) (lf 5301739535)) (node (lf 1482805) (lf 9298140877041540218896) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 7527172404258653405242) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 111057654333448) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12147957909) (lf 981891930814890000) (lf 12147957909) (lf 12147957909)) (node (lf 1564859) (lf 9298059816646293913624) (lf 1564859) (lf 1564859)) (node (lf 1843423) (lf 122604941836296) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 8707773006888699510796) (lf 1056887) (lf 1056887))) (node (node (lf 103914386186389) (lf 1008905279020367907) (lf 103914386186389) (lf 103914386186389)) (node (lf 58829979623499) (lf 9298077833243826683932) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742795) (lf 1004423674591936554) (lf 7315742795) (lf 7315742795)) (node (lf 3293453) (lf 115461338054694) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205143287027277830) (lf 3260743) (lf 13154877508) (lf 9740205143287027277830)) (node (lf 129205167055019) (lf 8264825971336519286800) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056095482002) (lf 7527172400960118521908) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 882782497342062600) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143082815497) (lf 3457393) (lf 134155183489116) (lf 18143082815497)) (node (lf 1098981675319574676) (lf 9150287705672744402968) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138003407855819) (lf 8265069196502723313736) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332443) (lf 666609717644263436) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282159251) (lf 927848735823216664) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 9298140881439586730008) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 129757338238984) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 765693304271880212) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939732) (lf 1116999922186387510) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8043708269824413548682) (lf 819754091852234796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722712141) (lf 1564728) (lf 62129722712141) (lf 62129722712141)) (node (lf 3244315) (lf 129749620686886) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 990895284060651570) (lf 155659)) (node (lf 1564827) (lf 1135017070347386952) (lf 1564827) (lf 1564827)) (node (lf 112713566560397) (lf 1117002666804314156) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399416012) (lf 129755191410796) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 15944059559947) (lf 3277139) (lf 1098999267974873180) (lf 15944059559947)) (node (lf 131403384971407) (lf 7379508356586416799760) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038389123694614) (lf 9150566944242804670516) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662517) (lf 11945787400) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 7379508360984463310872) (lf 66524279119897) (lf 66524279119897)) (node (lf 12839492372788972978204) (lf 9150566957436944203852) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 114852675792889672658419804) (lf 801717706465624076) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644179) (lf 1008892084880695324) (lf 3959644179) (lf 3959644179)) (node (lf 98531217821732469624815622) (lf 7527082315773431414812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 105015978131476) (lf 16443613413) (lf 16443613413)) (node (lf 17249050849) (lf 7748515297854340235284) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 111063291478072) (lf 4630585349)) (node (lf 270353) (lf 1135020368882270286) (lf 270353) (lf 270353)) (node (lf 61028197523471) (lf 1117015860944044076) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943791) (lf 13556768842) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479126669) (lf 3375457) (lf 134153572876356) (lf 112710479126669)) (node (lf 133602945179827) (lf 9298059812248247402512) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430052505) (lf 8265060179407863906358) (lf 14430052505) (lf 14430052505)) (node (lf 7986667575) (lf 134153036005384) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931263069331460) (lf 123158389325859) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9224227824150620029098) (lf 9297978751853001097240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890863261) (lf 9150566962934502342742) (lf 123709890863261) (lf 123709890863261)) (node (lf 141304224653501) (lf 7305793435686459179020) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1286173) (lf 981891932828155950) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 7896107269240841109532) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 1826854) (lf 62129454243913) (lf 62129454243913)) (node (lf 3449251) (lf 8707854076080038838292) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 14093533240) (lf 13355901063)) (node (lf 15302295684) (lf 1135039060579942512) (lf 15302295684) (lf 15302295684)) (node (lf 63228026183699) (lf 8265060175009817395246) (lf 63228026183699) (lf 63228026183699)) (node (lf 1990771) (lf 16376389748) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 3260777) (lf 120959835799626) (lf 9731956875)) (node (lf 64325255864341) (lf 9150666003643397701648) (lf 64325255864341) (lf 64325255864341)) (node (lf 67626072694859) (lf 8043699252721969889338) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259515448) (lf 15838576648) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12147925125) (lf 1116999919636250640) (lf 12147925125) (lf 12147925125)) (node (lf 21475885112) (lf 8265060162915189489688) (lf 21475885112) (lf 21475885112)) (node (lf 1843297) (lf 105015306240008) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 129751768203276) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730843) (lf 1116991671687872547) (lf 121508719730843) (lf 121508719730843)) (node (lf 99739700883462732043010058) (lf 8265105201110486532124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960235) (lf 122608164421682) (lf 16040960235) (lf 16040960235)) (node (lf 3457297) (lf 134153036005414) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2885787659) (lf 3490121) (lf 1098986073835339844) (lf 2885787659)) (node (lf 128654538793098) (lf 7379400270195359711248) (lf 128654538793098) (lf 128654538793098)) (node (lf 1728661) (lf 8855337974269622157364) (lf 1728661) (lf 1728661)) (node (lf 9224480056519836713138) (lf 76972793364488) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971784716) (lf 3178869) (lf 8707854110164899299410) (lf 1224996691971784716)) (node (lf 65424633258023) (lf 819738698689380376) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 8265123239698251857992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 103363488563212) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 1008889885857701912) (lf 14429905047) (lf 14429905047)) (node (lf 11953832472922519257092) (lf 9150666008041444212760) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990885) (lf 1004400582834143244) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 8117369114535909539860) (lf 1958111) (lf 1958111))) (node (node (lf 270363) (lf 963877535123947578) (lf 270363) (lf 270363)) (node (lf 1679437) (lf 963869282075574316) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 122609640030264) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473693) (lf 882798990016839722) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 882803390479368242) (lf 1204357)) (node (lf 1826967) (lf 1008918479804039244) (lf 1826967) (lf 1826967)) (node (lf 130306960629957) (lf 981896874993221676) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211051) (lf 13154902084) (lf 7584211051) (lf 7584211051))) (node (node (lf 24740957921293) (lf 3424599) (lf 7453376426261984362564) (lf 24740957921293)) (node (lf 16174669969) (lf 9150395787665754980368) (lf 16174669969) (lf 16174669969)) (node (lf 14430036119) (lf 9150666023434607001652) (lf 14430036119) (lf 14430036119)) (node (lf 16712114405) (lf 115454224302088) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161436819) (lf 3383707) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949035) (lf 8043591147639215128600) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 9298167931624653324364) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020088513050675347548) (lf 891789696731381772) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6107389979) (lf 1116999920441557020) (lf 6107389979) (lf 6107389979)) (node (lf 127008023060679) (lf 7379517370382741323804) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876165) (lf 9932890132) (lf 1876165) (lf 1876165)) (node (lf 1157563659344281824) (lf 7748524305053594992660) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 12617318456) (lf 10000375941)) (node (lf 10805813393) (lf 1117010368419266646) (lf 10805813393) (lf 10805813393)) (node (lf 12322920488879339913230) (lf 1135043453861691436) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855513644349823500462) (lf 1099000918181838922) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918813498284261508) (lf 3490145) (lf 1098986069003403332) (lf 918813498284261508)) (node (lf 133603213631667) (lf 9150503874056812068880) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040009) (lf 9150512902146787754038) (lf 2040009) (lf 2040009)) (node (lf 16712130743) (lf 990899676335603720) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626131) (lf 878297594512916496) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916399665309) (lf 8855274908481676066840) (lf 103916399665309) (lf 103916399665309)) (node (lf 16980353181) (lf 9150593986731289870426) (lf 16980353181) (lf 16980353181)) (node (lf 139104127525053) (lf 882782499758440460) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237020685) (lf 1135014320159031342) (lf 51129237020685) (lf 51129237020685)) (node (lf 1477237857281687620) (lf 9150485866255372320796) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 108807751488355205487820872) (lf 134155384815654) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211529) (lf 103366038798374) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271621) (lf 3178821) (lf 16375513144) (lf 13745036271621)) (node (lf 1400875) (lf 6641512492847125954576) (lf 1400875) (lf 1400875)) (node (lf 12470512453668770955282) (lf 8855446057362144362542) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255332435) (lf 1099000919389798492) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222795) (lf 3244397) (lf 8707854105766852788298) (lf 11745222795)) (node (lf 103915996995733) (lf 6420169582758764707864) (lf 103915996995733) (lf 103915996995733)) (node (lf 104575551798932480008470554) (lf 8855446063959214129210) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130805) (lf 120953259130888) (lf 16712130805) (lf 16712130805))) (node (node (lf 3691192343) (lf 83565836787736) (lf 3691192343) (lf 3691192343)) (node (lf 1597507) (lf 8855364980474223640600) (lf 1597507) (lf 1597507)) (node (lf 1585337444088922144) (lf 12819333128) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105595) (lf 990868890815528972) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682637) (lf 878304194132918326) (lf 121506840682637) (lf 121506840682637)) (node (lf 120410416455883) (lf 9298140883638609985564) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 11946156082) (lf 16040943819) (lf 16040943819)) (node (lf 3195157) (lf 13556596774) (lf 3195157) (lf 3195157)))) (node (node (node (lf 5033517067) (lf 3244363) (lf 1098987173346967622) (lf 5033517067)) (node (lf 164929764409356) (lf 8855139796094808195088) (lf 164929764409356) (lf 164929764409356)) (node (lf 2007261) (lf 8265060178308352278580) (lf 2007261) (lf 2007261)) (node (lf 68727597867061) (lf 882786895388639240) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10805715085) (lf 3252619) (lf 10805715085) (lf 10805715085)) (node (lf 104465887019158) (lf 963853888912719896) (lf 104465887019158) (lf 104465887019158)) (node (lf 53332555817037) (lf 9298167929425630068808) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315739) (lf 990868890009780236) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759301641) (lf 1134990677302861848) (lf 31337759301641) (lf 31337759301641)) (node (lf 13758963909) (lf 819740897712635932) (lf 13758963909) (lf 13758963909)) (node (lf 1892547) (lf 122608164110348) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 9932570644) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 1116999922454822970) (lf 221207) (lf 221207)) (node (lf 59929625469003) (lf 900819985864507436) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016382146554406048989228) (lf 129757338239032) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408159) (lf 1098981674580869162) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3506477) (lf 11946229810) (lf 1597575)) (node (lf 1318945) (lf 1135019269370642508) (lf 1318945) (lf 1318945)) (node (lf 1062970472097464516) (lf 1135019264605519916) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449960527) (lf 1004423676336767044) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000833945388945089052676) (lf 3359067) (lf 111063828348996) (lf 81000833945388945089052676)) (node (lf 32439284441139) (lf 7379535378184181071888) (lf 32439284441139) (lf 32439284441139)) (node (lf 1843415) (lf 8264979114614571089974) (lf 1843415) (lf 1843415)) (node (lf 139104664461493) (lf 107764756545544) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29138736029715) (lf 3539327) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916399648939) (lf 9297969744653746339864) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853149) (lf 8265123242996786741326) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245757) (lf 1062926485121597452) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550643867) (lf 113262784528428) (lf 12550643867) (lf 12550643867)) (node (lf 127007486173319) (lf 8855256896282189807644) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047274535) (lf 1062972117538930708) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 8707773011286746021908) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1613957) (lf 3391803) (lf 13153894456) (lf 1613957)) (node (lf 15100813457) (lf 1117012567442522202) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998051014) (lf 9150404811357684154414) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242088) (lf 14967079004) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 3195235) (lf 115462009143366) (lf 1171471)) (node (lf 1089973376620331187) (lf 9150512881256066826256) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 15101141145) (lf 9298167919530025418806) (lf 15101141145) (lf 15101141145)) (node (lf 16577781943) (lf 945864778902454280) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339658901) (lf 900827137522073616) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916332548252) (lf 8043681219631762702360) (lf 103916332548252) (lf 103916332548252)) (node (lf 794719) (lf 9150666047623862812768) (lf 794719) (lf 794719)) (node (lf 9445872513899808129212) (lf 891789699013197836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478164982626875817996) (lf 918841538447507508) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13490503876) (lf 8043699236229295472668) (lf 13490503876) (lf 13490503876)) (node (lf 13282196226605860044872) (lf 1004411579963850794) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326217) (lf 120952453529638) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9739988966106397196292) (lf 3293509) (lf 129749620686904) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 7526956208386795044880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309248211) (lf 8264961099116549947444) (lf 16309248211) (lf 16309248211)) (node (lf 16846332147) (lf 76968364179464) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 3285391) (lf 129756465823826) (lf 13892968591)) (node (lf 134702322573461) (lf 7526974227183351070744) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733439179) (lf 8265060189303468556360) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615731) (lf 666609714423037964) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893331) (lf 878301993096364056) (lf 10268893331) (lf 10268893331)) (node (lf 680003) (lf 9150548914451132366872) (lf 680003) (lf 680003)) (node (lf 876645) (lf 1564680) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 1098955282677825548) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730837) (lf 963877534855512118) (lf 121508719730837) (lf 121508719730837)) (node (lf 120410282221707) (lf 9150666010240467468316) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772246187) (lf 1099000916571226162) (lf 15772246187) (lf 15772246187)) (node (lf 3375385) (lf 15838576678) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13624254603) (lf 3359055) (lf 14765490268) (lf 13624254603)) (node (lf 164933992292364) (lf 900799095143497744) (lf 164933992292364) (lf 164933992292364)) (node (lf 2007189) (lf 8265069185507607035956) (lf 2007189) (lf 2007189)) (node (lf 13724918087124272316468) (lf 81370839941128) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 3825655861) (lf 1116976278525018136) (lf 3825655861) (lf 3825655861)) (node (lf 51133398229021) (lf 8043708269816829296716) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846119099) (lf 6567806579146423091212) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598984) (lf 819740897712562204) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630279) (lf 981870486713892892) (lf 1630279) (lf 1630279)) (node (lf 1089999768121016514) (lf 9396019212) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658034801) (lf 12617678868) (lf 8658034801) (lf 8658034801))) (node (node (lf 10551960966120767406094) (lf 981894683016511560) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 51132458639373) (lf 1135007169977434156) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127639757) (lf 122609104027722) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522847) (lf 11409358890) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 97863514652722) (lf 286725)) (node (lf 1826977) (lf 1117002671837872200) (lf 1826977) (lf 1826977)) (node (lf 12249124504285601153036) (lf 963880277192015916) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368016167116) (lf 122609640898642) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624500363) (lf 3162451) (lf 1098993770416734290) (lf 13624500363)) (node (lf 11745452175) (lf 1134986279256424464) (lf 11745452175) (lf 11745452175)) (node (lf 1761367) (lf 9150548929844295155764) (lf 1761367) (lf 1761367)) (node (lf 136905641320629) (lf 11408850952) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 8264925054926368129048) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718491165) (lf 9150548943038434689100) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889558125) (lf 7231925394598193938444) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1946378259) (lf 927848736091652124) (lf 1946378259) (lf 1946378259)) (node (lf 47833655336967) (lf 7527055294175667142684) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852630117) (lf 1099000914021089292) (lf 7852630117) (lf 7852630117)) (node (lf 1056865) (lf 7305793440084505690132) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1089541) (lf 3277107) (lf 1062947375842918450) (lf 1089541)) (node (lf 2214797329) (lf 1008919579315667022) (lf 2214797329) (lf 2214797329)) (node (lf 1062970472097415308) (lf 1008926169741606956) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194343) (lf 1099000917779185732) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479093899) (lf 3277149) (lf 120959433146436) (lf 112710479093899)) (node (lf 92487031319405306755432466) (lf 8265042144118633463824) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711950551) (lf 9150485880549023481910) (lf 16711950551) (lf 16711950551)) (node (lf 8121147479) (lf 120958896275464) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931263069331474) (lf 109964249595939) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 102816351084699) (lf 8264961083723387158552) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980386013) (lf 9298167932724164952142) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719069) (lf 103363489103884) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698111115) (lf 900827139535339566) (lf 14698111115) (lf 14698111115)) (node (lf 8486466154191170060422) (lf 9150422815860589019164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 122609103093798) (lf 16577781959) (lf 16577781959)) (node (lf 3326211) (lf 134150351650836) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 13556596792) (lf 4764852231)) (node (lf 1482885) (lf 1135030259721961539) (lf 1482885) (lf 1482885)) (node (lf 1728595) (lf 9298059828740921819182) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 15839518828) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301723147) (lf 3178857) (lf 945864780378947654) (lf 5301723147)) (node (lf 31339638579221) (lf 8855446040869469945872) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398278219) (lf 8043681238323460374586) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 14093533192) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339626117) (lf 1008885487810928656) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564855) (lf 7600977376260437671960) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 105013292728328) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 115458116829196) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230805) (lf 1008905279020490804) (lf 121506572230805) (lf 121506572230805)) (node (lf 50032947060747) (lf 8265069172313467502620) (lf 50032947060747) (lf 50032947060747)) (node (lf 7315742763) (lf 1062972119015325738) (lf 7315742763) (lf 7315742763)) (node (lf 3326221) (lf 120958896275494) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205143287027277828) (lf 3293511) (lf 945863686504464452) (lf 9740205143287027277828)) (node (lf 129204361715851) (lf 8855121781696298680336) (lf 129204361715851) (lf 129204361715851)) (node (lf 1810643) (lf 7600959377255090946100) (lf 1810643) (lf 1810643)) (node (lf 16846315731) (lf 891789696731021320) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035172900632860393480) (lf 3482023) (lf 15838576744) (lf 10035172900632860393480)) (node (lf 1499191) (lf 9297861658262689251352) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 9298086864632337252424) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332411) (lf 8707529812508821061644) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642899) (lf 963877532842246168) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 8855446045267516456984) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 134153237331976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 846770198366470164) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939724) (lf 1135014320695902262) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8634004080183119200394) (lf 900818886352863276) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722712109) (lf 778296) (lf 62129722712109) (lf 62129722712109)) (node (lf 3375389) (lf 134148204068902) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 1062952878098710578) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 927853686511222860) (lf 1826971) (lf 1826971)) (node (lf 130306960629963) (lf 1135017065582231596) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135037413930598604) (lf 129757338894444) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 24740152582155) (lf 3293523) (lf 129754989428840) (lf 24740152582155)) (node (lf 1071961176664260750) (lf 7527082309176361648144) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134471) (lf 8855446060660679245876) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028069) (lf 97863514603528) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 7527082313574408159256) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441746460) (lf 9298140910026889052236) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 14020102025499227619436) (lf 8707664920497642422284) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6107127827) (lf 1008892084880957468) (lf 6107127827) (lf 6107127827)) (node (lf 118211393167559) (lf 8043591149838238384156) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676933) (lf 122608164175892) (lf 15906676933) (lf 15906676933)) (node (lf 17249018097) (lf 882786897804951572) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1540152) (lf 1409392645)) (node (lf 6509830161) (lf 981902379597906006) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339946054) (lf 1135030259721961516) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040911055) (lf 14966931530) (lf 16040911055) (lf 16040911055))) (node (node (lf 112710479093893) (lf 3408225) (lf 990899677141106756) (lf 112710479093893)) (node (lf 102816485367955) (lf 7896125277042280857616) (lf 102816485367955) (lf 102816485367955)) (node (lf 1843401) (lf 9150503894947532996662) (lf 1843401) (lf 1843401)) (node (lf 16712130803) (lf 891820483057057800) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321931657363) (lf 136352529055779) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150620029082) (lf 7379535382582227583000) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 8855446079352376918102) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 7453367388276404027404) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15944730714125) (lf 1008913530592428078) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 8043681221830785957916) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 122609640030246) (lf 66528037642341) (lf 66528037642341)) (node (lf 3482023) (lf 1062930883168501780) (lf 3482023) (lf 3482023)))) (node (node (node (lf 108861718642823) (lf 3506497) (lf 14764703800) (lf 108861718642823)) (node (lf 10846928735012479320070) (lf 1135043458626453624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12470512453668972421186) (lf 8265069182209072152622) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7852679251) (lf 1004423677276291154) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 3309929) (lf 13556842570) (lf 9731956871)) (node (lf 11363716797751741530132) (lf 9298239956233342550032) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 50033349713947) (lf 8265060181606887161914) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872496543863466164280) (lf 16375513096) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6641530511650192507012) (lf 1134986279256350736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 175930450837536) (lf 8855355973274968883224) (lf 175930450837536) (lf 175930450837536)) (node (lf 1585337444088922204) (lf 122607492284424) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 974959) (lf 134149814779916) (lf 974959) (lf 974959))) (node (node (lf 88521223348365) (lf 1116991671687995444) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291179273090748661770) (lf 8265123215508996046876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846266603) (lf 882810542271004722) (lf 16846266603) (lf 16846266603)) (node (lf 3490065) (lf 13153894438) (lf 3490065) (lf 3490065)))) (node (node (node (lf 5033271307) (lf 3539273) (lf 909835988997062726) (lf 5033271307)) (node (lf 128655344099466) (lf 7526974222785304559632) (lf 128655344099466) (lf 128655344099466)) (node (lf 14832787653) (lf 9150485879449511854132) (lf 14832787653) (lf 14832787653)) (node (lf 2007157) (lf 1062926485121237000) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784712) (lf 3195253) (lf 1062970465587101788) (lf 1224996691971784712)) (node (lf 11437512781245968695318) (lf 900803493190008856) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9224371956933029609626) (lf 9298140907827865796680) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 882782497342275596) (lf 16980599019) (lf 16980599019))) (node (node (lf 7896026202252887867526) (lf 1008913529116033048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 97926681079912863791333380) (lf 9298239960631389061144) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 105012756152332) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 801722104512135188) (lf 1958079) (lf 1958079))) (node (node (lf 270359) (lf 981891933633462330) (lf 270359) (lf 270359)) (node (lf 51132458688581) (lf 1008905279020367916) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722466349) (lf 122610311200824) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490077) (lf 11408965674) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 891810589734125618) (lf 1597573)) (node (lf 1564815) (lf 1080976073842098252) (lf 1564815) (lf 1564815)) (node (lf 121509793800333) (lf 1008918473160097836) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 13154115652) (lf 7584211047) (lf 7584211047))) (node (node (lf 42333143965709) (lf 3473751) (lf 108864805060676) (lf 42333143965709)) (node (lf 1974417) (lf 7379517363785671557136) (lf 1974417) (lf 1974417)) (node (lf 16577650839) (lf 9298276004821570879540) (lf 16577650839) (lf 16577650839)) (node (lf 136905641205941) (lf 120952453529608) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924883483) (lf 8264952076524132401176) (lf 67623924883483) (lf 67623924883483)) (node (lf 123709890977949) (lf 9150666036628746534988) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025498824900700) (lf 9395699724) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 85232590957988797898440714) (lf 1135014318951071772) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 127007083520135) (lf 7527091322972686172188) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892455) (lf 14966489108) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 891794097059708948) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155205) (lf 3178809) (lf 129754989428792) (lf 1155205)) (node (lf 15100813469) (lf 1135024766928781398) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 7379508373079091216430) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 14093639762) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555379338) (lf 3514795) (lf 111063962566726) (lf 918820095555379338)) (node (lf 133602945163411) (lf 9298077826646756917264) (lf 133602945163411) (lf 133602945163411)) (node (lf 1646745) (lf 9150566945342316298294) (lf 1646745) (lf 1646745)) (node (lf 16577880279) (lf 107759119400968) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312403) (lf 878300893047848976) (lf 10537312403) (lf 10537312403)) (node (lf 139100906021045) (lf 7527172385566955733016) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103053652125) (lf 9298167939321234718810) (lf 139103053652125) (lf 139103053652125)) (node (lf 9445872513900345131228) (lf 8707745985290935238668) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10477894764999764770828) (lf 900818886352863267) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1477220814650114056) (lf 9298059818845317169180) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 13282196226605860044900) (lf 122606955462698) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227913) (lf 12616925222) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133315338245) (lf 3195205) (lf 115455700910136) (lf 40133315338245)) (node (lf 32438747504683) (lf 6715299469142098378768) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698602707) (lf 9150593962542034059310) (lf 14698602707) (lf 14698602707)) (node (lf 8255332403) (lf 134153237332072) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706443) (lf 3260781) (lf 1062960569982451786) (lf 13892706443)) (node (lf 134702859460787) (lf 6641530511643681980440) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825608357357961242) (lf 9150593969139103825978) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018101) (lf 1098999263142838280) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838675991) (lf 107212584615960) (lf 5838675991) (lf 5838675991)) (node (lf 565315) (lf 9150512885654113337368) (lf 565315) (lf 565315)) (node (lf 15101304993) (lf 14966816776) (lf 15101304993) (lf 15101304993)) (node (lf 2105591) (lf 8707854071681992327180) (lf 2105591) (lf 2105591))) (node (node (lf 121508719763613) (lf 900827140072210486) (lf 121508719763613) (lf 121508719763613)) (node (lf 129206509478091) (lf 8855446047466539712540) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943787) (lf 1004418177570586674) (lf 16040943787) (lf 16040943787)) (node (lf 3277077) (lf 14093533222) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597722763) (lf 3260747) (lf 13557530698) (lf 9597722763)) (node (lf 164933992292394) (lf 9150287701274697891856) (lf 164933992292394) (lf 164933992292394)) (node (lf 1810581) (lf 8855355988668131672116) (lf 1810581) (lf 1810581)) (node (lf 13724936103172250681444) (lf 891794094777597960) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 87970662170764) (lf 3375481) (lf 87970662170764) (lf 87970662170764)) (node (lf 135252682399922) (lf 981868287690637336) (lf 135252682399922) (lf 135252682399922)) (node (lf 68725987057755) (lf 9150666034429723279432) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 76972793577484) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 1135014318682636312) (lf 31337759285257) (lf 31337759285257)) (node (lf 13490495621) (lf 900805692213264412) (lf 13490495621) (lf 13490495621)) (node (lf 1990891) (lf 882810539720867852) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 81370840236052) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 918844288233209928) (lf 221199) (lf 221199)) (node (lf 51132458688525) (lf 918834384642424876) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824868412175078228012) (lf 134153237332024) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3440927) (lf 107763548586026) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 129754318340146) (lf 1204363)) (node (lf 2214830105) (lf 963883583041880142) (lf 2214830105) (lf 2214830105)) (node (lf 990904631520952460) (lf 981897974504865836) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960495) (lf 107764958167108) (lf 7449960495) (lf 7449960495))) (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 7748542345840383574084) (lf 81000834017446539126980612)) (node (lf 63225610018867) (lf 8264979093723850162192) (lf 63225610018867) (lf 63225610018867)) (node (lf 1761481) (lf 7527172402059630149686) (lf 1761481) (lf 1761481)) (node (lf 16980549813) (lf 108864268189704) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944596496389) (lf 107212584542232) (lf 15944596496389) (lf 15944596496389)) (node (lf 103916399648923) (lf 7379517368183718068248) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766861) (lf 8855419053356566134862) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105067180253) (lf 1098955282677432332) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698127515) (lf 123158389325868) (lf 14698127515) (lf 14698127515)) (node (lf 127008023044231) (lf 9150404801462079504412) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 122607492284454) (lf 7449927719) (lf 7449927719)) (node (lf 3227907) (lf 115458653700116) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3440955) (lf 990899676335603768) (lf 1105927)) (node (lf 1008894837687255184) (lf 1135026965952036954) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 999912930287337614) (lf 7527172397661583638574) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657386792662171752) (lf 1564776) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973579) (lf 3228003) (lf 120959567364166) (lf 1140973579)) (node (lf 1089971177462849682) (lf 8265105194513416765456) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16711950489) (lf 9150666024534118629430) (lf 16711950489) (lf 16711950489)) (node (lf 16577650871) (lf 990900775847247880) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537345173) (lf 918841536031588368) (lf 10537345173) (lf 10537345173)) (node (lf 138551150198964) (lf 8265042148516679974936) (lf 138551150198964) (lf 138551150198964)) (node (lf 778331) (lf 9298240000213807661152) (lf 778331) (lf 778331)) (node (lf 9335178535360133824700) (lf 111060070252556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164980977407000588) (lf 927848737702264884) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663051) (lf 8265060165114212745244) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028488) (lf 12819185706) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178765) (lf 129749620293670) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 134148204068920) (lf 79791760533807327459983364)) (node (lf 90068884532266470469812234) (lf 7600743184681767469072) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14698569875) (lf 8855256909476329340980) (lf 14698569875) (lf 14698569875)) (node (lf 16443662547) (lf 801717702841434120) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 134154512400466) (lf 7600842263877932630150)) (node (lf 12685058197) (lf 8043483061248158040088) (lf 12685058197) (lf 12685058197)) (node (lf 138003542139091) (lf 8855355999663247949896) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615723) (lf 846758103201513484) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893319) (lf 878304192119652376) (lf 10268893319) (lf 10268893319)) (node (lf 1614019) (lf 8265123213309972791320) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 778248) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 9003074034455920082956) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730829) (lf 981891933365026870) (lf 121508719730829) (lf 121508719730829)) (node (lf 120410416439435) (lf 9298239962830412316700) (lf 120410416439435) (lf 120410416439435)) (node (lf 9224444023324234301610) (lf 14966816824) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408153) (lf 16375513126) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11476787339) (lf 3408207) (lf 1540200) (lf 11476787339)) (node (lf 1433647) (lf 918813493921415184) (lf 1433647) (lf 1433647)) (node (lf 16443482309) (lf 9150512901047276126260) (lf 16443482309) (lf 16443482309)) (node (lf 13724936101522781798452) (lf 311304) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3422724115) (lf 3473785) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 1134990677302935576) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605853) (lf 8265069198701746569292) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 765688909446594572) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893333) (lf 878301993364799516) (lf 10268893333) (lf 10268893333)) (node (lf 47834058006599) (lf 1008892084880769052) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 14966423564) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 990895282047385620) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 1008916280780783688) (lf 1319067) (lf 1319067)) (node (lf 59928551661581) (lf 900822184887795756) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 1564860) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162407) (lf 129753781469226) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p34722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c7c78315049d0a7e84f855c800f0a7c061805700aa031407080070f5d1cfe31984408903152c3198444879f1cfc3aa87408013013401240078056001c4138481079e0fb42068f990012444c7b043cf804e02d403d807d1ec23e642e283cf1ed112062ca8027090209341f6840d05be0b8c7e185810b3a3fec3ff88010f321e7446388730b76002486986c7208d002600480030fd9209e016802b104e3e2a406c16103050f3e2c08009000616747fd87ff10021e643ce88c7101a21cc2dc8f390bde0f3a413c02d004e23e412682e3215a209c7e748f98b2600b4856802d11f2209e2c0859d1ff61ffc3cc88c70b761b1c81e48098a961102127c24f049a0b8c85a424f8b2642d2003c02b1f46209c2ca904107da1034013824d05b20024003800300023f6c8679051049e40723d4c7a91011410601384809fa3002400380010b4609441c58867900e22ac4334315849a0b6418a9040849f0ba42e283cf2222093a18ac027049a0b1400380050002405418a8fd08f5f030c84f87aea22f1d4c3218913222b245446f51139ff64446400890710e5427e014802b08f63b8a777c90510e11ebe02b80550abb00b4014855d0f5e3bba240c595049a120c2404fff85c6164c12648618f3221827fdc007000216741284481829612027c4c905118d12062f082df090205145698add0bde17c45718ae70f161d02412c02d00523cc22aec55d10493c1e482880a853f0a7c0158f0711f13ce600380030b8e0972783c595004e09347b082df1f853bde0b1821a91f300b47e7488d906e0c42444c7a11119218e2cd838a905f1e744644827805a42a2412c0291ded203e3d088268fcf1e74431429f8186015c02a80c501c20a7c0d687e70b3a0004003825110021e74439802d101e009c0048003017602c41f6807b00fa3fdc20c8fff0fda3fea407c0270f5e1654126802900563b8c16f8f228fdb17141e747af8002001c2ce82510ffe1e64463802d005200ac0138ee11e26203c12682c50f5e0b8c3f687ac901f15fc2c985bb0fdb1b1c79c47e7804e1574058807b1ff91576014802d0056009c0038005000223e488982c51dca0b8c78d8f5d062b0ba4328824f054a20044838824853f030c02b81f703e200a401580070006000414f83150b3a09443ff88010f321e74463880d0aba09723d8c871120a234a18ac315105d1ebe77082d91e0d1eae4838800862b0a7c06181f703e200a401580070006000418a825110021e74406825d0b8e06dc3f487ab109200b42e480c300aa009c828824d058a203a2e4c5950b2242ca18ac007000600042b0825d062a203214fc0c300ae07dc0f880290056001c000829f1112167412887ff10021e643ce88c7101a22f43d7855d8aba171c2e485b90b761df432088e10f561fa40db47af818607dc0f8802900560024003800304c206dc3f387ed0f621ebc41d881b063209f437385810acd23e68898f0d05b23b92444c29f105f00b4013882f0056407483f82d51f4520be126859521510b46400890710190a7e14f80c300ae01540fb81f1005200ac004800700020b4412887ff10021e643ce88c7117a222412c81b7105e1fa43f687ab0f5e212447c881b101e09f42c085670b7216ec35286510efa1b32444c825101a001c0028003054e1594130482f81860a7c02a81f703e200a401581b70fd21eac4249051101f07c43d687eb8f020d42168c0c30b3a06b406280e1000e00041688873062b1e74400824f05d24142168c59d0ac200a4013800900060b4418a83ed01620f3c03e90ce8f5b001c00082e906220bb412745a1920a1ffa18ac0291e950bb63ff8905106d0b4605d8f4a854323d4407429f818607dc0f880290056001c0018001036e1fb43d7881b04fa171c14f824f10021e744068261062a0a8400080c3000e093c400879d117a1ffc3cc88d3118e00a401581f703e206dc3f687af103609f402b82d105da16042cfc59d0b750bb600080c3000e093c400879d10e6222440387a510ce00a401581f703e206dc3f487ab10921f9c3d88893058a06b402b80c501c207ec0fc80090b3e16841c582ed06a21d1424545a181c203140d682c50b3e00a401581f703e206dc3f387b1112607ec0fc8009000a16842d191108b3f00b4014802b004e00240019113017602c41f6807d079e09341bc8f8908da427a168c029005607dc0f881b70fda1ebc40d827d0fce1ec448982c501c2009c004800705a2159c2bf824c85db0024002845285a30b140d681fb005a00a4013855b0b3a167c2d087530eea1df488a85f2853f00a401581f703e206dc3f687af103609f42e387eb0f5a20bc3f487ab11c21f9c3d88913058a030c003800300020bb4174829f053a0b441308587101620343cc879d11a623b440082510b3a167c88b91190be6190c3be8676a23307ec38387030ea5445e0d680e1005a00a4013911587da02ec889c24d0b2a3cd2888c48b08a5443e078910d91661f3647387cc8c2308d405481e282cf059c0b580248c1b18442b5860ca21705a40b28024a213057c0ae8024a20f1bc40cf84eca20b030c07751038be2026420351018a8e0f5422049099076245448450ff86160bf41848b2aa1fb0fec76450fb8cc20afa87cc2010412079a87bd00b205e0b2484150f58406082c0f350f386120c2c4b9436d86ae0db2878c231069d) (ReplayFast.packedGroup 6 0x241c31147fd920a1ff23cbc9050f2d221e48288868ea724743a948c5922e1d4a461c91b0ea5230648c8752917f244c3a9462391b6188a2b3c8c10acd22f645f8566917722f42b347fd9176159a3fdc8c50acd1fe6461856683fb1fec0fe47f78ff207f23f9c7fd03f91f963fb81fc8f4f1fcc0fe41978fca065a007c7a7001d1e8e3d1800e8f3f1e7c007479b8f36003a3cbc797001d474e21383e889b714fc26d44d78a7e135a244c541091112362a0848c8917150424544318a8610c2217c543085d10d62a18434879b0d6c1e643d186b60f421e5c35b079511561ae84548aa314f42a8454f8a7a153a8e8c231235d469e1a291a68f5b151c3d6518d868a46322a9c22f0aa543c63c390f0a2830d8c8a0514386c6450a8a5c66b2295449e1b191269ed30d5c7b4512b86c644aa400c35f100144962a39124a20f148c883428f86920a3a222c54b08890dee1af837a89d3151c27443eb86c60faa1f2c36307c90f8e1b183e2887f152c21f443d8a9610f2221c54b08850bde1a382f685f70d1c17d4333868a0cca196c34506590cae1a2832a88cb0d9423243a786c20e9a24dc54909350bd61a382f485f30d1c17c43a986c20ea21d2c36107490e861b083a087470d841d143e786c60f9a1f4c36307d14406314910089e3151c27844ed8a8e13b2275c54709d513be2a384ee8ab315142ac4f89868e3e228e7c0ff054a456409551cd82f6472e45887e191fa1f828e4c18b19193ec67758fbf04e63ec23fac7f503f9471e0198370913322dc44c483391fa20ca8e2c67d23870dc48e0c85d11e546fe07f919ca37b14946484fb39f963ecc1398eeca3770a1c8dcc07f04d946de3ec88f2a36b17e42ff857ca3671bcc37682c2a363036406a802486e30d5c1b851af8a7a1e1c2a851ad8de2148c39d47f190a61fc28d5c231233546a611c8182a34f1bcc19645558a7a15528d2c6270c4a15f28d1c34702c20bd28d0c8b111f723f447d519f8eae1d7c39b519d86ae00cc094916506e1466e29e87870aa2447c1a8519986c617742be432f868a0cba8cbc1ff0412060a409c8451025465610382150305464e8c78233041207928c8c2c3004a098c0d28330854b0914152518f8466060a8c6c6f3065d462e2cd80450b7646260319187919e1eee45587ba850b030c1424331868a0cc28c2c3450de60cc28c1c19d03cd46062ee808704dd45fe3ba86750e2145f62c982db04993186630825ea2f716142dd51798c6218b42be425f848601b412f4f4195422ea404a8c028f3309cc3cc4f37959202545ec4f3395ca29a404a8afc9e5f3cbc79b8f3307e23d5a79bcf2f1e820fbc79b5177876616141b84f4187ea3cbe7a28f4107f63cba630cf070f7d2c2e87f8b0b06060c3c6304b0ba1fe2c6c1828b0aa2eb00ec0a75173868a19743308332a2e30fdc1f990b0a2df00c41b9c58906e51e661ff85890b8e0d5c121806d00621e6242ec8ab10b945b62c986a08fb322ac3ec516b806e09328b4c58d0e621a828b3c35707fa06d47b487b522cb217c3edc8450fb5458e2b885730dfd11062a280d30881458630d80c30505457e3bc823106a1457630d85ed0c81456e3bd834e8aa714f43c18552a2b3208c3e95157a26e1e243b84823920a208a8aad1550bda17bc68a5155982e17ac61751538472454606980f6a29b4534855914f8b1643aa8a6c5870b1242b28a5c11508c945263ce8856a28f00b41b7514586c2012c06e83a8856f009488582b705f1450e03e83e4a283067c0cd83e4a27f15240b380250332086a40fc915103d44f6102821701ed44ee29e8553037244e645787e9921a1fa288ad11510f944de37786ed0af944d627c8c148177175431a40b7816e004c05d512b80fa0f9a868d0d1215644ac84e50d1a1a20fcc1f88f4ca1a343441ff8f3ea2673ac4898cecd07e23b02897c1f701d944b60c584d8a2570fe41f88f30a253186c321473f8a96037439f512780fa0fa2892c6f508ba13b2891ceb11d9a0ffc7345121a24242ac1fe8f4ca2430fec2008f30a1c73d2487183ff214d447e42788b5916e22d288ec03500ae009288dc6eb032a0c6288cc3450df618943b848d38a8e0d1437e877083d719ac08a82be83d307a40ff81ea9193159c46985f68f6b0b2c07f812a8f3b241c3da424f90ae1e74464824ea2271bcc3b8511183be02e285ac78b0e6d427e38584010bed0dae1ab836a91a7234c48288baa0831c2c33f4ffb86ae0dca7edc36f1fa317dc46ac859101723d446a47a18f4223c433f479984be202c3cc885506e53e2635f816d05f121c6438890510a93da62c5803306e53ce633486fd058123e6080812a90e708940fe85510fe62454456482786ba193c08084548faf23743eb480180720dea3ffc1570d4e05f43f6c6d10f5f1f8c45b89008f5b1bc427647a580f602c22e4c3630bba021c1f3429f8b061ed43dd879d0f4a23bc467867d049f158c2dd4107829e007c02b80f50161015e08481070435001e07080c500aa015c0618007053e00ac013824f0b2a1eb420c8fa5049a439c82982c505b20b8c80f90eb0b923f723d6c0270176009c2ca835f049a052c1bd8f611fa20eec7c9424f805a00ac013824f1f1642ac2c8903d049a0b1417182d9215a404c2e48fce8e83208c48288ec8b931b1c3d6455d8b760c567c487fe849f00b42e4802d0056)) (q (ReplayFast.packedGroup 6 0x4bc012524f845e4812923c2570635491644288c2990f2254245490b8e8e49146378c950f0a242c63c9245192e17ac643864111d62144907822909662c6a643cc95190e2a5430d91eb852230ea643d24509662c6c923822d192a483c42787cf121631e4078809917e5242e9228747121631be3c6852e92171d1c64b924f152a02b49228291187632545f9890b11d223ac4428851241e07c41148b1b096e454c2548c6f18fe47ac643524f845a325464b87770e8e491429682370a8a2fcc2f6833f241e0d140ce884b109a22544728559121619043ac8c3b0e9e186463f80dd0886086c24e837d02a2122c6435245992a32443c182312406483a8e5c19f244147262aa91cb02f94576057814903c51f2e17d8b0a8e8f493c64a8297152a0a4c61d80c31726088c1a1833d0de60d145f9809522ba32443c6854513a2494c07687470f921f2c3e6881f10fa1fa44268283069609549418c79016e491463f86290ee247242ac8f4903fe080c11d84fd0666110c5858c8d056a169c3d691b524d311ac39b51c98a2a472493452458de64912941c78d0c0614ac2ac820104762c2c17d92818ece192a927c34322ba32445c9924f152a0a4493d8bf3187631e42f7927d8c3649f2927cb9304420d0c8ae8c910f1a484c42787cf0fde493c63c8097225e03c42798559095e08ec637805b1635493e5c982212426213c3e7834322ba32443c6852b0ab208ec58d8bf3012a03c4923c05b249d45765c9822522ba325414b829317e62a5461d80950f0e494a8aecb93044a0d0c9088c7922ba2a54148833d18761bcc30d92132336213c27984f9110a323492381a918fe13bc065927f877e10ca8aecb930f060d0c9088c79044a49fc27984f9191a1bc45f9809522b949d604a9274a4ff2e4c89c8bf2a4fb1e14925527b8f1a14ac8f2524588660efc1e08c8d0a2a491293cc1f724a1457619e9251248e457293bd10d0aa949d6061825701da458440f87c8a4e708440c152718dd60f0426c526f869e1f8c0be526da2160bea935c0cb086949a6279852b037a025c63c52678bda1f42932c5052271498e11185052335498637e84f0a273089404a8553227222cc0fb87cd01d9497e1bf925d8d5a056c245525b82c20be28fbc61923ed496606284350762190a92bc3bf084549562b682bea4a7030c928c351241203b215cc6f703420ae4199524f895e31ba926c61b2497484c924d1e90c81491e1ea9245835213ba921c7130fe31fc44885241832a1bac18d523f85660bd291ec3d5191948ee0b082faa4730e442be523784da0cca897d12f037948d69048350a467055c0be52318ef60d42917c5290ab148b60cf84eea45718642195229841603da913c18b09fe489637084d8923720ec48d522390da243a90ec619243a30ea910c3d509dd44e61129138a43f08cc09f81e2a43b31fc90dc3d50e7d47768ee8640a41b1ddc9068552a3af1b8c485861b04ae237c40f883b23ae0a0a90cc2370a5a156290bc23d242b14942ac464583521bf4277463f8c8a1d1c31f52138446483a908c2250a06466a906c8af11662374472920ca41f1e141a8520d8e261d34320520b86ea109a904c7cf109d481e11892058f0e0d44901c84f23b722d42aa452f8a5e476a900c35104fa47fe40d884ca3fb1e1c1a851fb8c0a1a6c39b51398aa644e40de51f98f2e1f4c09451f7818a10ca8fac7cd01dd47ce4728642a3e301f405c51ef837a44e42a851ed8de213ba8f5c61906fe10d28f4c85111d5479e3cb8854a3cb08f42ac51e3847a47862938558a3bf026c2f7827c8fbf1fa43ef51dda38a15528edc2370ab11f8e3f1884ea3b30f041bf90b687730dfc1dc51d783ee0c6a8eac52903c5471645a88e8a31721f43e451779112216a8b8c6e109ad45be2a8871322cf2374457515d818a31fa3fcc85d0ff1451e3d388aca27701fc04388088f471e8c3fc510fa21e154a896c1fd11851f4607686410fa223aa890c629088544162c591c4a1c7029c012509f8c52192a820c6e111413f6e06280ee923b1de428285509237095418d4919822a19ac160491791ba1c5a083c035020d0ade1a382b690e714f4439491586ae3f6a489c3b123152436112913a92171ddc8ae49078b0e4102482c587213d23f689090e291eb0fe48b848f187fe45ba473c02d22ed0dce1ab8372916f0d5c8a348ab8066459a450c53f2259218e1ac88628f6b00cc3da42618486098212ec24304b90f4e1ad83d290a708b4882438d86b20e32129c24104a509461208250854f0914153436f86ae0dba229c35d08a50e2e1ac838a889f0d74227445186ba114226ac53f09a9136629f84d88867150c21947f390a61fca428c85310a11f4642987d083fb22dc0fe47ef916e1fba43dc8b710f5221645b888490db22dc45047cf916e1f3a422c8b710d91f8e45b87e2801f211400747c7908a1f1a3dec8450f7920ae422882a8f4722ac3d148a9915622a23e2c8ab0f89223e455888e91cb239c472488391ce220a40dc8e71035225647e889491bb2434485489f921a227a43cc90d10f120f6486883c905b24344164817921a205a45fc915117d1e9e48a87a6913b245444e4893922a224a43ec91510f920ee48a883a9063245441848db91ba23c2453c8dd114d20e646e8838832f23d40cb48a591ea229243ac8f510e91f0647a87c08c47) (ReplayFast.packedGroup 6 0x42841ff90d4821f044c087821aa60f17bc2f58c3497ab140428184f517a94c1657f85eb15f54c0e2f78b6ea603079c8c1819b04dd47263bf822b23914bfe0ce833503c14bf61a2819d04354bee28b8558a5f3067419852b9833e0f6c277528580b64ae28aec53322ba4a140124b9384da18ac5c952f78c66037422152f584ae4902979c2d9253d4bc60e88056a5df0c6c976d2e906a147f611882570dd606548fe92eb86364ba641e8848a5cf01ec9724c7f98fe0dba972c5d304d9205630d825704f6205440d881f109a0a0c0f8920ea5670ce495952e3846247f291cc19d231947ee11691610f0a207c4238352939f0dd429886f107aa273c8fd84e9083a082c22e85fd247210fa95ac8bf256924760628221123a4b8688680eca5831e0c11792c0a5bf04cc0a18024a28f14f40ab91470aa94ade95b81a305754b762c686a0a5b7010c12952d980b605f295bc1eb256e0af296bc5db04dd4b563708712a58b0b0479c866b09d94ade33484eca51f059417a4883910622ca942c199026e078a926c29d2235492e2c88608a487042c15d523d8aa2459c388522f88ca12128b7c77922dd48861b2836309d548760ce81e4a1c714cc104815f02ba487c8ae90e2a42322b42a8520d87ba069c2774c8787aa48323efc7df036d22066438880a317462c077520d8eaa1d64277820b10111fc63f881bca3d70624371924303791f963f087e4a3cf17b4906512f808616743d14c97806a02c264ac82f117506360c683189923027c646c7c710bd31fe2dd8c79905e215a631c237251530ee8b3855097e71f844258352972717744044b1b8b4e0e9a4e7c6f1244121ee1ba841e8a5f21ec2978297192914be5f9887b139e2e4c0568c79163631bc64882350a5e380c8d584f5191a067c883846d03c92fce43d89cf172602b463c8bf30bde2c6c6378c910f0e08c4079808b09e6148c2a88c8d115e22cc43c88e5080e19041df83c10c26202463f4b1b90f6273c5c980ad18f22fcc2978b1b192d2e4e5f9887b139e08d42978b93192a0a5461d912f2306079c631819b04ae09a47f94b939726479a897d12f23cf21ec4e78235192e457c64891e7245e32528f3cc9722be32445f9887b139e08d429786370bda4204306852d21eb43d407b515f8462457a897c535139d2e4e4e78c6f19221e0c5f9887b046a14bc07b9151017a43d463f85370a4631e464685ef256d273e4e78b9310f644bc63c91e701ea48448cd8c90a3cf2fcc8978c791726026c2978f22a3c308f48cdc78d23c144be5c9887b139e49ec64882250a5e466c279912f258a0f3c055869b049944be5c9887b139e49ec6488225233613e464687870bc2180c90e8c94939f325c4e7912ea37b0fcc83b512f98f2325c43d852f17e62c6e2f89081152b0a5c30649cf939e2e4c43d852f17e641f42828c9123ca1dcc3c98c950bda49348f549d18b2209324e7cb93139e08948de49cf9726273c48e91bc939f22e44289230939b0e4c027487b939a21ec637928490f727345f98a950a5e325c116877b139e022c92992511876031463f873f13a2324411b887b0ab21e4c64a85ed2102104c306487b992e2a541168bf30ef6273c0459251018a31fc9298c3b0e7e274464883bf06a2213c43d89cd09e614b48818c7893a3466c28084f7247a31e24e7cbf3192e2a5411689cd0a5e457c7918c91013208dc63c852d13a215643c98c94939b2fcc54a852f1726088404a912f192e273464a878b1e4602dc30189cf192214ac39e87610c95273e947919a939b44bc64b8bf3152a2e4c04a82210a5e273c4e6863705321e149098f2324a2213c05b81f7018202fc06287cf0fde0fb492592cd036e31fc0788c9109e600ac39f878d0ab2104c206823b2102419458d83730236479a969c52b0ab144be5f98a951726025489752d1913e22ba967c237245f1e4c91752c3846e14b494549d1846e1dec29789d1139e273429681e903ce460c0c2819f0332066c6318c8d0dc60d4479188471092213441d88dd11ca446c18d8149258611ec236806d004a1c3c320906520f600fc2c586510c2a185c01881050f454b361a881bd25971fbc427524b952a0884928919b018a13e49258c7ea593031407652c78a62109a962c52f1e46466c27981b5079e109c2418f7ca25f2a541109231109e1fbc3e7929301da44bc61d80c50a0e13fc63f8c792497486c646521da496493490e52c3a0fa178438584270906420a960c619018a1f4294bc5eb252d4afe44992bd915a1552946c18925194aee0cc819b00494ae60aa817ca56f18641e092b68fef1f343fb52b78c824454219487f913e21fa95ac8df0c814ace0ce9184a563066409b81e4a55f21c41b852ad8eae1d7c39e48d98bee1f1c46c52878ef64a1a955c78d0de61cf28afc78722bd4aa635b8770a54f0f04952c62108654a8e3328770a5431884141529f807609328afd20322bd4a7601880a0a5371bec19852998de2145439e52978186186c3e85295831206f2949c0c301d94a463b3828ea51f14bc27984f90e7a1bc4646528d8dc60c6a945c7930ab1242e2e9826a8a5f242c14b852e9def152477b47478ef64a22297ca9512161d1c9428793046e08b42ac852f09e614b428b8c9718f232343bd86e117e617c4944c3510e2623744245287845a02649285285952a493c64852838276))) (q (q (ReplayFast.packedGroup 6 0x36662638e249b2315242a38d911b32197c23280151b1e50ce2c994309b2317141ad93a11dde215447884791b2150c6170824c85bb198408582dd058150be36588c191f623023dbc7b700c1012602485a3071550b632791b711f150ae1de84c2a853468436851cd82ae08ac3bc91cd0aa1509e115942582f61f84458855480070fc42e2888b111221d442d83d100060dcaa11c0430f2d50862e283f5098e0f2a3d0c7a110b54e362b4938c971b31d45c684f918e5507e1f98ffaa83b15cc15f541b82020492482c273120950662bb8464a6d74dac42f54178a8e152ca0ac0870bba0faaa09c6610581504600c80b0a81f031c0648796a81b081c10793e326b2078aa05c59322d5502618e833ea80f15242a3914aa80b15242a3854b07420e8c2b8801907d5500e18e833ca80313e45a553ffa7ea1cda9fec3fd1ff54fee34f873aa36f46dc33f530d8d3e2d9698693fb16be14145b253fb89f213fc5b553f982960792950c0cb25414fde8a58484a7eb00ec7ff53f3a2ca04923e0c1010c9e1e8a3dbc7c10f6d4fc63c28619045a4fbe8f98352a7db471432153eb8f0a0d328f9d1f310994fa646d88cca7cf042c8ba514b86ca452a9f2d3331ad54f8e2c8929ea7c316449efc2df253d4f762a3854b27b717441f153d9876635129ebc60d0c12174420f52798a0e025c110877724f24b329eac6a702ae1e04187835310961f8444a88fb02fa4f4e24583b10da14a263bd86e125114f4619b918ca61b2b7c9868ae0a2271e2c889515981fe1944165812922b20a9a9e7cc790b7148a60ff9228a79b1e448f253cb8a36183a9e4c04904a14e8603783f727414f1e2b284548f871f5c3e153c58aee09ba9bbd377089d4f0e18e826ea7831bc427453bf8ba6183a9dec5d30c154eee2e883e6a77317741f453b780de0fe404f53b58b3a010c12853b3863a0b029d8c59b076201141c5425f8b8e09cc12f53af8b3a4b6a3d5c7ab0f352246448936b8fb604a29abc69d0e714c3e35f930ea487387c3664e57815a1832724c22325993896082865908a938862e8860e9c3f2144481482b854e20ac3fd4e0d84520d4a702c7810d9a37ee481885106a537ae3c083529b9f0fec1b94dbf898e11523d4c7a910bd36362b182a49b071a7c1a04d738f2e1f4a12dc345068e096c477c2bb057a00542b6824c8bcb23b433c425b9bca35cc169825b1b7e373c9b58dfb1b1a382c1628da90482167436385e50c9e38122f2c3570cfa23b447988ef0ffa21744178f690bca16da6b9cd731c9135de0bb8e2084b735cc12d8e489ae70d141a38e2484b735dc12d8d831ae60b4c7064d73868a0d1c15e856d22d5096e6df8dcf04b635ca6dfc345068e0b649214d73868a35cc1699357067d096e9b0859126d64d6497982d31b7e387c6c58deb0066193c08083571b5209046f88d510b3a239c02188550b421e5c3fe825b04a1387e9ac82c51b1a38140808e0b1aaa387c710c3b32339387e0bb8d5c9aef35dc710935905a637ea6e7cdcf0b06162c70f4dcf868a0d1c6e785851cae389633082db0579373e14d8dcf05b638929d6c015003e02d29d5c01901694ea600a801f01714e9e021817700b92c06182830f16014e962b685770c1d4e8e363867ca6db104c9b649058b8e24129d0c4c707a14e7e363829ea73b0d2414c539b80c2461c2dc48118b3616e23e2c8110f8a02829ccd14906e14e5e0168371229201829cac46709dd4e4e42a837090cb1e844325391828a060a9c7c02d10be215c3de882f00c60c1c8bd538d8ae2183a9c5c5690ae2182a3d7c7af02f54e26328934ea70f1d743b593858d321b629c1c6c70a5d4e062bb86a08bd317a43fe537f808a05dc0314dcf868a0d1c712935b1b9d4df6036809ea6f717740438270992b32542dd51db96a20c0c6574835a62e476c41a53798202193c2295377911221929bacb6309ea2da29b9c543019607f29b8c7e70f35295e1828a56a6df11cc2ac536d8ba2449a9b5c345068e4da608a866b05854d9e20c837aa6cb05dc489536386062fea9b0c3450692242a9afc65101fe4d7c152882910461f644768129061e19f29afc30506064d7609491b70cf94d6e33082bca6af4d641a28205041a1cd49ab53598b2245aa050c06d01414d5e0f1833ca6ab01ec134438d8762166c022838ca6a70eb42cd917aa6a331641818b0ca69f236c33e534d8ca219f29a5c731067d4d26886931ea68f186c32053458dc622fa951c78524a308b492846698cd24a8a9a1c6e30e254d0604b822103794cfe3c991e4a67b1a2434d9178a6771a9c36553399112159a99bc6a702ae122a386cc3b0e194cd6040807708414cce021802d00c645241b640098436043c00453318d4e055c115817b0fba224c245837d07794cbe0d486fd09d948f63bc923ca65b03340678024a65708ec969c78d25a54ca69048352a64f06243718318a57b21f495e53258f0e4c7a991c22f25914c861ba8484a63f08bc2aa531d82ae1a9c244531b89ee343298cd10b004a0aac17c511d80f64472989d31322aa30aa8f7c225031613e48f751c9860e472298bc30702aa4c5635482f0a627455469f85f11a214c463539309120222d444c855503de12225becb7d185213e45c14b7d89ee14145be530f82da126a986c4f715cd4c2e115817ca6131a9c36651c982aa4722850cf2f11ea) (ReplayFast.packedGroup 6 0xecc1d790c0a78f3b2c1d68ebaa74319a4160538f8a96034c10d537f845205ea9b3c4f90aa1259e4b3857ca6cb088c116822914a14b361f784c71b32143495fc8a511154a96118822916d14a562ee80870a6e148c1f452598c320314427884d0f9e2214472925901dd321e315857c8a27144c1ea8c870ab207fc10184ef0ec220222a9c0c325c2154a92ac2250f0e4b32922c5ed0eee19028bdc0c50c3210d2887c08509c60fa27ffc07b04dd39663ac87610e6d395637982a9066e0cbc10482f49ca308d405691509c9f062c11281bc9c67088c94a4e2b860a0c0c5b44e258efe4c221e1c35910c21ff41e193b09c47160c36393649c3b19441524e098efe08ac95f931c9c070eb48e34def8a92151c28184f91a052f2e2a285490a8e2eec5e584f51799376e27b8b529b7f04046df4dd98a92151c32f84648d4319843504dc98ae209aa6e3c58d0ba6352a6e2c58d22d21cc42bb86089b7b1dfc8f74db5898e4f1c9d04db1803e00540584daf80564dfa6d0c2c50499359619c873a9a971cc43044a1b867602da2b1c59d0ac6352a3dbc01b057d158e2ce8da11b7a36d46b2859d1b4236f46da8db10f6e0ecc0168a1b058a156c2b181770b2611d423583711c4a36bc42a885f0202221c3ed8455024a13f40da916b27c936c62ce8da11b6236f650d82cd1a8936c623c8db49b4b11ec6cb4d9f80660dc442a882301fe0a9498b919c9b3b1e743ea4a1b8b3a368450d94071a9636740158daf0202367a6cecd651a8a16746d08db50d8e1d6c3b486d91a9615142a48119005605dc8ca84c31b3e0eac005829f00c5286e2ce859b1b42120c50d8d9d1b49367e0bb859d0ab6158c6bb81290f6e1f6423c88f3274636d26cec59d0ab6165c2a4854b0742367c6a583ab077603fc0bb919d0f6d120e08c84829b0f16843d94d81808616ec18a82509ad701ec1364d6588fa365a6b1c7bd10d1356e2c7803926cd35162418d96922b19f49f485b68c9b19341b5448388ee120a478c22f221d120e3b1875b0906365c9ff8d970906028448a88f11b02361438593f51b0d23c601d8fff11e238446a2870b1b0a23c47074d459b023824478c2df11e124566cb803b09060284721875b0ed23ffc36c89151caa37bc3638def042a1da417d8db119860ba46ec8d3982160b6492a92f2922b1d6c3b4803b1ffe1b6472182151c060b7c94f857f0b2a0bec4788d851b0e35e46b58d4507f64f642ce8043116e35c4363938f198523c60ec834291930afc19947c786121e665f9817a8e1338cc2638e508e0b34e45ef4561829602da050c0a10907365c9f08e028143365c241856108ee0282326cc7922f5028623d8e430b02505c050864d1b8a36ec1ab846d1b8623c442d885711b620bc384864f0e091c26a0b8e430f8e45ec9a983ab280a36f2382c70b0ced193623d8e4308da1c14326847d1c4d1936721847b08da1c143e385810e12193423e8e530cb21e646ee831302160b6416047c79c86167423e8db48e130d5c2e382430e111c162e382430b021c141ab8db31c4a393c32787098ff223c2382c5c704e6090c2c08e1b0f6e1c1470e40a188f6390c2c0941708da11f40508dbb1c361edc70e8e27048609cc2e3870586ba1004385864f11910286a0b83bf0e0a02846e486c71b6d02861ff803104e6371c0508d628e0b0eac1d683b3280a356a050c5c704e601b41ff80310b02151429d85470a9624546b2836f0e121c14352885510be216478387c710160974050937d0bea13fc28280c30c72347492292a49ac739546b182e31b39371e13983ff006211b46d98e4f1ac6193c6b24db386ae241446a88f09b3b171c3618581122a3594380864d22d935962e382430b020d5c1b7885510b21ff440585ab0be9120e7218d9d1aca16142c184831c45359672185611b3a11b472894171b8e38ac6d985470a9635941f185c10ad611ec711803127260d7412187fd0cb24bcc6ed4d659cb200a46b24e5987da390c2b08d9d1c5650ec1b78e23090638ac72c88cd11b616542368e510076193c12682c5287a19f2a1dcd9d1c56215c417943b1cb336cc2dd8df50d8e120e2418e58a87b1b1c6fa543b9b3a022c23b84269b6716746d95439803e053a715c3ab280a38ac1d6847b1c4534e669c84f91a7d50d604584269c63042c0a74dd3876622da6d3c3b3271d15862b084771b2d363e2e9826e9b1308c43c38353223e4742646cc8d06dd1fde3fb80ee889b1e5c22687fc8ac315846cb4a1b8b3a3622438cbc309f2344a2b0c47b1c7a363c0458e430ec61d6c2368e1906ae161401883fd0ac221c47188e350c9e3fec42a8da70ffa09146e994350e6e1094719870b1435369e2ce8da690e3390c2c2943907fa00c49d088711ff5158623685611c7150e62368e388ac338bc6c785611c99368e2c283b30b75158671e8e1907fa00c472185851ff621544438d99098e171442b882f0116151ca1c943b0766336c21285610d8e368a2b0c5610b7550ee6a794351ac950e671e8e1907fa00c472185851ff621544438857105e15841d585bb1b32171472186c71bea368ea1a8dca8f6f16746d1409d8f6e0272a1bc10b0581358e1d98d62a86b16449794e258b3a36c26c8cd91235d366e2e986089b271e0c8ee4d91a38a19026c7c47d1b26363c1708d9b0116081c10781e31b2236746c787310685)) (q (ReplayFast.packedGroup 6 0x15ec3368461004954d62ba9534aafb17541f350c98b663b54857d0c9075e42baabdc66122d955e63b7876d2aef01e403b821aaaeb012c1d254d38d4e0dfca69848aaae7175c1365571877a12b41d4556f8106086aaa2d1092a8a0092ab6c73705c21cf2ab5c2d3066555a609e9192aacf070c05c55658022006405c54d18d3e5342ab1c2d30685558628c84e8aabf14042a8555d8a524cfa9e9c30f27a524264849342a93f180ca4f555b831607f2aacc50109ee31ca439c4f9031621caaabc5d704d5555644c884eaaa71a2c72c555185a61162a2ec0370f4920d611594fd116223ec3bf8155106a51748e4554f8d1619b2a50c1550d525282aa6c69f0e71552e442884e91070dfc2aa888324d555260c1813102824cb2aa3c223069d5516098818288c7118c33654b5861636229e9c1570d4e08a43c0915b296a212c44a88fb27a5550e1008558aa830c24297553f8d3e53aaa9ec447112a4c72a9dc1a504d90e261c487a2aa7314c439b55378ec21d9c15a9533aa660be2a9ac5790c6954ce1048332aa63111c98e552f806a053aa96c5cd0c1154ae0ce833505520cbaa94c53303d1549e34f879eaa4b175c6b555238ec21d6439d87390a62547aa90c7610eb20cec39c551f8b9a182a643c62f190d134e2698432aa3b0ac4197551b802e008405c551986062ff2a8bc15b29111e66114879888b31d843b384590d1a19b2a8ac5b321751e660908798aa270ab417b55118eb21d9c34386d8a8e70c0c5fa5363861e4d8aa2ed45d28e519ae1b2866b0af9543e4ab857c933f267c2be525b839602e285dc30528e51b4e156925a8d9f1b4c3a286cea12b3ae485d83b32129543606f821aa6a7147c2774e4f844a393a83ac09b23dd393e8d788af01361fa4727487fa4e221fc95344358196056c21a49178eea08a448b9508862b41d4848906d1f9a168c18a9352aa17055ca5a5509861e456a61dcc3b268551f6187947c886b0dfc3568434aa0f4144a82d045075a40f2a81c30f06162baaa80c469093553fe46e92d48a47148c91647af8f5e1b32a7ec77f0aa953ee04b8b76a9f3007c00d80dea9ef0aa47c44ffd9ffa0ecc7fb54f588ce13c2a2ed45d2849358e022838d1ac60182a79cf4b0d8e3d3aa78c88322f553be7348f4b11030ecc7984435910210d265fc30f060632faa76c5051b1153ae29a873aa9d3046424253e5a7ca42b2a73c15729b5539615493d0a9c70aa49e894e184120be2a6fc15528851e76030879b8f3a1e6aa6ec5031a2d1f7e09087dea9b70dfc353848aa9b308ac41a54d78f061552a6ac7830a9d1f7e10f87df02f5534e0fc8434a9a30cec39d50c3a1863b32a67c05702dd533635483070da11f963f2817aa993034ca644917922e2122a65c30906062f92a64c07900fa4e3ca52843ea98f1c0c45f54c582da0bea422c84511d14f2619c873ca18742ac1d790c28b47168c9e44ff99fee3fe41d78e86863f044418f521f8446456a44fc89f10911fc6299921e8383062c3f892d4837f06fc0f681c0a6af1d843ac935698f331e41b554c3966e0c3c67054c18db2130aa5fc4c308ce126aa5ecca506062d02a5dc78129694ece16b93b2a973417474c83b3208552de5ad837f16a952d6114926ea93301e4a4c54b383be1072a58c41d016952be3bf9428a95b17b42f78ce2a95706a41995149a292019a3f6c6a90fda4a12a38c04328e152a62ce93b5294f0c542dc547b869e387c368479f8ec21d64a3d4197832e1e7aa52c04d092a0e9a18fc31f0581528e11586a902aa1dfc2aa88b129431f8441988fb29415176015945ca943510c0bd82cb0d99527e3b087590a561cdaa4ec6a902aa44b2a4dc77f04561552a08c01128212fee18582fd17f552660e480b0a8ef00d4a3b549787f210ca435c079039202e21dcc37f0772122c449886aa92b0c3c6065493860a2bb2a48c7590ece1a5c36c548fa81e23b2a46c32304dd51f6114947ca9170894a14548986fe122aa43c23128f9521608582bea907077c05b548180ae053aa3fc5310a6a02daa3ec7872407480c8785187a30e0182a3dc5270e6d51e633a9060a8ef07640a7801f016151d60878464a85350a42aa54738d521b42a38c02d00c251be8a488b6a34346842aa546d882244aaa35c8fb11c551a645988e50c79519e42e8dd2a8cb01ec05a54639ae604aaa30c33125f2069405c545f805a0ecca2ec043276a516e6c38060a8b308d40f0545784fe4ed2a2ac65101fe0a9aa29d3cf06dd51463d493b4a78f03fc70e4d778b0a35da9afc2cd26bd451e1159146856f15ec15b53a38b064e8a942c2272509438e10090e2a4a708b492950c1a1824f1a9b3c22526cd154e11785529c9f13e47274d4b8b1a352aa0fc031283d380e2c28e02a2270d1488953fd80624ff2953c0cb254d49c60ca927084bb09cc12e544f82d20bea97dc23725f54ae629092b8a89b088c91851cb8a42472a473c35711cd44860699120a20f151c883544b8b3616747e95449867e511e1a1819d0665374e2c28dd2a88b00e420691f084bb01b42e3825ca1eb08d487a54438d520bbaa20c19f09d950fe02683a2a87b082410081e2a87717541f554058b4a0e929ffc04b04354fa611a80cf04353abe75793e921820ec485453e9a78e3ac2757d3e9278e3aba9f4d0c1212d4f9686283ad21d14f662ce8250a183) (q (ReplayFast.packedGroup 6 0x4412067c459173e033a04fc5c704e601b446c809e974f01140218fd2973f1d843ac8b898d3e54e240ac30f1699033ea6a91e3019d0fe63c193ec82c71e148f99212819f0a4414b83f92a6a033c5cf8291052e0fe4a9a80cf047211643b087592ada12dc27995652af2058cad181611712022cac188011d5e146c40a4b9f847203dcaed9548902b20541118ba7173e1e147248cd3060a326a5cfccf7060a329240acba9170a2ecc5bb881517412e2619b87612a4a518466a8141232d0fe622c87610eb255b45c484b708b20fe45cf8b88a2a705148cb5127848e00925cfc23901a6449c8a94b89852e0a44ad080ce87f31d843ac83372a99033e5c48291052e034cac180cf052e1a7c1fc9522819f2e2410880cf01a612bc5cf4e33a6c6524c57e4cd5866e0cc25cfc459280a52545cf4cc9aa02130a5cfc7610eb21d9c34f94bf0e6d2b6656c8b9e97133324ad3869f07f30cec19b83f88fd71e0ca9043f98eb21d8422c873709e60a4414b851b0fd6213447288471076213c43687ef0c2646ac5c48cd52b9e572c60b8c2718021bac71983f91141572e2f78d09199e4bd46264cd59a66335461592f518a9569e22c95a6a9bb08a418795a8999312bc66448158bde205256cc30f15b133266649495052e11643b0875929ba572c279956cab9703dc11a91ab176233c466e8c09013617bc7a655218bde4772a6ec4590ec21d64ab68cc9292a0a5c148845909e6548407b821d046a569c309833723561fac423884d29ba207c47287812a4e315466a8d231856570e12b92a0ab4f1d843ac954cab1f535c2d993ecaa430a5ca4a9520aa4f16cc32154dda9ba30b468985ef1a795486317862b0492572c2be4cc9852e0a4422c94952a4e1a7cac1880101161d843ac95210e721cdcab2833709e6501475787eb109e1fbc8d58bb11c663322a93c69f01ea1164a9087590ec21cdc39c8337224d1faeae487eb2ba938ae71595c3061e2c9a893c51b224d525622c9526998f52545774ba78696213c42387ef174e20ec3c095cd1c9238cc0c58cc6a24f1dbc315862f224e532421f80b9294a0054ac7553faa7e569aae5c68b09865544a91554f8ec21d9caa755a98f0a0d4aabfc305061e2c82a9fc30f2b51326e0c581891935334e6698bb480b301640be54d586761d843ac953ea38b53548e2863ea9d732e41818b66a7230ebc79e445988b20cec9c880ad0a6e56fa9c8c29708b20cec2e6860b0d3a1d843ac94ea88b3116411c8291052e5684aeb93912bb602940559108a3c71d643b38d4b8d261b625d2d1e9241d11663b38291052e11648f195c90bc21d6434f86d92baa213c45a95d118ae34f493e8bd888b31164aeb8605174a1cd414b85cd1a960a44ad08375077a169431a8393086e107c05280ab05a655fc2be4ba5abae0a5cae54b89974a2f3c5bf92f51711572e34f86052a4511663c091e32b920d4436191e30ece1164a6284c2993b0294055910a88b31e0442788b523c657242aa91e3193a13ccaeb86050ec21d6434f873b066e1b0c261845905be1dbc3b68419014a03cc07a8485021e124422b81ab043554ee8d3953b2319327642787ef116a212c47d829723c65724aeb860523a214c4aec8337193a022c22cc2970b9a352c14895a12bb60b7c16986c30b9a1d9c26184592b9611a424d85a50af9576e100821101ed572e423883b109623ec242848f08ae3abcae555d98ec21d649fd55d7852e1734ae9c2490c1555e60c19579028202e2ae8c7870aa9537642688e52ba657443c3864129ba2f72aead5c925c6483c69e55d3909e213445a88e5235e574669e95cf8f0a1902ae5d5cb199233b497a8c42ab9b2ebc5d08b8525ea2ddaa8acccf04ae313264ec7810aa257347198c9d1992545466a55cd8f022e6c5d8951517ad572e3c08bf91812545461551e38eb2478aae4c2310452088c57055c788b6130aae2c6e1031613fc26b4b9f973e0c0c57252718452088c5724ba790da1fbcae28bc9174e2f0c9388bd2ab8b334c0de55c39c5632eaad3d5a712e557065b88cc38606330a8d0c3f3208d428e3bf90a1a3423892797c51b0e6d23d679790a111ea10041fe90a2a4471dec93892232685451e0c59146ab7f052c0f455bd829654a2addc4f915890ee602d85b30d4e055c1dc528d8a821a9c896490992124a32adcc5270e7556de28b922cab6b40a481b83f12059313e06280c3189d456e33a8775045a0c2c8ad8e1f9c3e4c22aa3c30b2a8d56ce1188554a8531dfc3539428ab63074c11f55afab5e0c241858a68ab5f14bc1878a5495371aa4182947a94af2a6c1878a56953729a41818a9aa9171dfca4555ad8a4a1072965c1f5259556ae0f3847703c12b661828ad8ab530c144ae55a78606279261dc5051875569614e8cacab430d84ad055a38b4a0ea29cad39509e145be2f5916eab430d8ca9a959f81a610faa3dc78128f556761828b28ab3733dc1878b40ab33513c98c5597803e0b02acac5a50741560e2b49582ab270064008910b009d564686b83ef2165563e0d5938eab1b3e647d283f11f1520b64168848ab172cfc1878cf29943055c0aa8ca0856f513c15b50f3a1e614bc187895a8f33055c3cc5589861e0c2c58655878616329aac2c7810f0a33daac1c56b0c69334e0c5818919a5560628384ff1a114b2e1119547259606daabfc7610ece) (ReplayFast.packedGroup 6 0x48d2b48d20901d5578635395e0873718a41cd8442a6f709a406b937a80cb0d14102820d067a019419f568f858a502a93fc84f110a1864062927f018a213c42687cf11ca03b4b03808b0bc2108a954c54925515a3633482c2ad17026c724535d8c9e04049ae568989320ea232cc6590ff1110611e807d08821dbc31794c8ad0f08d40f25431997e2db20f8c58d286103ae07581f101e157f63be884b109a23ec47295fd0da11fce0aa87f2ad0b082419752d18ef6062c27f8e48a547031495144d989ea0f0426c518b845a03148c5917a89b3154496884d8a5d7484c0c492eaaa3b1bdca8e568380865a062c283b3272d3fd684982731fe959fe29b961aaadf09a403f956ea7db1e0c9f69600a4eb088493a567bacf63d3a4b1c963004959f6b3e954116a159f6185830f161d2fce1148bf2ac431dec3c08d18820b0414b10567ba15a0ffc8755679a1520ffc87356778ba20fa2a67d4cf0435468678b91a1207959d620f95f7084d453e2c4914ea60f4c1c61885f11a85181e2bc856f0c0d59ce35a82f885570aac17a5671a5760782b37c03d0b2a0dea3d5c7ab04a147e6120804302ee47e2b36cbf7060a306ab35c59d0b7159a6114822d14c910d63108434accf167417485bb118e1684411825300160a92b32c24300da1e5a6cec1291b3a018a3e1c7c30251598e162961e9923324445b51c1a83e47047e9560d8ef617b4b068126acc3193c22a511fac02447cad4565f833e08dc28b81e48d0b1a54342857cacbb0d243188770acb7180c32556598a3e4832ab0c1a72ac12446488870eacaf0b6c1975655861e0c1459256538b1a181ab28c08b083d593e0d486fd065d2446488964d90a20d42b25c62f0732110ab1ec3630b1a58f2ab0c1a300490f6e1ed95608fdb0c1c3f65649872218bc2215647887a10fc3b38211093549860d492608deb1bd437c857cac8b18a440453fd8b164ff2b21c0d308855906169824cac7f00dc058563d8ba215f2447c6470ee1172e44788f280eb150c29f80750b960f4a9d1c2cd27450f2e1e596292c6558ee3c7864aac7310e4aba5637882658d603e80b4879b150c29f83cc889f193c29f8541089d4afe29f85410c9e58cc95f844eac6714fc29e9632ac6314fc2a0864f2c620dcab19c70b0a1158c68bb844eac5f01dc03e88088797150c29f85c507950f3603783ccac5b06d428544518a7e15040808450ac570f34b14ceef1145589e20c80b6ac4b1e4c84f562383b647c2b10c65905490f462e283d09b4f167402188551b4e168496d561f807a1654126513b8c5244ec972537baaae4dec404561d868e1ad43b853b9810e4ee2b0dc33b079d586635986d8a9f70264a7d52d7836a50b27d6c67518193e761b2845b23613e4619292d6857b19a415e46679f5a3e441f78f9c8cc7199c33187708cbb197432d87709c3f08b43c08e1f06a5585e3798332ac2b04d40a391b0ac271ac4357857cac230d4c0fc884b0fc24b62b07c22d06062fcc942560d8e9a1c3ab05c5d31ffd58263c791b50d5e1a0c36c56078c321902994c22d2651581635386d0a6534ca40775603853257b606e86332bda1cfa96cc22725b11f8e3f195a8ac031e0c98f50a18efe0c2c85055ff8f121cdaafec74f0c8543c618790f0a8b3188429f884b109e211c44a9373117e13442444067846a5164032c73503c50006033800100c957ee170940a90b33da442c850cabf3051c05781e8abef17441f555f587425654af9c5a70ee157c630c861b188157be09d812f069246c410d819b250557b68c0828eabd7012c1d155e9845a0d42a35c5b30c3651ac99d55e5845a49663c2925906a1549e3be952691d3266c4d389e923ae2832471c6190efa16cc32188e311d22254af255e7a65203b2af2c88529a5578e1b1835f0af215bc304841cabc316cc36855df8c32524a91ad23501e157764cd8024abb315a42b88608a8d751ac32155d787420e9c02588088383088404a81c0abab17641f155d18b9e1822ae7c6910db1573629a83ceab1f1d843aa864aa5df1df4ac752498a6a480e34f83ce90431e041189202825b095c3c2861b025a0a0c0f881f725dd04b6410881f107a211c18d81ed241d049e3c29249069900160968005024d18f61e086190eee17ac27d86e10c7a23a4436888509b2572e0fb8432ab4f34cc69f84ff17ad4e9e01593a699ab1bcc66a557b85b655ea9f3c2d927cd544e35c9512a9bf0c1ca6f526b8c4249aa369c6b90da5148e3788522a98b1afca6252b98df24ae291cc339247111361ae844c80130d8400443c38b360f0a415c24510550fe61fc94d6ab43414c78b83ff207955e61398feeaa9b1dfc2a8554987fa3c5a438c8711a1947c620891f0aa7317541f15535a302107aa92c17d0fc60d2aa91c50910b3229442c4f3f87de3cfa8e1c58b0066470c340552180fa104c05c50bda1b642f41d88ec69b231e0c6c85405a80a56a2a80c2a9234d51a63c194690aa15356234866ca97f36246045495891e045aa49d405241d516e73083b31e25399e73383ad1cd94f5611493d4a80b47a4ae7535788ee1cea8f9c04328b5478e2c7951ea29344248d44ffd882e1cda7e9c64f0cfd334e3b087590e724d5c34591a4994b40f474983b320a1326e7fe8e86973f3a8c83f83b320c92c8e1828b22817710dc05d48d9916e00b48a444598066))))) (q (q (q (ReplayFast.packedGroup 6 0x2794069894d2a7e4a1202cc155125e08ac1aa84d9254e0f040fb818f032610c4219838107061d3c18182f100b21eaa128c22b0ef21544456887d0dc2055c128874f0d5a27942018a2b09b20f04ae54403845614f4b5b96f31366253406187a7032a27d419a82a905c909462a6848709861de42a888b1112a1b84456853d06c20d8c244844904a228ac1e1d729117d09461d582c507820d7c1b190d31f32116484e405380a61f84458949a80a71d2c388836106ca014c98781f58a9a06461af83612855014ea9f822b0ef214f41aa835f06c20d940c8848509e6154445888ad11f6014c44e930b02fa25fc492815103ea055c0a985330a3a27744ec89df09361b8491291710d4622fc1e282510d9a1b442cc84530ce64ce20c8c119029605ec0aa897e80a708ac3bc853d058a0d541af83651066014c128819102aa1aa4a6f94cd262e05ec366824501fe160c2ce8043023200ac47c84850fa613cc2d088230ffa15449ec8921115a187c9a241918ef2014c128889504560b141aa835f06ca25fc492814b090a13cc299851d0aa227644ef88af10f20644080802b02561f4c3eb87d9110e216c4798453266e3894b02859b1c0619cc2f483c30805094632986710d99064611587790aa222b444e836106c60d940bd91cd02a207d44ee9225093e126c1e089d70ece276c02d844501a624e2029c833112a08ac162835f06c20d9498e805302f605544bf89dd0296127c7c68f95075e275a029c22b0ef214f41aa835f06ca0464015848509e6154445688b904a203f409587d31046064484c81950326248449289dd0f2e127c02989d692431aa4a6f82a70d9906461aa836306ca498428e8981124225fc0c89423262d094644e84f300560d8c1b291712132498428e8981142625fc9a286d129be1fcc98b82810b3203fc020825102561f64403509986be0d841b28a2f13be127ca6689fd07620ecc84c474b92ee293c115877f0e9613cc2a888b910a243c23a5c9770e96293c115871106be0d942428119293622c43f08dfb861e05ea3a5c36106ca055c0aa96f88e231c4452789770cde1dfc115836106ca0c3c6fd86cd1c4a1aa4b7c47118e2211d43a54a1386c20d9435386a92d991d2e337874b0ef215341b0836306ca1414b618953132a4884274822b04121d7c24d89890d4e542418792428e970d8c1b2823123a248f445788b90db61b8446e885109d25c544b447118cde11d43bc835f06c65abc38884f7142628f44b4822b2a120c3c425884911f6237420e86cd0bc21d2c38747118ef2153cb578779115e22e446e88510e2208acb8ad5092e2a28f2388d6af12d21b843884a1389ee140450957298c2610f2b93c0d308895c963bd9328ae471b8c37089ee8c871e1432157218c32186cb8fca272d6e26bab8ec529130d5c6e45a9366a8d31864a3457198a52260ab8bc61b145106ee111818b03755c56370877b0e214ba69749326ae27025472457118d6a0bdab87ceef10aa507a407c805101e0412b86ca4909f628e2b84c0c52e1226fcb5b89a2ae171cbc30757098186032c49b9707ade626fab42c2a905ee0bd43af9684ae0b369c6e957038c3618644d496b7141d2356b5b89b28beb162413985f511aa22daa37d46f00c55c0617096ffa7ea07a2b7ec6d92df71d7c39c56f993ce4c3c51b56f79fb628b2b69c4f30a0a13dcb6956f5adea00841af8537015a59d2b7ac51f2d8d5bce1b083632b3d5bc628d96c6adc7180cb7156ef845e03b2b76c22f25c34b842a856eb8c363642b74d0cb075a42c2b73d51b21a15b961b083632d615b26b6196c9132d5b8e1af83630a621072b70c51d2d5d257e4b4926112bd5b7e1b0836502aa055cb6ec9e12db74c3c51856d992724c3c4a156d7927a5b561af83611d5d5b4e49996af12895b461af836107795b3eb678a430f06292ab67c77d0efe2902b64d6c914915b364bf930f13115b2e04a891cad9313e451f56c786c60d949e056c58c32364ab61d6c309fe141451c56c3932213dc4c556c183b21212b5fc14b09095af6961802106be005c1b180b1083d145e28b96aead771f344599600ad73131c76956b78c660d841b180dd08895ad6104820103c95ace1b083630c521112b58c62908795abe0cf9220ad5b0ec484d448181ba1202b39c2a92ce547062c591c0ad5717ac6c856a984664bf2b53c58d0c155a96395871f0ee15a8e2478484ad431e24ae7569f8b9a173c3b8530b82aa0c1c985550daaee5432b4ec7550cd94e062b59380ad370fc482356798a3e1eb262fcc5f060659e21c4c0d707115a66341868f0af959e617e8b1898bf317c1848b28a79f16749e748a1acf23d2a374c3a90dcb15c41f544d58c1e17448d0442f8b16161482f42a78ca20a9a202c03107c316142ce945287130f8440441b98c52568a064c0d32c89031e1e0818b1142026c26a874d0dca1ba420281b9080e112c219842f0b1200cc06380c907115a5e2f785031b215a5629b8426a9fb08bca7e56678ca20b24b3347c58f8a097ab49c6fb06654dde9bb838c8bef0ffc2fb9012a9f753ec53e555b8bb213841f453f1810e177413647b186260d022f4c5870c9e17a47e945f7880211cc80d408d818a088c2a195a927e2213caad884d11ca213c44287cf0f0a08b4b038619018a160421980ed0b8a025404685f70f620f4291ac22d012a) (ReplayFast.packedGroup 6 0xe04b708a388703014c0748a4914861dd44b7857b0ade15e42ba84c5061e0e0450a970d04520d3c4cf88490be253fa1e1ca15149215ec2b785790aea0d8c4cf860f0be241e21dcc94908062854524857b0ade15e42ba9287133d0e0602980e912de290c1288991061e14fc1b4814b14921dd4b6f835f06c60d9429984850cde107c1c080ad1292100c11383b9093e28c43668901113207f4265931c877325244b7836306ca27fc02d8ec1098e3b1a1c0c35f06c610742f0891686d30d841b286a70d525b72178c6e10a7e17acb9088bf1186237c1788a272d6e4d1c4d742f1910a21b41e095cb244903a6128836106c60bc41b480e9095e12741c089951306264c2d983b90a2214944c589852b3e18f44c343b993260d7c1b183c30c0e26142f5959121dd0e06257823d070215e41aa835f06c20d8c1b28517029614a424283c30c3e19bcb2997230772112c503892713f627f44fb84fb0bd6199c87790cb216243b486a85ab0b5e380c22483c50ff1112e2f486730bd60d7c22590b3216216cc27d8a3c88970d84329844a8ce7286450897030b661a9ca17465386c613ec1f78a3d0b66435a225d0ef075a432a1dcc3c30a2e0d7c1b08a051476285c27d89a10be25ba487740e9895e09441af836101d23abc4c140e9893a0944178836907020d7c1b2814b0a5212140748229070f0d7c1b08eaf12c10e063bb8775149503a628b83b906c20d8c329820b01d2184c2228a2912ca250450f89f9145616cc02d830f0ffd03a628b83810bd20ee433780e9078e0e1ca17844b129616cc49e444b8186112cb5b8965143e4f544fc444b936216cc4d343c7929a28ac06188d481d3145c1c08653030a17a41e3867303d2022c1c38973140e28d44a6815700b61e9c3e480e8870f15ec2b785790aea0d8c3538967128628cc4fd844b070d19ce2b7857906be0d8c0e4860921a2109450c86a71421194e11b856f004215e41af801706c6078c30494b08c3f0cd490e45e98a8214fc51743818db61b8c37097232a560e044fe8945147628f44ef84cf8b661fb21e3c8bf108e0d421dcc543077225845038a0513f624f44fe81570eea1a9c30c80c5044e1b84461912d1132221498e84cf08650ee61af836106ca0f1c225837f0772126c30f805b129617a44a6461f86be0d841b2897312e217a62d990c9098e431a24dc36106ca3afc2638ebc8773251451d8969077228f2225c57b0ade15e41af857506c20d944b38a35128628cc517805b0b665ae486443c78af615bc2bc857506c60e141bf8967146a250c519838780b616cc762438586be0d841b1909486d30d841b196e5095e0da41c38933127a250428b8529258612744a2893f070a250a1c3c4af0f265b941b083632aba4cfc90b898713062614288849d131647644c44369895e5b942bd8023003a15bc01085790aea005c1b0836306d2254c4b08965093a145c29492c312ce25a44b1838586fe0f0427d90b886d30384b72835506be0d841b18365093a126cb8e8987143e24a44fc96bd0a2e052c02d8a0f144213ec7618ed11d7e39ec75a83c7078a112c2248385070e00cc1b487a289370d8c24d89832e32145c0a592c313fa27dc1e084fb1f363b0c0bb904889370d8402d849b0aa30dfc75d449b893a0d8c4c485170a524b0c5178a11078213ec761438380b60314113815729b647d444b42f184a20d7c1b0836306ca25dc52789970a2e052c2948a3f090a19bc257849d141a28dc1788a4d2dca55749618a2d12a228741bf805b07823ae2178c6a70efa16cc365890111fe226447294e7145a5adc89489b484a3014c0d682f114920e0c1288a1c870714941e196bd2bc50bc602982f1070625bc5218a150c3e252424d89af2de6289c06586210aa1126e30f89490eea087cb6f892d06aa0d841b183652d6e289c18785e90a86212c427884710921f843f7886d11ba4dfc08d811f052a2904b90855103ee503c3df86531472498428c84e913e248843af93450412126c3538a308ca713fc82092d5037a17b49db461fadbe0d7c1b0830f2976016c1de89fe8bd30c3c90f45518eea087cb6f836106c60d942a88a390a324884274818504121d7c36d849b251a28c22a8c775043e5b7c1b083650a7e1b840c581fd293a230c4f086a72db5100e06280c32e3d0e0e0d68021002e0e0c05c80b10a4a0f0e99f95e287070bc42b7857906be0d8c1c1860f0a4a107a1c1c49d095e0d7c1b183830a4a10921c1c023003a008400b8a1912c627dc9e98a1087030d8c1b2895e85e306b4128c3ed0ade15e41af83630c1e5b9a029c74b24c6014a0c9c0c31289063e1b0836513b64c3c50f405986c20d94b6c40538e961de43888023003a00841af801706ca014c4a9814b090a13cc299851d12c625a4370805912ca0f042a788ad10fa2274953922512b207dc9158971031e0a54498418f8ef2153c45788792206255a02cc9730a7a15ec2b785790aea0d841b18059093e5bcc4b389310d4e08bc2a883c3115901664b9854d0a7a0d841b1836509864c3c2a7895d115a22cc35487cd117e184c22280bd01a624c411780ed0132255a029c74b0ef21c441af836106c60d941158053132a052c24284f30a6614742a88a19147a22c445686e10fc220cc43e8251146a4c3c24f89e5140e0164515818f2d66111452586132d55063e1b08365261e)) (q (ReplayFast.packedGroup 6 0xd9425b89ff0b66433c86d84cd222d031eb6a80c702f624f4128d4fd11722144971417b896e011a063c047096e12cc06396d513fd031e02380530efe031c1a795b3116223ec0bd838712f609441c089a30cde4cec2d9829313950e1e3bf95b311722144118830b06a50e061af8365027e0d5629a848482f71dfcad988b910a25bc40bd9547138505ee3bf95b3115a21f4458889509f252d412889a32d6e26fca69817b0c320f042f4425184621dfc1b0825105e226fc89092ef13950d3e3bf84b72de200841af89fd069e260c4cd907523de27dc04585312de659d21a7c4b7018e26ec1af8365027e14d4242866f032708c4850417b915a21f4458889506a9031e3bf96f106be0d9434f83b9028a033c24282312b6613cc29884b7116222b444a887d018e064c1a7817b130e260c1e08355a9b60dfc0fc8430869f031c3bf89fd14420bc4a6989ad0c320a4c51d4193818e1dfc50789f705e2534c4d486190526285a0bdc18b0efe56cc456887d116222541188023003a008400b8e4f02f613643a694d32bb905ee067899d018f0d841b19726808f014cb788023003a008400b836106c60d3c265804712b625a44a9869f0316064c43e889d070225bc3bf84f9044a05ec45787e910f20e1c06783c312c6031cb938964818f247c2bd856f0af20d542ba80c72a1d0f0e029835f06c60d94298848502325944486438792a624c41c3857b0ade15e42ba83c2870f5bc44b48dbd12a50e06023838686d31e348f2419380a65bc44b488ad089605ee3bf9366808f132c02996f106be0d940ab83810d3e05ec4c5821f008e1f744568193090a04646fd4193ade213cc293954d1471011e02996f1099605ec4c5821f0702055c2a088311126011c3d38185031227bca7293d113be0a6c1839442808f4cdc98e80532de205ec49584cb13160d3c3538541090e1c041af80bd06d228e43bf84c30756526c45a8193144210b44618655061e4cc408c811b008d064eb5b96f3032626b21b4d6f106c20d8c25789fd29ce10fc510417b82f61f8442581f5861e1e04706417b82f6014c1c08157099615040fa83690d3e0d7c1b2830f26fe046424284f30a4e14c44c88949142a062c20187f50fd24d020fac17b00a60e0434f815709961a9c2bd856f0af20d7c2ba836306ca0c3c3c0822926fe046424285270a62264450a96f3144e0f040fa82951482267ca8d860b013617bc7a241f5935e51641a9417b890e07d208fc0c50186261cb5b8978808f011c11581570d4e0d540bd90a32852047c2c18383291e19fa1c1c58310ca218a1c0c15709960d3c02996f10046005c0a7897b0706270c49b838113921dfcb84887287070d3c26580170046053c4bd86a702ae087c1c089c91c121dfc49180530e020d54b7989bf21e605ec22490a32852047c08d851b0c9e160c4e1867f291e21ca1c0c05306be0d943c68527090a12bc33789bb0702479449b4381870626fcb5b96e513460e044e544cb869e014c1dc895b21e6132a2f4c9bd2dc6272a265c053077214d42248c6f139111260ab835f06ca1dfc11590a3284a19bca7443b98a6a0d7c1b2869f2d7d0d3e16290f3069e0ee4a43896e87730ee4637805287730d3c02983b912a61124225c96f070f12bc1c34449ad8e25a41e2c4f929690f0e04a950e87730d3c029857b004600742b780210af215d400b85350a4e14c428d895312de258c4b4877f20ea543a1a7c157061a1a9c02987810f320d3a1c2c9e900b624ea1a7c2290f020c341af8365069e1f1c425884f023223ec45a86cd0cde121427985350a4e47444c843818efa51aa0bdc35f06ca1dfc11587af02f619bc3f08485116213ccaa64369843e089c499425186c2186c31089cb224226fa029c053019315bc00b824c80a7014c25980c922be09444cb8053096e28341af83612a0e014c1198a4f028a0da2128c053096e28342518a37149e03241af83610702541412843818192014c0a28381249e25421c0ca4f04720da6406830513cd0bc6310888284a31a9ca4540e9860a2082064c053096e27fc064899114860514074825104462a6c1784251896e27fc0748991040608e41288a412e42058a128c94901d2264452487750af615bc2bc857506c60d94b598a2704a227c493096c91472267c0c5971284a325242518a3106d21dd40a2857b0ade15e41af857506ca1b8c0c482510d9619bc24284f3070903a64c88a490eea128c51881450b662904b728a27078627c41c080e9031213cc1dc43c3932215ec2b785790aea0d8c1b292612d9228e40c5899f2e260a5c4a4438194921dd44c889f12dca289c0c486e306c20dfc1c086c7068240aa1dcc57b0ade15e42ba823912920e16b89899e81d312dc4ff899113e2062452486e30eea05141af836106ca1214251866f14620dfc1c081ff24420e14b648a3909360ecc84d40c99492290c3ba8053028a0d7c1b282332dc228e429f86e10192121430f84a3096e19bc4f88a3113fe06540748a4107025b94513438193e20da412886cd060a0bc640689e084a30da448088f7113220eca6d9517063205444f0829b05e903a61b497210b6650ba064ca492dc228e41b4877509e614cc50a80c905e22902064c53309e65b8451c8a15149215ec2b785790aea0d8c4cf83b90be2032451383c124460f0c19a89f080a7014c12880e91322) (q (ReplayFast.packedGroup 6 0x528a32ac0d31011194e3c692988c7b13cc901462184fe0a62303c4af0a7117a634f961a8af718643c1822f23b915e6b0b833c8aeb1decaf4456f8f16596a2a8c0c52651153e0a581e28a2f108c239842089e308b4ad444d9a7d6134e2d995fc899f084414744cd845a577a265c2970c15129e30c844b8462524a224c2e91e1d1116316828e885b08dc8ea44038e2e1d0c38a43b9802e48a405492ba870b18ccabe4365832a1bac18d827b103621021b1c61901e10d8658c85ed16390d7e36a86d70ee10c6667a8bb109fe33b20bac03302e90bc635885a8831f00cc0808175a7e60dc208fcf2320fa06d47be40f18f0a4fba064c0c91d3a0ec483440c9875e0eb4754401d84521f8c9bf4017ada20074b6a801680b3162c1b84023846a56aa00ec01d290d005e2168016803b5b5400e96d112c212e400b401d888a00741148309240a272200ec01d004608ac902401d80b20074b68801706c21ad4064835f00420a4475788e880b3005c02c86b50d3203c40748a4081e30164b68801d0456005c34c86b501d228141b08365261e28cc3c38363052226c4178959f145103a63c786d880b30074181844880470c0c4f0401dada20072010c7891a9500760648017004215e41b1836508060c0c0118175003a0a4c1e397110412084414d826f051e1d842788385045201644a58785128a4bb488d405984525adc02d89f9140a112c2a180c50f0a07f442795e8804708a4b5b836106ca129c011805901e20ee40c7930f01d103c6b5b8a1f052649645194023894e5adc011893b13d60a4c1bf918b13e5008e25382292d6e008c4ed893901d3031407480ee80475adc00b857b00460a4c1e397110412080414d82c101e20d842a8894081e3055c11496b70996224c07887cd109a0d449078745291228a2078c4cb107608a4b5b80ef01e20314514811f02f21f84425920e823f022c06281f704525adc08c8319023e4c9c88d8a2d2de2288218cc1e106760c6437196f6899708a4b5b87c9108e03bc062920f1451129e11496b706c20d944f489d7127a27e49878543018a27ec22581570fed126e3b0873a889706540c489fd2dc2260a201c01708061ad4064857b00465c4416082db0db21e3c14c442d896227fa201c0c90606275400e8939134a100c42980e98452005c3e487cd11664c944f084a713ba15040ab87a7032a06244ef851712fd032618180e9019210b449c844b134a11144f087872da2007498f910d10a5112eb5b89db08960a4c4f1444b927208a400b87850896278498f88b30f9a03bc25a801c889724e400b84a713ba112c8c5837f0976275a225c01709760072216c303019210b4224c29713c510b61148017085a12c44f0442da9ae22e4428920e8193005c21680c8888b12c400b40e986120c0c00b80e92d6e111406289db085a26fa222c303061203a422282911271111600b842d06060c240748291126d03a61b1801706c2100c35a844501d2538c4d189370196567c4df4445817a005c010857906c20d8c06180c5134626acb3982a9088903a620180bd089203a4b598297126a032c4a040e9880602f400b80210af20d841b180e9093624d449b96730552112c222c209088a1d8491b449b802e5bcc22584b1135d112e00b80cb0962289a224c017085a274a074c403002e1124074842d13951126b6991aa81d3100c1b2836324c211244d684f72de603a48e888b311ca49144cc444981965c1c00b842d85525c42201c36106c6269406180cb1272567c4ed43c78d6a0bea1e2c02d28dd0f0e36f86dd11750f0635483050d990ee61b0836513da4c3c4ea43878ebe1cea1c0c18b09fa5a2a074c0e92e2e26aa1a7c79b00c509463be84ce82f708a4ad440e98c3218844d840c78ef247448b392d480a717843a340479d6a3afc1d68ed4802f005c0638973008e2534113805314565adc4d980e914865b942578a4b140e483c02d884f0f9e214a074c047002e014c1e380e880a7005c023894d018a014c0748a4280a7005c023894d018e25cc02996f1147a0d841b18527093a12bc51a8a0700b60dfc24d8eb881d3005c063897300a65bc451e836106ca1e1ca43953f21e64c3c1dc8a35228e2652023c017008e478402940c7802e12cc023d2071485005e00b84a302f6031c02380e904a2250a074c0e9008e05ec06380170946014cb788a2f0472203409f814513120f144e040e9808e05ec0638017094603a44ee41918a62121200ec9d700b624e200bc191093e05ec1b0819106c60d94b238053002e5b8c31b930f018e1dfcb78835f052e0e0475788b1115a25844fe89d713f227dc47d887d060e1aa4a6c94cd23924a9c36685832951005e1b0836503224c3c0bd80c7008e014cb788363069e591c1c380e10efe5bc4011801d0042005c1e0949b0a9e25a427c84f512a65bd44b143c186be0d8475788ad10fa22c447d877f12c2275c4fc8155060e53348e49427005620d46b1926a870f1dfc29e835f06c20e04b6b8eaf115a08bc4b08a0513fa275c4fc887d02aa1aa430c80c50f4e134c45f4381a93653f4498434f893e06460c8817b808e127425796d513f5031e0238a3106c20d7c24f8eaf13fd011e02996f106c20d8c02384b3018e28e40bd96e32dca285451383c1216e0dfc25b89fe82f7014c02384b3018e2904b9096cf2de228e4353854106c6) (ReplayFast.packedGroup 6 0x1d8c3ad8207041e0b8416f873703c6262217fce35098e394a050c0a103261db43ad864a853b0a4c62640a192f21324050858d05fe1b2c4b385450fbe0a7465649678ec6083c91c93bf06651f7e10a876905f10a762a28ccf058a0a749a58dcc8d970bfc050854512f213243b18215041e1da44c487311b9a0cbc66782f92b490bfe2a3854922960bfc05085470a964f6c26489890e6226046fe42ff858a13cca0640a1858a13cc050940d131102864bc84c9032602842a28769061603a468940a192f2151426485491a0a0bfc0ad8cad01422d343b4923a85ff15144bc84c90a8e34243b1875b09e61cec0ca819305fe08b414b8ab2832b062c0ca8bbf0672333a17fc5450a9633fc29d834b109e4dcc0fe82ff1899028627982c50a8a25e426480a1281a2efa17fc0c5052b0a5455940a18a9225e42a284c91a0a055c2a38d090242062c05082ff0fbd13262a389790d9613244bb8967132625fa4b3c6cb0a8e25e426489770326259ca434977a8022b724b3c9890d3e25e4181830f042a1da407482fb195d1b2e264819312f21da42a39487132e1b2c1848967061e25dc34c80e8932f521c2648979132e59f43ad87692b9d265e2798982932b2adc27b8ab093231c2ca1649838ec61d6ca6848c1808636b2264c8c1099125de98d8d1891830854103813f030513262648979042a1da425c8bc3290e0c144ca44c992f2151c27c84c909723432264c547042a1da4a43830505f632aa0c9c9790a8e064c26481ad130623044c8897709f2342c30c82250a8e12e468694d7116222b444a887d29a612dc66d4991823215142a38d09031634449098223132123062648193023225e42a28547118234246888b4d0316087c9098991909e1fbc05081b685ff08542a2876905fe0bec65648c1899225e42a384f9044a342ca6b88b910a2484a264c19312f2151c26488c1027e264436589930296259a4c9c309290d264630681190a8a4c4c70781d901423612460c19308fa13cc0c987630eb61cdc9f0873a8d97376c5a544c992f21514225d207177d064e4bc84f3040e083c0c981e3132626445e0876313121d6c27989830c321e0c26487370bc2112a264c54712f22ef44bb89890a7619bc34f869112fe2f0c35389970d964c2426488c0932f08543b48301132b0bec5cb4991832626446cb49939b2e13cc10782070326078c4bc8545177e26460da8d7e931325e42a285470432345468484ff177d08664c58bc509ee2ef20c9c21909e615140c98989240e4c4c723498b89f21414687496792f215142a3896718f526263b1875b24d1064e0c985470a96450c7174193843238e44bc8547098e342c60a81931a1e17b472341938a8a151c4bc8d090a92340c27987630eb61cdc337869f0d2231cc0c98d0c92ff25e42a285471719086627987630eb6183410c873b12fe261e19d935892ff08649d485470a922614232854b228625fa4c2c5770ada182a4bfcd971c8625fc71742198c1a151c2a5914309e61db410c8549040e083c2c687310c1607942bb85d3275211941478dfd130a1d8c107833112f2260426384f91b862e8c5bc8257170d26163b1820f066225e42a38c15199a312c12b8db8930725e42a285470a9633f467f84f9177126064bc85450a8e34242638e0692f325e471783ef1c3211e46d28e4312f238bc234897f9c9a38e426381010c9e598444388ed274637a24bcd3dd12f125ee00893aa92f3151c2a591431c8e10046bf49779bde2f2a029c0530c9525ce1a285450f1a1bcc49c45158a2a4792447c649111d25c62fd86010af925be2fe8605125d1a5e17096568d0f1a5c343857c92d30b340bb935c92cf556463a84fb191525965c884ff19150a0e141874d248d258e1d38eae92c314048d5495f8eee17ac9a3495d82ae1f1a4adc61b1b25256602693fe838313fc0e04957812a49424a9c93303c525460ce83392d0d2536119919703c1113622693929297036c012494983f205f24a2c531079d250e206912b22861be403e8039288a02d48a0851d2d0e11c4a204455820211524a0c8fb0ccd24fe03c9566927b4cbca36926092770894b4b45bf8ece1d6436c45bd8a025aaa2adc5bf0ab616f249cc5a52be5219e43385a2802f005cb4c4685802e1a1237ac0170de924de00b9560926b005cb384933802e4aea498c0172c1124be00b9612925b005cb0a492b802e57ba494c01724d9249e00b9148924b005c6694923802e3272490c017224d247e00b9592922f005cacc490d802e5512480c017190d23fe00b933c91ef005c99648e9802e4c6246ac0172505227600b92de912f005c8ae4883802e4472439c01722f1219600b90e29083005c4e74835802e46d2418c017234920ae00b91908fff005c8ab47f9802e44fa3fbc017226d1fd600b910a8fdb005c8844167802e059a012c017004915f600b857c8fd313e492a47dd81fe194441547c9845254923dfc53324151b7611286dc8f5f1ddc94b46438c36190a032d35900c91e8e3be95e08f371bc479747998462447a366c7810d991d2e3c395b28e8b169cb44439b81b60e6a3a1c6f126a51c5e11896688557059415547158836520a388c3372a0118ae03d8f90871318ac1c446df802e46c236ec77918751b4618094a08d9b0c3c3cc42b78d720ada365c77f262119ce06d89cc8ccf1e0485d430d861a)))) (q (q (ReplayFast.packedGroup 6 0x303a4acd4ad19be17c467c43e787ce0f942ec84ec80db01b44ac493980da24e2447c06d111d0d7e036835e857b01b415e496780da52024aec06d2a1924ae036969e922701b4b5448c180da5a92449c06d299d220e036956e8fff01b4b4647db80da59723e5c06d27411dc6036892a8ed301b4abb466380da198a32ec06d0cb91d8e03695f48eb701b4b0e474180da4fa2365c06d222519a60368668801301b400446ad80da4bc2326c06d25f9158e0368882821f01b4087454980da1ffa2a2c06d2231015e0368056820f01b4083448380da1dc210dc06d043510ae036866328e90c0639f8b92843301b44ac83a4842b2f5410c41af81fa06bc095420f8cc24eca092c4b50a5d02862c5820e80db37a4050812500da38f47218d45042a1b1c2398467085508566a280a10ed21d6c36c8483060208542b181770a8a384416982f91bba2cac1748dac8a8b0c0405087690eb61b642a28d450ac605dc9528b690f0e15245ae802b1c8601b410a858312d2244c6d682fb16560bac356848d112648422b1cdad1c8602846b48d45090604942a38d4f05a6355a2a3c65105d24f1c3a093a2890702843ad87690db20c0410a87690f9510ae6b48e271ca604046bb430180da38f423b919485ff54742be42959ad6081e2b5916a83e30b141a14175803e09ba092cde91b5a35141668e43058a0284b0f8e271ad203e66d388e6814301b423a8e3c80db120c092806d02e215143b4875b01f21b642a484c30756259ca038d97014205dc721858502ea36b2092c06d02e203e44b384691b2e02840bb8d5881f311e40f8806d1b2e02840bb8d56814302841f68d971c8603e46f0842b10ae20bc42d88db10be1f6c42a858506ae01b40b885630a8a15242a3812509860eac2dc8637040e259c6fc94071b9609143da82cb0ca206b448387fd0cfe37d42e0870112ba0924304420781f207c46ef41258d8603e46f08e430ac6368c6a940f980da05c4050875b0a8a15243b4812480db01b405082150eb615142a482070ed203e42418d59030604961ba8479298103e607c80331a8903e614a84830eb615142a4876901f21b648ca84c281f31da410a82fb1a8a390c2c280a107da3fec42f87db00da03e40da812505fe03fc09482c71aa50bfe6e695fb1ad904963b4821505f60b6c36540f9824a001407c80ff02020b146ec90fb1bad0a56721858501420fb47fd8857105e217c3ed836700da158c1d584831b5a0a542dd86c308d619346a281ad0a8a151c25b8b650d3e1d8a14ac3ab1c86161403680a109e64c84a038174841f0b2c8df41759c86354c6b48d4f0d8e599a036cd450eb61da408c806d041e05d414a846b0db105d608c806d041e501c72180a107560dd417f8de11b96161407f8175233a06d41658d711bbe57ec6fc42ff81420dd41d5811900da083ca03802b1c860fb418087b90f7a1f5c42f82ff01fe0b1c0944301805623040314295823225fa107c207042a060c05083ed12ce37b414a84791c3501b610382150232060c2798545041e1da42a3844712ce01b44bf96a116ca078cafd81e480db36b405083ed07560dd403693331bc101b608c8207042a060c22389671b5a010c01583ab00c61ecc120810106ba1e5c05083750602131c4bc941707da0a546dd806d12ee35e24bfc207042a060c2a28549098525e605083ed1bc60a5423c8e1286031da410a82fb040e04640c184f30a8a083c2a38b2512ee078c5b28adf0d221a7c0da8b63162a0c046b849778b2613cc2a28207041e151c01b95fb03ca4c341264967814213cc3ad85450a921da436c93210985259677788871b6925764b2850509ee2e3a082cfd305d223b441181048a973da442a882301fe19449e3858b1ed20a7442d8307269d07c605084f30a8e152cafd81f08ec7028427987630eb615142a381ad036a2d94344895d0e7a4d646ba495dabf645a421347dfa8320faa326cd49283635821e8c5850c9900361e8800d2cc11db600f846483e359d4213801303e11c2653c8a7109ee29ca365c5930cc214ee15f84c9802a0932215c58500663fea17fcd4f1ba6374214ecf6900664daa14ace432e0a36b20cac0c50c32499a0c9c22912b902864bc84f3042a151410787690a8e064c2648c171a12028463a82ff088e501c365829d27a2260c34f8195199e2efc14a870905f2344c65684b906062d3214ac5450eb61da414a86d91a250a5611185450a8e3424375854b19fe1524682853b0d4e1e046f5884f108e21b441d88bf09b64bd42158c4d12ae0a52384c2150a8a1da418282f919591b2e2798207041e1b2c9fc89888d971d8c3ad93fa86cb0c0c656429d899215144bc80a118ea305c0c984f3040e083c4c4814b0c3e078c0458545199e151c684876d0eb6192c2f0836504ae0a7217fc4c90a8a25e40508c75182e064c2798215040e083c3b482ff0b221b2c4c4860f0296187c2e981e5199e0b4c17082f901d20a4c6568d13189a0c1412b8db68d9713242a28979014231d427987630eb64fec17f84c90a8a25e40508c75032613cc3b687630ed21cc49f082d30cda20d4242966f077616a217fc4c90a8a25e40508c7509e61d8c3ad956d0a8a151c4bc84c91a12152c0508c750d96450c38484f3040e083c4c48d1502961c2c0f282e105fd1b2e27987630eb6081c10786cb0e7a079c4c446cb89e6) (ReplayFast.packedGroup 6 0x14d40f44bd1abb646a23a0c0ad046a44f4aed922901ee1d045e84e67815a394e9148d0a8f9305543e44e4f857e51226abd229227a45446ab4e4d89460e8a723c4fd09f23372491c9232bb51db63b684849c8744ec9728019075138f649f92288b6b16142da4e39a42e130a35dc6bb0b5138d6aa4904e999b0d1c32486470bf23332717c6912bfd389e3ae876f0c9538962ce94a7275d386670c8fba9c471d5c9404e1b86820d0c15483329c3300b44ef4d4b85a6352a709c479077931e616b86a0933f267c1a045b598f216d2708c3eb09c6109a4b4c02b12d10f9603e841109c60f92707ce8504e6398a706cf231c1309cc7f94e07a0863c4c1398fec9c073fbc78b827320a5278e03689e3043537f64fa96190ec537ee9038cf49bf340dc1398fea9beb31cc7fc8273218537be1698d689bdb40dc78883ff205137a68d58cdc9bc71e2c39c4ca7994e2d0c1828b1e9bc317e42ff87f7197d331639085cf0c1d30fe66d8c3f19ba47f466242b385660cfa653c303061e329a6efc24712193776a438cdc9bb755fc8ed4dd99bb20b241668f6a9bb33e9c16390209baf17444044dd1892610f26e6c3412ad60d0a6e5c5cf0dfd370e041948c9b7f05dc7714dbd8d720be25e2c65d1789177e2ef857c9b77081410981828eff1dfc3ba8d3e9b7302ac05289269b6f10ac2424bb986661bdc5dc493f806a24fa6dac1771f492f4606688968e0b1c1428284f717a136b635f891698970d1424185451895369609c80249b471bdc1994d718ebe35c26cbd5c7022d364e81e86c72159354e3c58d53090536167ba904d1e2e411c4b2904e9aff3dd48269055207a35e67b48d77a2ee4de26bac92b0c11353e2ed8d4e9ae3177c35c4d6da6d212126b4c6fd29552c0e0e98b029ac70b4c19981a5034224826b0c7690171356630285fd0d712a5e00c8a969aaf01b41d44d5392720e9c35b88349a9f0c941354d4b86660d026a4c3d91011351619d8d118c0602da687c3750779343603683a68f6f1edc1268011002a50741d247b78ad215b43db83a49a1708d40f147238e461bc4aea88f49a0b1d7c19082f89a07127c1d44cd38bf21e2c666c5ff0e4232fe35c848298e731cc73383b3272132be50e821a99570d0464ec53908ce4982645c6b50041321e3c4875a98f74ea4a974c739e5a3cd41d88e6498c3045c0124c4d8b9e312e37b857c861b33d41868cfa987b4aa435d857c861b31c45a2830d195130ee1828a98818f13dc0634c158a660d025eacd8700c52f2e01b9464978b198c2424bbd802e16fa15cc2b906662ee637d857c975f0d2449c91448deb43ac36390e688c71bd42314ba39dca396c1d98ee089bb1374a0a4ab7956e45aa212c5310849155e0158e2283af075c2ab823e972f077c3d24b8f8be24c0a5c6c93907492e1e5c38f8f1cfa0ebc7cb4b87970e0ecc1d68e76970f39d41d88f8696bb3a4c82883b120891ae635e86b90af90c8e1a4826306461fb410d4b2b8dea2c9649b84ee963726b42324b1584de15dc1614b03a75a02d40b7876895bf17642414ab78ad63ffa558c6c109052a6e2e9857c952f007c0b74a7b8436224c0b7810f0909293e191833c949b082c10886df292a4512525c7210e5a120a098c203042204c40c14a49819e54b224cc04d0931290ea6284c2948330f41818b08947f00c44f04a3394663c8a51ec6c720d928ee0ea82372d46130a51cc25b0ffd04ae8db812a946f059ca1f4a358c1e1bb42be4a2d9d4628b483f4a33a0fa41dc7be896520f528c649786d8945f026c04c8a6c93df05fc0c0821a819303244f79062945b0ec48384a2ba9e63c5a514d45b1e35289e36385832ccd288639d875f0b521fda50fc92b1182183a50ec4950779286636088c0942f0cc437d82fe8b9317248684a1593fa1d7c0104a1380f202c2508c35906b641ba507c6c1125528360bb8eaa940f16446cd49dd93ba3c9a502c07924b527ae4f5906493ff05dc5b249fd8d261e2439c49fb85ca587a4fcc26505ff092417f49f78416080c0f249f58ebe1d5436c49f383aa072c10d493d80f617748c0893d07d527c62c6970a93df41cc1d98e9e93db08cc77b49eba0fa0fbc83b4549925e15224f4c7ed1225279e392865c93cb00e420c80b493c712541d149e18b0a514a4efc0430b3a4e6a4eec6c71e55276e581830f188927663b480b493af03d4079821a93ab31849be49d38416084408b49cf952e0c1455549cd97f62f94182852e939729ec1828a849393083410281e293871bd42744991836a26424e0c10d02dd26462c38990937f32fcace9430937b0c0c65a49bb8eca13ba4dac305194526ce33482be8a9f0cfc2a78340936317641f549af828a0b924d6c6f509dd259608081b5005e25943e9812a9357193c6df49a9836a22f6017942c8acf2464322914a801b161c2e2835b098e193c45e856710ea222400647c3805e1f0c9db49a791ee009423280a5126e0f7404449a5834a00924d1c3dd09d5268628284f7175d267e0d2899d8342009224cc4991635266e124860e933323dc07b4997840649ca22bc34702c2086a0a0d447065904c609881410dbd0f6e22b83da932721cc4c4c6df051d23e601781b511f1167e2c1859e930705dc015806293030c9c10d497f8b16471a4bcc2cb278d1ed63da916500b125de041821a92b325646058c030bd6)) (q (ReplayFast.packedGroup 6 0x4eb45e580b525f201a400c807900fa423c0dc962f075215a42b9859722d64e540a5846521a611d416d82f713d6376a869c2c50c6e0b9416182e71ef73dec751914f005a0dc442a88570b4220bc96d85b91f91423e01b8297016a01f405b8e27298a28746ed876903aa27aa833d28107da0eac75583ed0756419a755d08f20d63aac9028fcaa0cf41fc2c08da69ef7419c7bd8e9d1f820d74825c10121a540ee2c4836b10aa215c2d0882f0b723aa496d8fc89b4f41fc75190651b4e3f0a6f9d04b20760fec6f952838ebe16a2940c3ab052e18dc940925924d94a061d5863724e70fb4936526f826e070c03680249ce741748218fbf07c339cc1f0504ba086416c1f7904aa4db40d474890291f6e495601683e09fd708fc92a4f3388be510276fc64b077a01b40dc45f59d2240a481b8f110bea3faa572cc4b0ebe4be248ecf3315ca2dc4534891d16d1383e56e8b5314ba2d34b658b46941b3b7c5068edf02ee383a934c4ff1a69499e23a8738923b24745ab525b9e423c9c77680f91cc54966ad090cb006e58d292ac7692c7d493e5a3926b160937b6ada96351bd946268c485b8a48f1a2434d857ca48b149c901503ba07e0fd481d5243a08640fc2008f12a47f414c82784011e2d432e865903ca47b080449a46ff8bb61bfa7c1c10d057d3d9e20d80b69dbf3d9c76f82731f0548de191833ca447388c91d5221a6924c8a90fd20719e5487616a940284cf099c1475217a98a0e84a1f85a705f548469de951f051d48162c28da6a3fb4ed4a2f88070132519a6d3cda7116d47e631991f489330bdc24c82f4a3eb037414751dda98a08448a286bd05f5476e7998f22a2d309948b451d98b224ef28eac48312721b028e8c6b905ed017e016805e9ef316142c4905c9ce700b40198e729ecb2d3c2f68b529dbb3de47b282731db947362f68b709bf337e478851c9968217b45a251c784160a3a8dfc10d058546de03d80b88d030b4c17b467b80fa10722afc6810abe19ea88ad607222a45ea8dac5ed0eee07028d8c84d11ca46426d2c14d1b49041e0798106a34b0a24ab9519d920219528cac4ff158146462f6863ea31704341604e359c6a40f24cec90108790cb6196832f04c626728bcd5a906a645de3c08d3c89c3109c21084e1136144262bb9108a13b362466e4f499e923cfe79f909ca2e321cc14751698dbe11128b3c525084d45963928719197d457e31995a2a2bb4ee439f4f3f87fa3cfa6b8c39107ae15f215cc5fb0dfe223a0d0c1a1057107260e981c9043504463b38d70821b04340885157a1de18328a8c6270b5145263b5875d0db1451e2c6892b0e3218222eac5d507c52b7e3c486d88bab175456f49d58b8e275284ecf3107ee4272342c6850b7d449e8549127219d44fe1879540a277140c5db51378e9a1d1a896c789146144a63c4873a997f0d1c65f512787e63d2a7eacfcf1de20fcc7ea5121aafa556c241511f85a60bd2138c19d04e1447660d911995e251f460b510b8ece442a88bc4430ece1d84336890089bb108426e8426a22711744e1510b8ec219b2884c56d0c11440e23a868d21e758f420f50f19202110a272c75f0ec216a226fc4e509be107a877c58d0e4a24ac3054a498f022922876c6b91251438e0678a4a8f5703fc3d54d6f85520cb2382c54d0e09151e16685468a970b2c2a54a49861e542a2fac3ff0be91dc6119877093470a5c52447b580661ed20d7c02f035d262e281898a87831e041e046f78dee35ba3bfc77d0efd0f6e37c83da834f069c4d150d782ca48fa28ac78d0a2901969f080648e8b01343a250d585a60c742b6856b2b2e09ba869c02b23f11eae12087aa992300b464845f58b8e17d23e3c2290f8d1f1613987c4a19b082c10181e31c353ee62ce8fb881bf4cd406f45c987da1722865d69b20a538467088420a14f14642134f49a19a3d241f990a6a1931ae417d50c786122d0a85dccfb061e2d1285cc2fd2b0d42ce829903d07f6413a858c30f060a2cb2851d0a3162e0bf459350a386060c2462e50a1a6a20bf41848b1e997b2dac1818cbc86cb0d945a6504999460c0c59f4df387e24122088c111043535be158832c919337cc70a83ff1add069600f81a51191426e41885de84e3020c1385099a9ea14e2386c7790e19425676490a70766438283ccc0d06162f9a83acc0d20e70c145fa5071aa06550457e506f8da2212a831caf9061e30b2820cec902ee3e8261ecc3d090540ae57c8aff29da2b4a7fccb77181e53b46044fefa90e30227f6c0a3015200927cdc50518693e5ea438c2c9f2b1ad49c24a158ec21cf2498caff0a022bc20a3c931142904d609a814700493e3e0ab926e81ef08d405680f692231dec33789109f1b16fc3254f878f020d327a2d207182d3cd631386849e5f223c495858d0e32183a22bc457063e468a2bcc57906853cb635c85a89dc346ac616499f9266267a768d207181124c649886b100411a1e31286270d0e16fa762d43d02920222761c53503c53afe0e489d69d7b24e46864e2188163882677c58513bd268674e902902ee3dea18cc31913422edc27c8cee9d7708f407b4937926e13aa4ddc20d1375022610480890fe90ee61dc81e49d73028c0548e769d3f58bc1d44e3d9c7a27ba742c5ff0bf219244978a310e32223a73dc6fd272939de1a387f5004a086c08882f89ceb) (q (ReplayFast.packedGroup 6 0x351424f82930492091c97395fb05be58dca4c8a39090a0d0415c93ad271a4e9458d42b9852e58dcad8808b0bc217ec053895d21da085c7198a571c56202413e881d0f9e31420dcc3e101be0ef43248647052e164414992e70e2206e42fc86030d3e1bdc05b93ad0d1a340a0dcc0df0c8e19241f0829325ce1c4401b83bd052e06e49c680b500323a7a0dcc0df05264b9c14b80372c6e0f841de86490c8e0eac2fd832b03720ae46d48e151c1648146aa42b981be0ef4323864907c20a4c9738711052e00dcb1b832b282258fcb1783a90b4e165c2b9841b07560ae40d3846d08d60a5c31b8d4f0b6a268483686c7123916d64f085b500661b1c7c24d4f9d523f248348f81189705dc99949f1950a0c3c5294711852e00dcb1b83ab0c6e531450e8ddb0c060cac7f58da91c2a382c92a8d5487c3037c1f085910e2209340098c4b07da468471a85d1279659da388c0df0b220f841de86490c8e312c1f691a11c6a17444f8899b0e6a1c7c6f289390e21312e1f08e0e906b19246a789391c851c4641a87f726ae312a37bc6cb0e221bdc2d386c093033984789802d13023baa1cac395189a30f24c0c59d1301312e334865d05c9260678d89e11e250f8606f83bd0c8e0a5c4c083e107da02dc9ac80371a8a02d49c6801900ee58bc1d48a1d1bca07221f0c297130256c406f83bd0c92191c1d5863705264b9c2c89359006e0b7c6a28a3906820f844ae8cc5016a223cb1787450ed1257601b85910bf6029c876895c87c336a470a83e11be125760538297006e52649ac82df05a657ec38a83bd00da453c490895d022e0e443318970947300dca4c82d3068a0cd41998feb2c7e1d7c50e82f7152d260606f83bd0c92191c14b898107da02dc9d6829325ce16449ac8037016a01e451c8ae58bf24acc3468d0327ea2b946254d038e76052c3af96b505ca0bec8d94c4b93ce1c6449c883494730fb414b8037016a58bc00c83bd271a340a346c08b03b61cbc38f82e5197e28e2195c03726b216441de85fb014e106c876832b02961a341068ae5840a0792346c3bd15ca0b94346846b093e25c48ea839722c624cc2754ae5aaf635b2195c19d06562b941578397124126061d589808f7f40fc82c8e9724aa3ef20dcc247142658fc00f9411068a0bfcb428feb072a05ba06fc1b90f7e037c47e4681a87a0bd2271d10d0612434a06fcf1918961efc1f680df03720a5c7138e231142075c271878b0c0e3824719868120e138260ee83ab052e18dc23a967b0d8e156c46688db1c120bdc16995af0a5e02641668ee29e331efc0dc95a09d57490c75583fd07fe416a755cf1d07f63c62625c7bf0372312a657c0990136481c5394c4b98964342271c3ed1c4623f4868909f0baa44842718cae9c23481ca8a4def8de60cf2303c3410c0e37266f783428f7f037c0dc958f1c460ef46e48eab1e9a0a4c70883930c521efc2b78d629c230a5c21381d709e6388cac78e110ee61e2c2998edf9dbe37326b1c3411ac60d0a6e4ce2301be06e47558dc91e9b59f43408dda9d5706e4707c3ab0c6e10126e4c42118970a4c9f84405a0a240f47dd84051e2d27ae0f493f5079d27067908ff104e641aa40ac8151a2517d63af83df8b52312a06fc1b907560a5c31b8e230526270406f83df0bea27ac45088fd08ea59ec363855b119a236c6e48e091c65372617d82091b91382687f8a570abe02642f88f4c9b930bec506c2012b5510e652b809920cd0f7e3df80df877a388c71383ab052e18dc11f80df07220e4c84f878b1b9217d470488fd21a211d429c847708720f7c50690712b5e026492d4e09acfa376c124824705ee0ab449483890af93726713863707da109c21083d908ee11d421c85f5141a41c464eceab1c12496a506c2e5021a248206fc3bd1c460eac14b86371b921dcc3c580df0bea327445088fd09e611d423b967b0d8e476c5068ee0993b0a5c31b8ddb05ce5314a2782f707524f9c2cb8eab207626847078af081bf0a5c11f83bd1c46389c1d58637084e10842798c9d1dbe01b406f821b143a0ea42338477214e11d42b485710b2e0fac0098069152e093417382c51ef53b7e0c2820905f638cc52b971315b1372614b823f1c46389c32586251b92384473b88fd21a2443c8908caf9dbe02046574e77acfa376c12482f7055a20c2708c64b0c4a108473b80851c2139de1de8e27052e3b7c0368a1d01be086a6e4c3ab193b18dc2fa49c18526388c0dc83ab0c6e4fc48688421138249b44f5cddb2cfa513c17b82fb048e0b6491e49c183720a4c9f88421077a563c4e0838f0c52427c404937b0f16082c64e832f09de4f9cabd93f6938306e414993f1084243441de8e23075626046ed967d298a513cb428dc90751260631b926c8acf27044c041b9852e00dc4f594992bf656c41498e272b1e388c1de806d037242d45cb81d9235e084450e914f1cee0bdc03e848505a6159a8d7c06d0ed2086c4ae80b5087210728a7c1d929320ef40368211143a2c0c54b80092641386e9aa833505292e5e01b949928ba37320dcc2972b6200dca4c83bd00da520c0ef8b972c7e3fac00f8a1d02de06e42b78e1aa21b14bc1878b16a1a70c2c5b4508f94ae38ac62887cd11661d2a833ca571c5608bc628910d235d3146117929326462c0462849eba50200dc1d582972b1e388c1de9067016e) (ReplayFast.packedGroup 6 0x15141ca406580ca014c15cd2072145050603c83650d6a5c443c786d900a60f1c0b29413028219843378169042253141a380650c6e137c2f08647111e1a1c46986db07da25c423e84b508ea165c17896b5074657244048413173e0ae418c8b450e1a2cfa26fc07906ca1ad43c797110db219842c988310c951356742869122910d96029806500f212d45cf90a080cb014c03c878f00ca5c441e386b502ca1b64a09854506ca0c841cacf350eb50d9635a97110f1e1b641e3816528260504100820908ea11f40f285930c6e502c1b28395147d0d96a058eab147d05064f086ca80cb014c03c878f0c6e0d940a0864700ca16449ac8e85049a0a4c1a1833f002600540ce92e513665a4c26f860e82830d9402980790f1e0a4c26a80790f1e3e3419f878f0daa50cc2a28013002a09b487d958f02811a1e3c786d51e5d13564f0864a86cb014c03c836509aa1a1c6f28e848d0f27843c786870d1e45ac75586d50e36232424144d586ca0fb40298a9f0b224d6426a4a9f86ca0a5c1f6925886cb18dc029836526b206e21b2c63700a601e41b285bf281606e251cc47503d12786312862717791a1e4fa8de286cb58ec03c405380f21e3c7ca8079270e2c0c0298147a40e3142029c297028e01e43c78b0313c2586412386d90d621abc51c89710dee092451885d11d0a178434383651e923cfc65583351a0a481c38b877b00a648043718099153d37b632783829b4f3d6c6cbcf5f1df2289c7874d4f9e163bd47aa8a271eb12c0e0a38079052e1e3c51c8e85194a0b84b0c86d90d5e1ac44b8824713361bdc2e891a1096a37724cec6870c951bde05b839b816a0064581414780f20a5c343878f028e2784b0c86d913ea1abc3588a3912e20e6c6a7899b0ba21bdc1b240db9012267406d83a69a9f01e43c786d90d5e1ac44b881470c6e266c2e891a103713516a8c8afe86cb481c1b24d05a40e32f2658ccb106062d4a5bacad306062dd25fbc30317ed340ea438c2e873702dc9d68bcb25f21ffc01b82e5016a073c1cd4ccd968a0c0c6544c5198a22be237fc3290dfd31461818bf8963751cc5774ae5852e18dc51f83ed1bd928fe81a90291d220ecc9364a3980f21a1cb1d49e18d3201e21f8d06520ee0fc4840491d8a963a32433c4a1178a48ba1cdca970ed10caeac490c70a5d0126433804880f301e421c89e1087201e414b891d0656290c1cd4a1f95560c3c52d439b94ae329c6ed809929dd0cae48e807908720e6c149829714860fb45858a57194e3abc261848f06560e648818981012a2b6429996be93033bc47988f4b2e0a39a2195ca57161626041958a3e923b01e421c839b0526191c14b808b006e287c05a962f123a26047574a1f873601e421c82930c92191c521841b052e00dcb1b93590116329c7578981098658bc1cc88092c7e25c410b814b178925763248647143e3cbc242439b887201e414b839b12ba130ca628a571c6628e46ed80991103448c44088a0947f025456c814b2e021212195ce3314ae13cc299832b20cd28e621c8079052e0a4c4ae839b1c4e563c711842708424b1c51c84f30a664fc43b98edf173d28e60e684210c96427c8538019287527865218e3287370a4c4ae8037087201e414b839b016a006404582971c4e3abc0e689810eb258ba1cdc43900f2130ca628b0b05262574261803701160a5c7138eaf091e12544c08feb0c520e6cb17853302960094499848505b6365a4c0d217211d257621c8079123b290c653476d8c6e137e1f681b8887318dc6529051207a3eec7498585279e239a202c9811e350f86afd94832d81075ea438a80839b563c757909f171906e6652840481bf521c60b4079852e037c1f081b90eda01e40dc83e101be0ef43248647052e0a4c12384df039a33344ae41cd87da1644662938d274a266c2e88f4909e632ac0eb81cd08720d1ca6282ab00da0e241d444df87da0a5c0458d45016a0064b1784de80f306e41f080df052e01e43b6d35920e22474ad7407983720fb41f080df077a1924323859100f21db42fc895d068e378435c8cbf0722287c37885d51e91257614b8e3314ae247604c8f4b1cd23bc407c8f308edb037c1de83e1037201e42c883ed0c92191c1d582970c6e4e349d2860f0b9e17447a484f3052610e417394c505560e2423a83a9007e449c7ea859d04a61684463855b0b7216146c944399c66295c21c8099071e35ec8ea46f7a4b646f483240798b220fb43248647052e022c05b93ad179600dc14980b5003201e4b178ae509bf0fb49c683a9298a423a1cac3ed0c1e0fb42e785d121323d220dcc3e101be192432381b90dee16449ac93df161659f466685fb067e0d0c65f8d050a6650f20dcc3e101be1bdc0dc8ccd0c06376a0dcc0df07c2164437b82d30372091c14982df05c20ef43248647072a0cd448584df01130bdc17a86b90422174404444df9bb638ac26f820d040a078c303c4f32355137e1de849f0a6612143b68bc509be47521cac59105a6091c14982df05c20e544cd8ddb277e181c66285d105ea4334044439586820d1432486470bf60e5441a8d6923a21db671591ab09e6107c5e28d71235613cc3b696748e23084404446f787c20eac346d07f20ca16146d3438987260e2449045b594ae0cae04a8ad88573496c6a78a3f134106e61f080df0c92191c14b81b90e2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd940df93a5271a266c3248a0e818f031c0298dbb00f208cc8cb89971dee06fc9d2880d271a1b040298dbb08ce16444ae40c78372014c03c82331c46389c91d80c7027a071c94f83650ad20ef403689ef11aa035cab840c780a6388c91d81b90bea01e40638539097a1e4c97d88d30c96427ca9c90d08a73031c03c85f500a62534711923b03720a4c14b84f30466147425b847511a61a1c4e7836511424344b3d809925fe0b4c36393b90a72311412b8cca910309cc855467b827e25320dcc5f50c6e56840dc45f580a601e40ed81df006e463c3f680a700fa17d4119880d096e0fc446945f580f200dc0ef8ae48a8b1b7c4f740c780a606fc03cc0790bea19ec39a86030bfe331402985f91192031c1d5878b1d5e191c2a28c3d23aa354c3b186630032012cb229677265e1eb48a9833c8cf72e7c06345f580f2031c3c58053094617d22a2c3451b760b7c19e40c7947e031c33d80790e021514029829700ca22044c085ff0bf21cc4464836521720b7c47a498180a6488c4c04a298eda31aa4c0c29700f222040638a3f00ca19ec2a2836504920b849ef90b90e0223d6a798f311e9e470c77148818a8a0a5c0638a3f00ca496c33d47bf8032363a313ccaf0c4d1db61858cf2818f01e42a280c68cf701e42a2805302e20a5c31b80c70cf628fc032467b9e363c4c7308eeb0b0a00b4300c0430b3a4622063c603258d01e603c8601018e014c2c8860f0b9e174c3df460180a6151403c80c70b22183c2e785d30eda0a5c25b80651e45031e03c85e100a60a5c30085fb119219ec65288f50966220406389811397481c5d14981852e02549038a291e6d031e4e58b97130209dc12a8c3b16f229e40638a7096f346ac28295ba9303206c42692e3172d23d65cf867a910319ec2a294ee8d1b465c4cb964513c519ee14b805300f218042fd88c90cf628fc83a89cf0d1a02545ca830517691a3633d83ed0a8a260229ccefd1e023ba45138efe880b361c9d7407980a6101403c84a90f2617d203cc4050d1a151414b80790a722204313d2071502025c5bf4079880a1a342a282930c4e2e7c1a1834105a601e447e46278a8a014c14b8b9f06860d0462c82d3232e01e4a778c972b1e0ccc9f88645042a46aa202c0530966101229ccc1d16f2498c60b44058d1a10142a28053052e0a4c51f80650c4e496c1a1834105a60b8403c88f51a9e4fc461d831880f314e423380788c4f234c31395632345325e5598095177d30ee1a086fd0ed92e5e61d8ac894530c145cd468d8a8a014cac784210d1a0a4c9f887bf973e1db662c91971b991a360298e2324761514210958f07da101451f907506ca0a4c9f88145232e373464e44058cf6151402982970c6e56846528405096e019233dc5450ed9101651484048a8b0a5c33d8d110cf6191c14b963f2c5e014c05b86012822192451f85450f7e0a5c05b83ed173e1a3251fc4b700a51efe31b867b052e02dc1f68b97194a1efc0298413096612dc18c8645068228fa62cc2df068519ee14b80b7172e19ecb1f45459c9a15125cbc297016e014c5cb841b1c4e0a5c01a8a13192e01dc4f74b97852e3164a41829718b21c54ac78531172d316614b80b700a610444cb964507da316414b84b728221a347268eae98b30a5c31b80b7194a49ca621c9770a5e0c1462e4ba3985a0c145fc4b038476203254fc7f70e7125de17e830b197506fe11981be91a7327c1828ce091931ae491d48358fda463a1b2d0b906c920c603f897686cb0d9429746cb9bf6481c3bd925318851a1e6069073297d137e098828e86cb0c1462c4321815e029c3f641bf827e21940c141b182fe1da464b40e782161f2a03ccd6927e24982032c4df1e81014e02984b100ca01e402982970b220d9407381bf0c1e06c42e785d3259e02dc6b183430642136e0b4911e837f039c1b280650c8e164402980790f260a5c63785f9016e06fc190cddb194e0c84a7741b181ce0d9403286470b22014c03c8297271a4e9430785d10362036c1d08eaf198e287ca618099259e02dc92d41b186ca01e4a62868681cf0d9403285910526014c2f080790f260a5c96186030bf61b2c5858a571c66329c56c868705c20b4c757809527c20d041be827d068a206440e88950fde1f3c436849d106a35a407384f30ab207fc6a58da3090a1b6c2238465003e58fc5d1841f03620efc26d96551a5a497465b46cb8d720bec10092148d0f2e7c65346858d8e160c4b441bf997e1ae438f954305f5039e11081bf037a07dc0c580e72caa05dc5b146279e423bb479392051cc5189624991d48beb0eacac7909f1c4e1d8c757406580ca014c3c9864b0c4a189c3424395899e0f1a190ca57013238ca032c32100a6019403c87930c96427c7118e7711fa4344288953880f332942fa83ed072a014c14b8079234238d42e883650b22183c637873509be3c4203cc5f507da01e22fac5f50c6e06e22fac39500a60a5c31b8ca50bea02dc631871524d917d60298793072a18dc65282972586504430086032c7e191cb1784af093a0e8c9368545852e2e5c2fa8340872b0c84032839489bf28bca7d4395852e18dc92c81b886cb12bc029406580a60194190c05322ce014c96182972c7e01f4ad641418186255a03cc05300cb0a5c96780b680a7014c0a0806500f21e3cb8883c70d6a059436c94130642) (ReplayFast.packedGroup 6 0x2b2a50bc50109ea2b124e9c92f01d126f614789d31311020604090f0931724cc08b4723868e285a1fac3ed0e4500361fa800c8fff0c3c4de41958eee06523bfc98b14f118be31787fe8baf15343bf451d8a3a3cca133c0d504cd0a362eb828c947708cc51d4cf384223b12670c2351d7124562c18914987745246fe4a178f1637821dcc23507711c8e390872293f327e450b47dd85961f723e4c3030f912ac688495d10f2a2ac25e9c4b703312e5630a86170ff9159e6178c2709fe2dfa1a4c63306922de229dc8db0abd143632286f1241a363a1f0c53b17b22f8427b8bd2833312bc0cc4393855a1ae417d8873099d0d261c98b948333066428687110692106c2c8945d1b620f841238d1087c3126ca9642b185620f821a4c71106ea30ec20f8c3b0b2214342e886090936091c24f8199047e1c4414c8d0f069211b409c856713110d261a482e5264204548a586df09ce0f740044c3b8b221c441ba849f0a62576461d41998a1a127c38895bd0296104c29993210332148c8a582e48333052caec9109033207fc1728591135a452a286c4af0a192b5e26782fa94e3004ca1c49cfa34a120a4a5c149026e009247acdb12a5d159e8c0808727e24cbcafb802507264bda29dc9cf0a0a13e469d450da7c61c441ba850c88cb164429d419983ca06640cf84648a1b127c6708711075616448b595292b92107c2e886090e0214342b38d0491473dcc81981b51e21159e29790712b5e2b5c04a88f48a1b16448b58711083e17443048701049a009c00983ed0756159cafb84c5205e2c2c173907d023e143445188a70b42216c1b6894a8acf0a641268011077a457c11f834919e60374b018d7114e2159c5074ce18e2214c4aec85911877281ca968c3a941b08245064b978a5a07a2388c4b70e211e6639f82988e232e5c3cc95d30ba216449de824725e611ec162860d0e02052c05b846d08ee0e1c670871105f133867a48ddb19c128f651e90689a97026c04c8a7289fb13f45bf4d498ba654ec4854d37a90e2be2696d3ad016e4acc161407980f2120a68ad15d23f133ce8fa8298972f1e642c8860b0ba20b145cb847308d233cc05b8a3299e7091cadf80b500ee33ca670d04d20aa411c81e91c11e2d2e5e2c893bd2a3e4e2c1de849f172d30ee1de8b9798760a623ccc4b70b22182c2e8961f19c202dc9c5860d172e34b468a8b0b23421e62696c591049a00544c28d15057e43da68ad38b0b22183430585d1049a005400893bd2a3e2614696918505820bd41088d149a5b4e2c2c8860b0ba20934008951f04163456b0f849f10120ea41de428d851a46e2688c989053133869ac8ce09a0b14bc2428447093e521c58b8c8322f2555498e4ce1a7c63382679c59124220a62670ce750c19167e363859e838f1d5c0e34cc597b213f469a4cab99aa0b0a339c1690ce5327e28184f517a531366268330993b364c8544c6394ae025c56c4ad7861e2b5a53cd58114f130ee8a2828e983b0ec485f4bad901210fc31783a6816727dc0594ba3920220225cbc78d0fee56e25cac0d708850aee1a282ba96f3009406b8d48875b0eb47454ae59f163e8c1d98e789543080c2ac4a8f839e49ba53ccd1509fa34da538c6b9056a53848c64a3f8e9a3642507cf7d21060b2c80549cfa4d235024dac2250aa9264e5368bb51c3e2eb23cccc77151e1e6463a49818f524eba4aecead21225a0483641e18416080c0f0494ba1523f3c9d78eb09187186c461477f8efe1de43c18d4281af035c4a548d5a1d242b41d98ece89371d6424d45d9a90e323c2ec8c3891031d642d443878eae0e1a3ffc3990d751fb632793768df7433c1d98ec08d970d5c1ae90a48d1b1fdc39d4687abfa05ea2edd555266d07360e695a88bb3186ca024539833e13aa1f0c2af13250c8620f84372ce907368f4863e838f1d7c3b3876b187906e649c857c82eb04fc8c7415d8df635ba09ec5d92255031e16693e480f3176c19481750ffd014e03c84b900a501e603c8053027e031c03c80530466465c761829700a601e48c7832102ba36ec1199197132e3bdc09e80c7006e45ac3f6856d00fa148c23283e100f2031c0dc8052827b014c03c813d018e0cec0dcc5352325031e0298079027e031c029807904660a5c8cb89971b76463c4068ef7037e071c29c8b9f0372078c19f8037179645acafd87ed0ada01f40d28e7b0eaa1d846db41b989e6014c03c8233101a06e40e380c71b76463c0af81cd087346ac62141c780a601e411980c7231e465c0df8539038e078c029843900f114e61d5938d294a3aba0e3c4f300a601e40dc80c71b7608cc8c7815f039a11d429c92ff0d0e071c8c08c9b114259ec89194ef0d8e0ecc4408ee0838f01e402980c70466071a343c07900a6031c1198dbb231e057c0e6853925fe13cc0dc81bf101a59b414981c727e2326c8d59514839b0eac3c981cc8a7301e402980c7087308cc8c7815f006e243403e81c79b760eac3468eae83733294063c07900a604fc02980c700f208cc8cb8a3f1b76265c77b880d037210e2063c07900a604fc06381c7147e0a5c02980790466465c0f1808b101a273c14985388beb26d4679453998c61b2a0e3ca3f018e0a5c0298079231e08cc8cb81e3064236ec4cb8ef70c6e318c8598cd91542338c670909d1c3e1c2c73940c780f2014c09f80c68373)) (q (ReplayFast.packedGroup 6 0x1e2c3254b758e2e03b25b9c7572df52b4e37993c892e31f7c24048d989263af20f3d1710531066e0f3819b129521c64fa87368edf1d9c3b7849b21de04ea22ad217261d10ce6028a7d099a302a1e4c1010056166c4308887172a1ff49d884550792503c219484591b221c2358c75d0eca1cea268c1eb265e4ada081c10315a612cc422431789a613c2081c10316fe0c5c5c187790456155445c8851062e2e0c0818b7f045648c218bc10316fe0c5ca43412b8ca203fc095431782e20c3c5ba83091702322c5b9419784521a9c1878e0482fb1b6432586af0d6225c2081c4af16ee040c2588b80820712749ea8b7a80e70c3c3be86a70c36030c11381570a8253748fd884b109e211c3f0889503fa22fc0be931d00e61344081831700a201540cb4687861e1a1a6b7c22700b61e041879611265135a6a02884f0f9e2214a4b80ec9aa71744b534d4f84da15e269dc59d001934be17b86610af9273e7c889ce991b00c4646929c98b74ba4a264643974a190a50ac05f052e53aa489d4c51bb51dc634f879a834b0c0c1848c5a82ff1dec389413b8eb2285203fc17f027604bc1198913003201fc3b881a4922709bc13686df122534665558095176933c61659454892b12540b74cdb8a6e07a235dc48f0d75045e1058116998b2ecc53684cd17551f2602d87c89977016c69b4cb98f1a14ac302868c97fb09445fe4ca19f9647f48354c9f892a130a083c05f020d315e756906d07664242629c537079d30fe3ab969c984f08c41148b1697c711eca154bd194320ef25dcc47b07792e9e746901d0766404a5cdc74f295d2e4e30d9492971f182c2e8919c8f8f4b2c3e34b3b88323ff258fc07b1725267e4cf8c1a962b57646cd8c4c956311cc1de4a19874a12941d44a11835600224d6d5d90b1e366c5dc49a59d9e43a41d890c4933f017c88c416f809a05ba4acc3b11e7521169038b7e876b16cca9388450769033e7c4816d019e086a43fd20717c6308461384fd10fe3002493d3071a3217b468b490d80be0a5c5c7805f052e3d9246ccc9f1989234e3a195d91359227628184fc8dff19a437f84828f3b0d64022879c82b7328459d815b163d22462ce8252904f1644a8f45bba30e16ea3b6c9852716286239cc939074d1b3e0218e908aaf16cc36744d99122209a22bd033201a3f1c8468a2721110d965cd830517b10ade832907f1d463f0cb82902e8473481c67841a582fe015c4f789a51105058e2c8860a8287481c5d84133810604341938b14819f020c19393c52315017e5e8805f015204fc0518926819330fc60140698eae1d7c93392ac80bf01a41a3823902c246a40a1813311ee2f443b4889d123e01b40a282b7234650dc0d4818508fa11dc22b944f070e12dc01f84b90966022c26c817101c22e7c02f8319133e46ac3b6405f9d2240a481c858b00bd01a61b2814517a206946dc95652752465c6dd8997058a12e425984b70946136411c8297052209246ef806900fa2eb44f18eaf019211d4235869f09d6058a064c29705ca314c4ac9203019e146c39c84f30ee603221b2c4b9096e069426c817101c2155c23b93e3253e15fc5cf8365216640a446c8e908aaf12dc5e88239052e00dc9ac940b049a15a42b689971b76249c7c1807d29920a44ac18556834b2f4407981a5028a0cf41a284b309b205c425c8e3d07da234c6528fbb1d264ccc81e48d3a40e310a0d2c1a517a20a5c2518dbb096612e42c88db9156106960d28bd1047246a48cb815f006e50cc169890d00f601f462b85579b7212e425b91971b76265c11c84d902e2038440489e31d5e453450888d322662e9c9cb90a91f1642b42ab909698af1d840678dcc834b0d0c19e86f317a200dc12689270ada069202fc05f183300b49cc499f98d631a43f48b8a87431b941d043819ada0b92064c0c91832267c83a91ab070125664ac90809833541ca5f899f243e1e049038380982f0b349c14bd184722f440a181331331284682a8f752a0e40f40509002933f37a45d48e4719b51f7e14791f92b291e862c587a08227013c4cf408582260212273c75f0eaa451a042c08509ce1f7a21ac13f086a11cca1e44d9847210d40af84d9007216541268ddf096e306226cc2392bb610d623d818282c728440b1831920663dfc7e38ea7209642120b1d20709b210d462b85b3060a058c4718cb289b310d426c8c5689fb309c27e8c168df34cbc8c0826f0df213a262aca2d063110d66918c55197210d4697438197620e046764cab8c1a4e2c3464c538c1a26149de8caa983302944004c138b1e4ef2558cbcf156124ee30d893a982306d428741a580f606925becc131836300c60c88e31821159e5be8566956354b4aec8ab082c72f34629861b02c5315e6988cbb18ae10d46924c9f8a9a327c4384d058c72531a08bc211022e035a416c82d06950c8e143832298c3169c1d44c499c1a420239cc73925062a7a614c0b703aa27625edc5ff0bf23cb43914bcfa7162614a8f86c114952a6627a8c2893672a6492e8abe931700944c580b085770aec4d941b9925606e20a7c1c5029d2ace04a8be08c4b173c312892a8cc7198c8ea46bd8d7a1f6a53cc53d0a82150c68d4017802e24bc3ed48818eae220250bc93318c11dfe2808c48842b1dfc10a8bbf17b613ec5e74995932a2b0453c8ab2932b285c4ca4a7989f6) (q (ReplayFast.packedGroup 6 0x95497546358b9a18d2422c58f1c4103f607e8d73035d1f7e117927716e91f266178c5b18011ea64fb841b03c11c1629989f6886b08cc21a46e7875e168c3d488b68d6f1064230860c8d630ba4810467f808a4dc41c6455d9cd225647a545458a8a141c2808bb08a8b44ec67a44fd8c0613f4b3780528a0b2ad452e93d5155d13f6029839b89fa1a7c25b83ab073612d41dd846908e60b142ff878b0c061c0414b86370c8e2f6c510833b05a6157428285448b733ddc0178f1a8a0b160c28288cd11b619fc2af8fd30ca21b1c802455da0aa376c6318f4e8a8b41446ed8c631e9514162c1855b0b7220443638fb889fb0ddc2ff824c8737180c14b80b70a6a0e6c10682050aba261c0f2439b8c8e0a5c30180b70a6a17fc3c584fd096e127c02983bb08f200e451082970c0602dc669839a89fb0a5c30180b7130e13f414b8603016e14d401a897b03ca00dc49944fd9ab60a5c01a8603016e14d49d6878b03a613f434891ad10cd13f614b8603016e08cc0e985f90bfe1e2c29a8d5b006a31bc2618c3d0e3228ec51044638d6e118a22bc52509850faea0a807b083d0dae08184fd113a44d2197c20b0406078a186ccb50f922d5a0edcf17036a3dd20e7d1f92bd61f7a0b5c7052b4d01fe2829194806b01fc23d803505be05aa0d6cfc52e0a40c20b5c0b7025f0fb415b407f829600d202bc16905e900d694f856b025e51740e78561006a46ec02b4035825e517403d929f0ad601fc01a93f503b235ac0e18bcb07da3ffc2b6857f2c3e158436f8025151e247ca42832f13ea2c2ca83816b06d640a20b5c12f28ba070c03d81cf0ac2587c01a929f0ad601fc5478d6b0dbe009448f93f51ffe07642b69485065e27d4585950726b2076c277821b02d62f2c42d88a717c606b41f6854d0a1e115a03fc56100fd04be35881c32c3e158401a805305320c340978544861b4fd4b0f9359253e15b4358805305320c348fc81db03b2073c0e181ad0ad6158401a846d108a006c03680d91312247c3b085bf290a510458583eb09de1b9a422d3f52c3e4d6494f856d0d62014c14c830d12951b9e819903120524004966902c861b076c0ec83cf039e070c2b080350032007c03b8769131227bc3b387610b7e4be4a1b82f711262c2c24a849f093a13bca83830c8d6315846d881b122e9158623d8e150aba4e740708d5d1b52010cb408e3e8abb389c14b93e30ac2014a277d03920661c2c81b445f9c4e4e72151c55d275d063637382a3031910fe116834b109e1f3c07680c507ba10fc67f84fb1a3910fe4b084f719f90f766808d2109ea349a146c43d051a10fa1cbd4b30841053e084814e82df2574230829702de4e2c9148591072e1fdc277884482df0dd44a286050a6205bc20f8397852e257447a849f0d62118414b85d10c1623d41de95db2452257489286f109da117c1ee857d072e00948648247057d211623080bb093e257414b8591108a452c97986b111ea587c1628a32908b257405d8461004612bc25a838700be03841d5845705ee211443f847b13f5211642283ed06ea0ada43fc457177221fc81a8e910d9e5a0243fce2b15b213e4b2a46cf8d9e3eda358d2f327ed02ee24f84610522576c89e84b50e5a1c844ae82970b224f8435888f50ba20ef424290c9127202ec33146b1a7c216448f686b105ea21ec5e746b185a6452cb0f848488c34d6435893e10d6205bc1ba833b12ba12bc02f95c9066e0a5c4c2858f15620ddc43588f523da022c2f082d3096a0a4423088450f02480443f4461a1c243948278fa12036151c7ec416f8d6205bc19b935882df1ac414b816f2716261424f83bd0b224d64558833b2aca0ea20b7c3bd093e02b420980ab014a18142fe84b50d621cb4257872101162574876816f01c236a470a89bb16c637c4b418d5082df24e407a80f3015a02ac052857d21da444c0b7932108c22842358c95d070e126c07980f50d622cac39d892b0de61bc49b6899f0c0a029405580ad093e43b40b78de0977328f48144b2b8eaa0a4497380f512ba1ac425780f3096a0e1c2c89359048e2ee4172810d165617f40528d0f264224841cb866a96574d641238591052e4e2c4c2860b28c217448df944f19c22cac83e8845196f40bc83f86c721052ee69ac859112ba1ac41c392f302960bdc8d39521093e05be07980f500ae2ee402f816f13ae1da40d5846d278132ae07980f50ac60a5c60983bd127e01b24cfd36d0caa0a5c9c58cab0b1e0ef424f83a90856004400c9565151e121243fc87f133d042e16a810a971f2c2c6f24b6380be0a5c71589bf15b21e0c8f79655196e0c0c5b14ab1852e2e3a4aecab10e0214c429a8735052e03841d583bb093e119c2c8938b0c16547c2e886550752004401f9565049a0b14832895d0b164e5c7528e6323823a826f0c42b2641269e08789a691eb174447a4ddf9b46098c15487670ec254ca6ddc57d10e6099a6dcc73315bd20c654b88309b6f16341af8a358b9e28d2085c10b00be26640e88e309b47007c0098263131114ee7b482cd0a76216a14ec2cd053923d62c7840b0c1506c60c081b0820f041c47a4d938d6a2b7a097c05f025e36c26c3c1d9020e51da0d8c05f0361158620c85608e2b1c5420d8735152930160da800497071cd420a860c970310344004b7f987a1ce25bdcfad181d2ddeb4884f08c97) (ReplayFast.packedGroup 6 0x40a215c1211ef90816102842a838708140e1490b840a242a4d3c205134d275e1028d86939f08145bf48d9840a23624e4c2051b6d26ee10289ce8e73081439c40cf840a033a3b6c2050ed904ce10281328dff081437f41b9840a06e2312c2050c49198e10286628def081437b4079840a01e24cfc20513e5264e10289d8930f08148ea4979840a462a086c205021925c61028d7489cf081427341c9840a07222eac2050ba9259e102915692c70814525495d840a438a4acc205187924e610289e29257081475f490f840a3432462c205178923061028a7a911f08146b04883840a27ba42fc2051719215e10289ec8a9308142a44843840a275a10cc205043101b6102806c907f081449c483d840a223a1afc20506bd0af610282bc8fff08144b347f9840a24aa3f9c20511811fa610288828f9708143e54769840a1da232ec2050cb91d8e10287628fc708149c74669840a19a2004c20500111ab610286ac821f081408747c3840a1fe2241c2050905086e102821a8317062c3f447a1877610723b5cafd0b662bea3b2c52f17ce2fc45f588e317d91d7602f82988e0f08b430c80c51ad213c234ed2ef0b662e6a311c68b0d3a15f226bcb0f05fa2c8222fcd7117450d1617381ea81cf08143ab875f0ece0cc407342a3810602da146c3ab12c506f697b93f1051906ee206963482ff13fc370818b0446213c42487ef10da23740dd81bd244a135c0bf917f020217b43e1425b844e1f8c96c42178b3a0a8a109c3b321cd08363638fa6840b096c01e8595049a084c12d966f0eca0d1410b875d040a356c5c4845f01ee0d046ff42058426096cb378345040a08346ff8623182a153a311c21304b659bc3b2875d171213f489e939c8b8701bc2e2912e8ac32fcc9bf434782ee3012109c213040a188c2b081830b860d1c25a8de50e07481c71546b18ffe2c8c5ab46238c4635ea31cc4fd1089188e89e845f04b6081410683471bca12d425b8a571c66026404a8ddb1bfe2b6420a93e103c5170e12d875d040a4dba12dc25b1c7d16662c28c7e84b7096c2cc834700a635449ce805f0b86351c31c8b0b0c4657ec8a446399b520b841698d670a8e3532311c345068e1dac19e8b0b067e36e44e4425b80a6096c9ce808b2279170e1a382df27ea4524585425b8b32014c9ce8e1504b638fc02f80e11b52010c0168347076616ec03086c30f661ef42d0885f275e2e3c6d482e105be170c3588df68b8725fc3638d8a8b333854029939d01c216622ddc043005a16142ce83b30b7516666aa8e0b2d0636a2091c0ff024510ae105819f08550c6e164934c85030d740809462848b0ecc12240418b0e194401587a112fe1164383870310aa010442b424580661e82038c037236d01063da80a1043e208c678818912f2194407f824500660d5c140831b0b8e1ff402087f30b325272020c04100e21e5a140c6a902aa03fc122803306ae20fc421883d106623ec0fe88c51b3e5334a0785990c72170c1408622921306249a191eb1212243cb32804103f925463288f0889b3040426c494b8ca2473a481c02f005600cc73247f38fe6240ca66490d809e24823d0c7a100b1242e50289d7185122de9dc964f2301228e01b80b8913b163c47a84691385070e05181c30fea275a449c2d32c3d21ee03d911090330b7c8ba456387da243402f82972609147e02f8e388a1b1cbc4ae41b18ac206c224bc0dd12e1118e2b0856287d7020ca3242678c5a099a041c2970105041e2b0810681b7240406d43e98a3e14321f1c57308c502061f4808107c509ae3be877719f5056e04185d30c0a056c38c826b0f1a005c14c426b895e14ac3c6860518de4d8404185d305320a24135815b0cde371c38c869f08fa4594923847912722c2ca83940b1146264a135c78d0c0a4d842e9826b18790bfe6d8967482b74cac258878d0a5612bc13592d3040608743028c6f0ba60bfc3518767038e1ae439d93610106056cb05918101a20cf4404847b08d21d8c1f58447858a36121f5cca714ae38cc56c80950ab9056e39d860526c20cdc4e8961f253e004424287390886020c12a85e1088e11a4757815b086609dc40c881b112a2134244920f19d10bfe041878d095e09ac14c93610512120a135c6050ba61d7c3b086f30fee09ac8c08d8f0e7e006424e83a30b51059e37983370d2e1cea041c29101050346b0595348107281c0b3808312160fac37991290ba609b4009889c8107059c04191d927e24b9c43d408387d6059c48592e700be224c26184970ba609b4041801327e2034444e849b1a92274416282d905fe1aec6c2811f15b1227619b89d09127059c1b448318176130a24bc90b0ba609b404194e500262742138c527098505b60e3892f0985059e29891d881a3174c11a889301a24b9c138890b00ce0ce423b918281a3224c29a849701a2017c449936118de08d41f585d302ce1c846e1821b02da02ec2618289190d125e44980d100be4d8411a85d3113a059c6e183390436363c41884970512292a0b3c0d100be224c9b08c6f046a0fac2e99301015a582c03d80a90de625443268167225232ac261489d8a6a224e14892e70c1a366c29993f10b1e107a1f5cdc70b1a174c9de91bb26c2366c39787190e4a224c54d893921e20a44136920d08f20faa449d36113ce19841448d4890ff1e2400b912c90cf)))) (q (q (ReplayFast.packedGroup 6 0x1ccc398871d1c5e0b5c399828b00be1ca48f283392b9211f418e83ab01c21cc414d866f0e02384c1dd842711fa59f416785df1206381c7bc809f28e23ec204fce611d32027c74145dfacfa3b72145c73108f257ec15f87330e521c7421382d70b26093400a820f0026198418f8053298a0a640f3846b175e1af497b828b07ce177a167c10315e22fa4090882d059d0afe16b86610fbe0afa42dc493130d076e0ed904e8fdb1984161833b06720b043efc01528651e2e143826885871a6c161878b0a6a2b4c3ef920326b51f7e29a82c30f162b4c16e96b5255a0bea161c5352dfe11e4161841d053202bc053813b0d2231bc33087ed25660a1c8cc89e90fbe4bdcb25839109851fb616e918113ee0a3a3efc46b12790b0e1618bcb25650b0e956866105ba5ad43ef9465002a0bec16147df82764ab43f640c381861f7a3f6c66113c634b23e8c7310e5e5bfc38c87250bb2120c41e858d2a3e02b447f82988bb31764398872f2dfd176623e87d109fa1a4463785d9058a4d622ecc29100be178434f8c270bb21f9690384e28fa313f43e8858d277a1cc439789f70cb6079a3e8c4fd0e5e1cc44fb85fd015a163432d857d015e0a644f3960b22fa48e23d3c2892aad078610581e10e66078a001c0031185010600180408ea7000c4844751800634123a4c00325691c5600187e483fb000c0fe454580061e9a2a1c0030ea5150600188be8a7f1ca438e84828a7b08cc8cb81e289971bcc6b244718f1221c2228ce112239113e1f589851a5910164fa912887fb2a0402f8af887df0a5c2a28319240e33d45538bb11812337404a877b24a202f4062910119c90f36139900e879733d45538bb118121dec0fbc95703ee5c4a0f9c053096a356a03acc0f150e016c57f400383e6000c03a80371abe00b49fa917d1c82379c6ca8dab1baa0ecc0bb804305d2101403143018ba258dc20984ca83f7163439285fd107e15f203ac1fb00ea36520fdc00303f611ac71b41fb800611d40f98451111622941b38d7d0a7e14f40fd962d1c750a8e04c8102849f0b84b0f41f3800611e470b407588fa000e151824f1afa392c0018e170072105c0f98e37089e222c43a8e0110f6077c6e08075288a38b20f9c2a3000611bc70b40038546093c6be81f31c8a392c29f803708ce38dc227830100063654b118e2c860300cc01b853f089e58c400183ed1c5a01f48888e008547392c0f98e450b0e38ec1518e1707f658cc453885b1ff600b46af42a39c7607cc7228e4b049e35f4151859506010a8e1f6840d05450c0672088010a7e15046af8469077638dc3f68e2885470f2c716424f9c9607cc72283011c6e0f3471d870b07de385c151870b07de385cb31824f1c5a1c2c200853d1822229c46b89051b82021c2ee81b5005e161c0958dd5278638021e6ce4b03e6391423883018602385c1e68401257d0c0601883ff2c61093e03785430a7e0fdcb15871483e70c041fe81f3049e392a38ac53f0a7a0fdcb16424f9afa38b470b858b049d0c061fe81f31c9635f47168301079b11cc71d43018a7e14f41fb830107990ff60f98e4b1afa0ff470b850b8c7223d21fece4107fa1c041f78e3b0a16216c4738d5e87fb17441fe8e3b081e1644307450b9112113c238c4671c6d0ff629f853d27fa0ff442d88a71c02142c0da93e11b290fbe29f853d27fa0ff4a91430190ee2224453844f0a1638dc0da82a388e23652127c3f32e1e0f3202cc58b00b2093c88241fb9afa38ec1fe8e1683e70c040f984130ba2058a0f9ce4b05460c040fd81f30dfa38b41f78e168dfb11846ad43ef8546370403a8877114e392c18081fb0e020fbc71d87151c010fbe29f853d07de14220fdc60d07da104c20c8dc11c5a385c03a8eef10aa3da46ca93e11c0107ce18082a301161784725853f0a7a2a6c0fd86fd0e0207cc05b8f6707da370471d8e2d00ea58a428446fd8c1a0fb46e08e2d00ea3bbc42a8f69006a36520fdc08b0bc207ec0f9860d0832385a0fdd6271c2d07ce3a8853f03e607ec3a4853d18de148c69987d115810c0614b864700a6356c4f284af2c5e127c53c42a3a5ce0a4c2f0808b01060a8c37e807b0ba646ec1808a9b806e58da37ec7510a8607cc0fd87490a7a2aec3e88d2285474b9c041808b0bc21d442a1853f03e607ec3a48a9b0546104c39f86fd15721f4468f4a9b85264b9a151c2a318de183237ed60b0dfa020c32295b71ecd2a3e306896715bd29ee25a966e94971ae441e4a3bab1e42d2519d2f705312886278954b22f5284611695e693e701b41d149eda36215d23ccc25504e915265de85488ddf17b4a4946eda302108a0b3c47902cd18ae4f683ce857732fc15d41678966059a2b7ce5d1ce2396c7368e5f0a8e39821bcc5b51c65059e295961f02ce0de48cf802086f3059cb0f830d92de00820b3d27b0f1a14ac63783790ade00f42ac820302ce2cec3d286ed03cd059eb0f852b0f1a15640ff8167040615bc1bc927b061a0f3c39b86ef0dda18ac0f3430da4f614acb0f856f08f627cc20584af08d21e6463784471c66295c56c89bf194e0254a7995e5061918ae137862b010e108a502caa121e127ee4f3829893e714ac3c68559040227ca2b7d49f0add27ce4f9919f05f527ce969820106f217f486449ef812a48024f6cdef0e6d279e318828e93c72b5c14c49d98446) (ReplayFast.packedGroup 6 0xa6483894c5013247640e78c72857f0664b3742718e5e364a073c61104e2164429880db277a039c46485cd09be0a62073c5310b221cd406d872b277a182c14c87f9088a468c10580e7132d09c6323872281b714c4395850d08e60a5c3cd872f0522164413887f30a4e0afc06d8c3b1d5d0afe02f8297057e57242f09049297a036cb62895b18811fce02f8297057e149c40e427190621fcc286805f052e1dfc35f827090630a5c413481d8522017cae4829709e617844df8e2b2dd6202a3e9c9bf11961864358479b8e6a40ba06dc9852716547c30587f30ba2374406d477f8c1a1ad44b38d928d773f34b828eac8cf31a442024301806e0c020e2c1c503a2086a29ccb0b1ee910fe3c4879a887b1e043bd8d4287bb2db467b805b159904d609a81e28113587c1698088877323d48f1843c855b3b2460e90e084fb41ec841907f20ee4204a25800c827b12d41e7867917a502ce29c8039114e11ecb37859508e6587c234813d096e11e4257849f016622fc19d82d30422445cb0f82d3058a59bc25a859500721adc13e86bb0fa6481c989427da286022c14b829328ca1bdc4ca882d0bc209f488e883120c610fa13ec9950e2e09f440e87cf16ea4a4c0628c4f0efe0f72059d66f0a7212bc23c84b72c3e12d4239847b0072229c05996b5009e0ee4499946513260874156867911ae40bc228870291af4be494d899b2b1d0ab6239847b114e5ad402783b908f2587c172966f095e12dc2ca81e705320ab41478613205e232e6ed8e2b1c661fac4df46b79f42413c86c8ec921c21a148724539807246dcb37859508e6587c09e80b70172511425b8479095e127c14b80f50d6e1da454b882d05a6480c10a907c816703cc03b80b2827b11cc45388d708d2510429c8761119604f246bc0392aca511423489369197590c0dd48c387623e8a45fc92b03a6264a453c3bb2cdd229627e860a91170b2c4a548898bae155243dc4e70e4a19740fd4877901638cc56c89bf127638aa43ac60d2bb244248794871805e00ac73148318a022a62416c11105ed06ee01c81ba9043029403d807713f519f62c3855f0cfa1c2c32790d88fbf4204385907c8fa73e948298ecd1fba407c3e5c02b0dfb0ba40bb80ff0df91dbe6d887a513111bf609486b30fa51aee20c860d0dfa286a359c5a11046363496d46358842434422546118ad215c446445e985c2371222cc651059611622eacc23061e2bca228c3eb0baa0b6422881e908e6014a228c0530baa0b6c16c859505264d5496784732d6a0f1c17d90c90ebe388c2e885fb245a114465b8f7d1d4641f40bb937488a311447f945d5852e175401a80532c3e176623c82e48bab283417a42fd85fa2bb2054c0a90d220afc26a82c286ab16448ec81e6857f02a425a82bf040b175419d823501521a443c4961913ea16fc29a8e2f2c3e4f849ac8355040a342a2eac5d501510afe05482bf0bab1a4456f8535070d0b0e29a8470857f0cec63785d901521a442f482b906760ce414c87890d6a0bec1618d152e2208042ea82bf0a6a33ca2f4d48312f611c49c587211ab616fc643896321421acc14645d98bb218142fe80a90d2244b22ecc5370152133e348847088c7027c17a444f9ab224a21f5d61f00a502a61f580a9089e31bc3f2444f8a6e0cecafc844f289e23a405395be8587441c291891923020bdc17a8767099d02a60548c6f06761f920cdc647124902a605483eb0a6a0b0c14c876f0336113e95685d9070d066ea27819a858713f4ae692ad05860bda0cdc2fb15ae080410890f908c65ad2054c535089e17a4054844f0a6a0facb3e819b0c220fac02b823505ee0bd4947919f04123fb423e81e2833714d40cd92ad289d184629a809f233e513c4998611125605947f64611846a078c23d88fc815314d4054444f8a6a113c054c0a9029248a4308444f87d61f44227833b0e5a020c9598297130a4e2c31a87670d76006c0b487cb05e91aee1f58297271626143e8844f0c6a1afc6378933106118d614887d1089e0cec04192b3046a0a5c4b1863501a625e417b444f8a6a0e1ca27819b846a4ac47f6819b03d10fae585833b104214d4901869f2b7e052c1728591048e1aec1f5844f25661bf41c046bb8a6a126c63787410bfa10643ef848509861aec335482196160cec29a84fd2405202e5808a408fbf1f440cc42838312095c141444b8fbe112ca438bbe8cf313f451d444b889612cc56e444b8cf2112c5dd93d5095e2ea23efc679061e2b7490384b3177d112e33c87df061e112c56e47df8cf21f7c4108bbe8fbf202c14b8a6f0fbe2ea433c84a91ade2b72405c67909522b74187878104520d4c3ef8ba909a62f023efc679095e2efc256947d15b919e690386788e8f24bc3f94679977e12c45e145f38bda1d1a225c4a90895152630285fd0a9115962c3870b0b6e233446588db101617cc2b28da10cf11e9e9038c2a8f172c3c57585ef16311ca65f38c710bda31b2384c22d1c090f9e8a083e6879746ac1e546bd97ce177e1848aee8a7f1e0450844558a8a211a16ec99f23e101fe384807f158a13e456542cf9226130a15fc7a70f96007c3c5810c85171bcc9148330813f198439987290e621c7415f828b00be479404f869b059e1afc29f890108d61152167ce2f0985027eafd828b0e66198416b831f013e0b74685833c813f)) (q (ReplayFast.packedGroup 6 0x3b520cdd4331d51039606183eb048e03940cd94331d45066e7678e7f0b3a18dc36385830b6e231c00580fb9d1a03a61698ea281cb0fac07280e91f860b847ef40e981ca030c02980e90d0a11a47eb40e981ca014c23d8f6081cb030c1f582c50492091c02986370b3a03a436385830b6e231c00580e501f6066c9798f7c833719bc23d82e481f70b7c1698f710bee11cc2b28f6c81cb16742c186c70b6e231c2d093af05d6233446d88cf0f761f640bb93a701ca038c2af81af08aa0012074c0c307d60b1407d82e105a60f2481082e901d103ee02980fb08f2424a0c1d0eb22fa407a07dc053018611ec23c8fa70c6e014c1f582c50b02167407d87d5105e32dc2db40fb82ee00a41a3812902024234237908681d305dc01493af100e20143ec87bb10724e9c18880e501c61b2409481af01f6151442395e881870fac02980c308f24154162847301d200a40c1905920ba161c23d8f75021e11a482b4183858a03a423d82c508d241348298f750b0600a435b810f8e164b5a074ce991d2e3a6c2c3870b08f611a47ba89a91d29030e78b807780ee02cc029407787d601dc3c781f3133901de14980e900ee029c96183eb006e0a5c01a808b00a6106441a8e23122e030c81740e980ee0a5c02981bb0832563c053803707d6388cafd82931c36165416981d3293203a4012806d22a2535484d40c3901638ac52b8787018503a61f595fb00a6106471180e900ee0a4c70d8297006e00d405388350376165416981d303be4b0c00d810f08d21e8464f898a821f563c71182972d624544a7c909b021e19b203bc037052e284c3d280770306373402996272b1d060e03b95fb052e02dc301875100a501de14b80b707d601dc301819b0c9501de01b8297016201dc6d880b72822060c50980532c4e105cac7920d06ea0a5cb13803508f209f425984a307461dd213ec4692b1e0a5c3cb879310be09f23cbc23f12721dd662a907c8ea3105c51d40178f12005a005c2c90015078610181e0830718a45bc415f82be060a307c75f0c1d1a960098774887f1a4421f467f813e31e232ec7d10fd904ce105813287c715b41f143c985be0b847d340fd86ba0f22035c06b01f918ee1ac867e81771cc405d46258c761d422bbc5770c49190e15482f68c1f1d5c46c45cf84e62752099c1ff0265147615482f48a231974b1e448b84e22a1404d8a7688a3249c60d443da26e524a1cdc50122dd0dfe3bc955e84b7016cb9281f904b50dde47c8ed28007000c1bf419f8a223d5a044c6a50a81000e1bb839b16a602245a7800314ba2bc44f685b309622d42001c39b16a602245a784b116a216cc001844b289a2134472919115e1000e0448b4f09622d4411e8529093a47945a487550eb2238c5a380d308860df4001819f288214743f1806d08da3fb4a1e400396a21a9c0448b4f07362d4c3bb8b4b1a2a1b8458280030c3622642a0848b108e07bc21e439b81122d3c1bf8c6f0896484c42688e5109623ec111839b166e12c424e8b51169216cc3d188e32a4e18fc321967d168e1d3430985e1160a491419b80dd051e219c598439b895e0dfa044c08906ff481c5a6408981122d1cb12806700a502260448377895e2cda044c08906fe12745a4408995e20a5c52e80c5085212c45a8878112ae112c6378b530aea213c4428293249d019e033966f07d612dc53d82c50c92163c1cd860f0ff2173c9c693a5277e142c1bb80b308f611a42398479093e12bc27486b71b0a1b0410a80892a56114209ec8c31f25019e306847314f659bc033858f27162614a8f80b3182604f44b3896317a504f62c78479027a0ddc24f80890d81019e23d8a95016648a4033844b0b1e182c2e788f52a3e195402f85e101b60da40ed879706060c3c9038cad190e344a3cbcb4f168e129c5a64775803e01ec4c447538d3e052c19d82e48e2b036c1b4468fa27e2c641858b6c887b0d44907843c8bd32f741878ae289af0d4490791768907069426b4459965e0c0c64c40178d1e005a1e2ca8715fe303c6198bfd18690d6e3c4896f090505f63c7817c8507207c41d828286031744452860e843f16441804187874a12ac1d44159808600b42c28357048201bc1f98c8d1922374c1e2821f01c621542d08797275e056408d81870e2909162c884e70bd21cc4a96835e83670ecc0168589100e168442e88c706de17bcb35404185960102050c65100620d5c16588ab01fe09144bf87b508b2028442a81b30eea05cc411875319e10d561ad83548edb1a44298847083cb08dc29681e484fb1db4059840d20fa09f47e1476d9efa420c791811f210240bc83d907d0e16161c16688bc8e4705ac18c85b307c109f6120827c8e3f14bc58c8a491909002e41185a105d2387400588908b870514b0f445588aa51321aac0290b02170a02cc6c700b10c564c088e68547004400d95651331039e23b80e684e3025c15140e789fa1e6c05480db1ece039c298872b0e5e4e2c4c2829904e2586465383792cde47641aa8c73057f47e4aba427181b61e6c0548f6701ce14c439a872f04e21b0c239829904fe02a438091d9039e3abc03290a1058a3df418a91c31e4109c629888270ed9039e38f80e70bfe17e452540e78a62036c073859123b2091ca8f829905562622073c0e70f36036c39a872f04e2066419585312cfa56bc0548f67057e) (q (ReplayFast.packedGroup 6 0x45ac60b8eb109b216fc7e786850b3a010c852816f2026435408a8d1085734194afd90ad215200dc81e805300be169c7c584d9059a176c4e88c1715d642ac1b0878b1b2649ec15c45db9d6240f483295fb215a017c2d38f8b193a136416682d3202603fc2ecc1ab1f9d169e16f89d6838700d402f80371a72070c9f345a58ca2002c2f24563a40e45521fbc3f71fdd142e6078bff0dba30221fbd5a909a63e5a1a3c05f0ac6000a180c2971cad019e23983470166019c7648e6907ee3b042c78300868f11ec03388a70166163cb37803d08d211cc1d5824d0d6e0b142858d850b4a1ee43eb8347273e04a41fb90ce8b4b16941fb8ee31b5e3cea2d2cf991b5e42da1a3cfa71e9e0d1c82a45a38d3e06644a245998cda21ca2b7c5dd0889044e104820b022514e635093810a71159637896588a8701f4b1f4539a3a22c2a286c3051739139e87e8ecc89cb36d476644d99d6205dc7c541b781c606da263c6930de60cdc26389fc88c30574919804508c1132e3bc850125c113260459256898f039c39d43f9a92221ca115c22b07f111863bd9605266e065c35385831022166c33888c7105e21843fe83c310c618742a143af854a57142639288875b106405943a7a1523f3c9da8eb0872316742cc4387893a073a16bc9ad06810b0e23983ce802f1c6400b42bd85ae14d434889f522520a6413f82c306760e9c3c484cb0d8616fc64382bd09721c04054905120aa400c82285830ca219dc47685a10b463eea161c69105850e063c496fc85af0b5c4f0963b0bfe17e43a342f98d9a01ca176c40b00cd0bae7fa8f2a853f37241a0428ba36a34d2129c253075a3a3a129c3af0766405a107c2db0b26132410741ab85d21acc446416f858e0ba412982ed0621057611485db1bd502ee9098849102e477a050c6af0cd901662c9867e8037006c05080ad02de01641a183410176248c28e40bb82de12bc25a82970f2a127c1754059895e12d414b816f0f2a127c175801b12460bd4050815d003602ac056837507da0eac02f80e1017627449f382c51efa016401580331d39057600d84af096a0a5c0b787952212028405280ad0826106c1ba83bd01061634273846b25ba1824a96919d12e213a42bb874502ba0aac0d5416f8142006c1ba83bd096a0a5c23084e70e4a136434487671ab2216a050c01b06ea0ef425a84af0756017c14b80e10bc2576c05085a72bb20e442d2874112c6136417d95c9051602ee8148e910d9e10bc9cb40a1803648a4aed8375096a0eac041805f0bc20a7c28686050bfa02ec62692470fee15f40b783870cda36f4236838108de14e4788903520523a4481c80a120010a7e00d8375077a127c6ab823524520a7c041829705831644ae88dcc853f006c25784b5052e1e548848375077a127c6ab82350406576c1f683ab00be03842c882eb08be0b9c17a83a92af64f9c0088f7d13a221c41628059206a3edc81483151d21016602c8fc91d52312c834405980b21aec83640598d8e016414f8fc1274e3a72145c05f052e1ac471596c5137d006e17c829709ca0ef42c6808309ce18349c5898512ce354c305951f06be1c943e88731233a1d14249857705ea0ea434f801b2aca0a2c16044e588f20be614b860d08c212d42868369130a017c2b295db091243d40b795c905f2164455887d3205d0cc619884e5189906ae0d588428acb118491480ba874f1e24390883f094215141d3455f8746151600889d089b31c9434d86890e3206e226ac30f19ed12261c380db16e511be02f8b0a86f7017c14b88771bb504a62ca803d049a04a423d8ee4825339b42378f0d09120b847ae865101fe3c6c162802b02ee04a41d583bb09aa011479e41298b2a00f41bd847308d23d547a8812909b21f6426388f31e86241c2058f5a89ab00ac07f8d9c891311bc08c85d888df0b4c79344558f4e11542578c0a88ab115457d846f184a4f542588c3088ab12cc22a445f88be43c222acc2b25c6213c45a805f150653f422a446f88de128c57d446f893a30ac250947d1861115625c8c3088a30fb405b8f4887730dd41dc44498b2225c21e6cb6d239a2bf21bbd30708a10baeaec910905c71644360897085af1a4426a8470835f088436680c1018a0c3c0fa86a71492212c427870928f6016c44a81af1bda4cda152d44d113e489a13ec3331b0615e20f9c2d71ad907be09f853c835f22643e7848903f207bc076419b8fbe420a0bec5bf02f9039612a91f881870b247f483cd1e0901de03b805307d6030c072819b035e0b7c17082d303770b1431b856f08d206ec77d8edb0d0a3bca0ddc59d03761b1c48a864f12a106ee8108f5305d2203c9d741af8336092412380770c6e06bcb3783ed1e5206ec72e859d08f211cc7388e6b0d8e15920ddc47900ee066c23d8f290b0211a44ee8f2b1efa25a479241af80ee18dc73183ab0492091c0d781bb0b023bb471283030b0218040158f7c83773b9c77c81770056010c03186010f66160c2d08f5f112245f422441af85c64bcc6cb8581035e3bb45138f04835f3bec81082e91c49066e03b8f4a81cb030c1f5805301ca439c23c819b00520b1423d907f05a606bc7d182d3203a00a42c3935e835f3f9c81086fd1f4d066e12482471d02066c76c81af27be3aa20d7c2c51cfa3aa41698e8f0ca20ba407f82a5105211cc23487d906ee) (ReplayFast.packedGroup 6 0x9042ce858108f211cc2349055209e4134087800d01f25114823433186623eea10fc01b055a0a5c02f83a30d1e26fc0cf89a307960a0c10f8eaf0caa485a1e5c29700be0e8c1d7c68f048e26fc15588f7068b3aec903834487470a5c00d8fbb06620d9c141961f11ea59bc09182c5082a11a46c24331a0a23a4c0708059194a00b467742ffaaf2414a156c57f052e017c070859500b209243478ca51d263864828429d81960caa149c17705390a0e00d8d5a810b02142424281a1aa59020f1c3270fd106ee29d8ece836706cc9da4117809e481c08b40f99e2e3d2c0be8e6901f23bc20becf3108f63cc477184791e623d3c7a58e6908d23d1c3428f1682830014306413d800a16449eb412d8116038c0f1818503f9032e02780770eba013c03b89db198e067c09e812d217602a4065830f165e05f456d92750dd6481c50f8b3d0a2a562a065c12d21763954065412d998e04b40cf85ed009e04f44ed91d701960c3c93e8b2f2a562b6a09ec9db033e186c5a18229027a1bbc85d413d968608a403b9585033e276c0548bb50282484c93e884f0bde22d4a61927b29ae562a096c04f01961d7c09e86430259067e03b959a825b276c66386db00ee05f41878cf7188a04b4665417d968204b45974141955631140a08bb4827b013c03b875c809f032ca89804f0492091c439813d21d9015e49082d900ad013e06582670c5a15c415594c5048e24843fa86df009e15bcaeb416d84920b648e8416194b62d0459c91c90999050e26d8920827b032c6ef8013055626248c0826701aa0064a8994c5027a09246dd85a9175a485a09ec2490d71045e19584b31451035e0b0817480ef001403b40cb994e12cc90385f480a7141c0cf403f803e0bfa002c005007e5ac431c8052812708b42ba92091fb500160028092808f011c85783b32d59001601f8eaf08e600fc06583ab1d5e356c2ae84fd108a2d741568479134a0b3400281771d82259423490bc800b032c16681b51d5e001423487d9217a23cc32789652746433a065d0c1024604f473c409380a60a5c04986030bfe105420c80cb03de12cc1f783ca8197014c04985ff0c920d9c0918419082a17ec2c780cb1da2486494581030402076c8648b1a8197014c04985ff0c920a4c1b381230832105420585fb0c06163c14b85e101ae050c08b8aa31512481c11480cb154e48c490c884f108e29b44368283075e2a743228aa4828737ec90c928b176e08040ed90c91999045e14b80930c0617fc029864901ae089c1b38123083210542fd858f007e1784918877b108e207c0dd8117258650f40b6883d19921b6c488817c822f014c04985ff0c8e192414984150c06163c0a1928b03fe080410181168377076c04a8dbf2469045e01f8b851756570c9508ba104aa0f7c02783310ebe358a06bcb4514b62ce43bd80c5240e255c59f921915b5024e1078052807f182c1f582c500a6083c234840b082a106423d8479007e04a435b90cf1f46259486d403f89fa035c1f580530b1e083c2058415083217ec08b829708f2274c149847b058a11a490b837d0d6e36140dd9197094610d427583a30ace01fc1f0803f14560c143638093011e02544be8fa70502437a0ddc7170d62202c715926b0f0e4af208bc053052e11e44e9824708f611a490b82c509664b3c6c28ad906f2047c09496410375035e31484fd0c16014c2c7847308f6083c4228469007a1924b0f85fb2c8a082c02580d7022e13ac4e782af0cd2372a310c2d32811187612389168c170eec02942b385560acc9474601893a33aa2ffc37500a517e60b3820e8a7b07ac29e80a8872300cc1c840218b2224bc4e880210c1117de1b381228bcb06240fe45dda0ea3fe22edc3b300b117662c4858521cd084e1098ecc8b4b00ec3ff456d947e1c3226cc291160d131e1848afe8783098c4dd43a7a98a364c26143618f12131a1a2c05f052e34f41878b6686232e9431f4303879e11dc17242b9852e017c18182b884bf017c12f8c5085a335142f58bf6857332c42f78cc08543481c5b5425f80be28542f68cbc84bb017c719421589a605ea107c47900cd07ae09f80a882df08541ba8318824711ec02c41159f0e212c47d83c080bb006c5e9405980a640f483281150246017c02c901300ba3e2c9fa93df05be4f8485495db215a32742bf90ab05ea3f3c16485a518be0ba42f68be480bb016480981151e6240f4029811921523ac426c8fcf0b3a0174174880725b5016683282d321520454091810b1f16016475888252bb60384798903d1f9e010c9d387b3078e07ac47786cb214a0c7408096651fed042e01d810a824704547989065207a048c7c593f527be0b7c9f090a91d6242b464e856d21563f3c0b790131a724354a1b82e71fee0c4c9d782d104bd05be14d82e90592002c513852f106e5c44188805b1515048e02986211d623f3c81e811909b242a408a8f3120ca014c1d38807100a200c41c82a100ba404c169812302de42b4166868506220d14852416f822a3cc48328053041e09147fb825d2155016683282d3207a305c02c90ac82474194361805919390176021802f0f76017403187d9058e03fc0d581230b66025422a4115a0ca40f4afd90ad193a0ae401a8f8b059a045416990131f1603fc75884d90bb1045615c80351f164194afd8c9d215a42a401b903d00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x107421084f3011603cc07a810f1272061472481030bda2b9a11ec3ed1d5e0eac14b85912bb2442430485d1233a55d41d280f7002227445cf82d318b2087e17081e3974e2b940b5c54b11a905a6006805f040a47840d592070016484c42688e502d617840b4805f000247841488b070c36549c3b68b6882d7017c006820523c25724005878502d6484c427927d116a26d426c416b80be2b84005805f0522256c56a416980be0034102816923c257240058785000617bc0b581aba40e2b820b5c09b240105a68f080e1240e0ff2000c0e900b20034005805f000216142ec85890b1618fc00d88e111d623744288169040a484c56d416980be006c5a290e920fe0a5cafd840309e621d2091c48915bd0006074805901c200b460c800082231034059410f80be02a4056834681f711e416140e981d217dc006846908f23a8c83f8f7d20f61a1484140e981d229ec3a0810f2c3e0b4c0749711049e0b142fb800d01f605a423993cd240e097a087c0e914f6093c2df89f506b61db2074d61f05a6093c006805f01d211cc1b4810f074e0bdc00d919e821f017c38140e9ac3e0b4c1278291058a17dc006800b00be03a4091816902220d1c733810f0a5a09742f682a082d33b347d28fdd203e1bd427280ff0355048e14b82831706394a074c5f7001a03ec07484e502230034005829702220ddc087825d0bda330a088c30f001903a6006805f01d22bf471986f505ea248c1a340e9801a002c02f829701d20f341a385ed060a2cb4087c92305e903a6005805f0dea03a207dc297050648a416b40e9961249c45c9400d81d20d9c091800d20a23a4c7dd80f9205e03a412790552c3e0b4c801865101f6414c1488f7501fe043c82393f108e60bfc0ed8e530205043e120835481f703ec9f0902e81f7003414b80e92c3e23d42398469088d03a67498fbb00864144070968100b1003600680e920a6160482840e9801a0a0c02c858520a100368288e9301c23eec02180e91f761674120828320a602cc20b840d209e411c23c846920aa003482640e980b232949cb40b9895e2bba052c0a507563abc35a944f242e034ca6283c7175a576c03e8ce1114502961d5805f14860eac757921701a608f475d80a50eae1d7c35f860f23ca1ce40e582a2814b0eac757921701a63aec22080371251020e14b87150c1900b6749802d1d96020c767961f1cfe289c07d408388f200b6016805f01063a4c58d84b51c65020e016800b00be020c74990a108de006c76685ef0149020e148802d0016017c14b8e9301720fb42f78ecd0036020c3068ca71d0e081406d83611d920da422c904904ae140c5c240b980b2021475140a59cfe3b2c2ce80590d860f42016c02d00b2017c14b80a51d263a8c04283ed0172006c3068c8b198d02e601680591d4602141f6913309ce448c03e81df2752050a052cea300160a5c04283ed0bde3b3400d860d1d26257435a80ca810b0b8416f82d31d263b3c48e8e78805b0164005805f005a029400d8ecd017217bc1488e9301d20214b3e40e99d9a248c17d82f50cca0c7c42180f9084209cc9f88e868173016401680a50036002c02f8e9320e21ad425d80851d9a0fb42738db90ac5029602f80a50d7a3a4a052c05f014a3a4c087832a814b002c02f8ecd0bde3a4c19580858d8604447658e7f072239e2016c05905ce03845cf8ea320fe00b47e18021a3e64eba005c05f052e0214148802102d2002cb0f8c5f0d6a0f1ca2781652bb6248c7f6803728160a5405c89f51b26358c03e81e280170a5c042816b055a002c35a971105b60b4c36c8791173e08e2005c2ad04d20a5c010816b00b217640b480a5010a1b0c02f94bd15ca05dc73f8ecb0b3a16dc46380e9174e002c10f8ece855b12d40424269852e017c04284b1240e2d9a10fc2e1173d05ae04284b5010a0a5c53d8249014a0084258876d0d3211cc234874113ea1adc0b584ed09d22e04914416980420214361905320a23eec19885810b3a587c2db82c5119a11e4234847311b619f482a40a5852e021402f8111014a587c62f8330814b021425a80a482230f1cb8881c32bb5029614b808508f60cc402f82d905be5c440524021852e021402f801b0b22043c01093df08f60cc4052cb9f2979008601083310506083c23984690816111cb0f4021810a0a5c08780a50b7e27d402f8c5f048e00842b88111041e11cc2348e6706b64f3444e816b0d6d044614b808500be043c62f8247004217442b8801b297a02942df80590942575c860410f852e1dfc49183c6814b0a5c04286d70daa1a442244085855a0a5c02f810f0d1e26fc042811102d2200401c80a5122e36b43ab851e82230a5c02f810f0d1e26fc042821f05220ab40b480f50222248c059411185561da428e82fb1242050c1348673128604420b4c29700be0ebc087408580be0a5c08789bf0d1e087c14882ad048e531415588f705ba0d141558247010a05a449187f51fda46dc03e882d2c82078e1f882b6810b03d41de82ab298a0a44421876905ea432417d805705b6078c1c4811107ca021216ec29700be1a3c12389bf033e3abc90b84c3047a3aec2208b1f0c3a1fd43ab811105ba1562087c33106ce043c1d5821f1d26414c0708fbb20a216044ef802b02463dd2087c21f1d26414c198836702463dd4015961f2cde3eec82882c50e82) (ReplayFast.packedGroup 6 0x112c60d8095021d0f6600286092a5a375a1e8c0050d061c640fd8376863f0c7c60640178c0a005c896420d841a3dd21e5c22d01c100060008d4a878b0004a3f405f8002017a1d7c00113f500fe000803e82c300040b043a58002168a1d1c0010a850e760008d10857b000415e4391800211421c4c00109150dee00083c486f300043b74377800228ca1b5c00107b901fe000807e86d3000432e4075800201d21b0c0010b690d6e000837886af00044f1435580024d921a3c001198900d60008034868b00042824331800210ca0f3c00103cd0c7e0008d18860f000438b4303800226ca180c00113150bbe00086f6833300040cc42dd80021c4216cc001145d0196000806485af00046d842d18002325a167c00113e10b0e00086268573000465742ad800225ea0ebc00103ad0a8e0008f3685430004a084299800258fa14bc00128b90a560009464852300049d642838002580a136c0012b5d09a60008a5684bf0004a4c425d80021e9205ac001016902c600080b0816f000405b425780020a6211fc001047d094e0008a66848700044a3423d8002253a11cc001151908d60008a90843f000452a421980022a02109c00114a508160008a8483eb000452c41dd80022af20e1c001157506ee0008a5e835f000453541a580022b220cfc001155906160008a5a82d7000453e416980022a9a096c001157d048e0008ac6821f000455a410d80022a4a085c001155d04260008a64820f000453040f7800229a207ac00115a103ce0008a7481d3000452840e1800229ca06dc0011599034e0008ace819b000453f40c980022b2a056c001158502ae0008a62814b3e6c61640a383920cf43798342812f0b6c00a90fa810701dc016407184a6405480883b11d11017e91c83390cba0f3a016c239096201c466f805f047200b467c8c6f1766025c0418b41093a33a467b9585035e4942041c4b3047101c611c849d19d200b467c8167096612c45a0815719ee067cac2819703ea1584337884b023254f40c8402d847212cc0168b4080bf0004554402d845248c442588fb112a1f844288a011406127467484b119ee13542304023823205cc0964021833a10b200fc2ab1241006e2498c60801b055435585410cae0bba005c48f0321000600f80e9001a017c14b82910002002c05280210c1a020c00d820506f5008600f80e90016029403880f900b2003402f821300460ffc241401ba7ea0a5c30693e10041002e00093f5003e003402f82970016006c30693e1053a008606d84048017003403880010016017c0108023096a4282011c00127ea008400f82df0246034a010c0011a7201c400f80e9001a017c5858ddb04ba0b7c86888b71891002e91495db00be0bd49f3810b00450006074805900e203e40188001001a0384005802d02ee3e8c7b08021060e16ea005c00d000201c4148801f01d20164005805f052e029457281771d9616cc05185910c1a547c041938b02c61c0410280db06f627242e88f490375028e006800102ee03a402c805f09ca448c05681a51bb61c0434981ba80e3007c00080e9001a017c14880ab0146228c9d4807d01e601c4064802d014a125475740c980b205dcac680cc80e30034000807d003e028c0389565041200dc074800b00be0a5c00d85910c1a547c041938b26b2335406d962f0d3e572451a94a5164a41041d38eaf06d6412406495f10fd503ce00f80ab0146228c03e80710522003402f829727ea169c0e18c7b049203cc00d860d0106048c24482cf05ee21da079c01f105a0c0c069c0ad2101028e01b801f000203a402c800d00be038405480a306021fd405684e51d9a3f7487393f50dea16ea056c001001a002c02f82d10bda0ae2055c0f5006e007c00080e900b2003402f88431216223c435893f208202a418084e507f60ada00fc0e9003e03cc006805907da02ac016800102ee033406980ad084e077462c40ad85be017c056810681e7164406993df01560fb400080e900b2003401681770199034e1f680e9056d007e074800d00be081405583ed00020164016817701a603349ef881927ce0b7c2b5801f02120a446a740d3801a02ac02f80d30036036c33c829c81a7003400080ab005a05dc07483ed00b203349fa8944819b3e8cb828f60815702ac074800d00b20eac1f68b9f01a6033434f82df05a6078a069d27b00be248c23183a6819b03a45cf800d00be081419e86f31d5e11bc3c4883f0a921db2055c3ab01d2003402c8eaf015603341f6816a819b08d40568e5124520862055c00d000203a41d580d315ca05dc75780cd242e0a4414b95d90ae615c41f680f300260054055824704da13847278ea281e703a4572856900b2003412680f305a6043a079c0e9173d034e074856927be2e7a066c291052e57640748eaf0b2e15cc2b480d31ca24674317839d27e20f640668da5253d033607480590426326c2e382430bb20fb40008357001a2b940bb8033019a03d40558411004a269c820810d1d8e373c32c8ba6819b038407c8ea30f62173a000c169000203a402c8297019a0d1c3068212819b05a400080e900b200341f6823d02d6394400680e900b200040b483ed02d602b4213852101ee033475783ab01e61b94b1c416b973e31641a182d3043d043e170816b174d03ce07480590002084c757800b0f0a05a41d5800d00be)) (q (ReplayFast.packedGroup 6 0x95c319873f298a21ec205866d1a72064200bc01b000a0dda008c0170022083a027d6bb2ddd00460028257002e00140258591140e44240f380d90406082c05681cf048e013c02e801100ce1a6409c813d08e611a420c89530d6e153c516816e827b02b40028017140e44242c8952d09be0c1c0f380d90406082c0e792f70c12099c03383ed0bc23abc01682b7066237ec1608777112e022c90040ad896a017600b80050f2a4424aec8a0700ba0aac171405d800a4424027c0050b22091c36f81e680970014aec8a070b22091c1588609034245a200bc04b27c2005c025804f015a1cb403386050a62001402e845f04ae18cc46240ad800a0eec1dc405d802e019c027804b0e421cb439886050bfa14c40088211225a0dd4990914b1b7a017433183bc80bb001421d8376809f005c00282dd002e0014027863304ad013e027804b0e421cb400b80670c0a17f42218545139d013e02587210e5a005c03386050bfa001419b82570c664bdc0e787bf139d012e00b804b00ce18142fe83d12259012e00b80670022001402584c304ae4bdc319887b000a095c30282830e7e102c027914b25e60642027d18d135e4a7c8cb404b80ce005c1ee85fd000a0174b249246802f006c34f818b00ce14c424d80ad027a06a40028257003618142fe88c90096068c16280110bc212dc0a289af048e452c26f8379282a047c6c2804f06ca535c00b96c5116216cc4a08b98833317841348e2b06b64b04358413d80ce17f4302801b0316068c00283a5098502b603385310bfa181400d818b03460014ab487d10332130a025c067000a11542fe86050036068c008804b0372070c09e80ad09f246aa0e1c0670bfa181400d81a3000a11540dc8bdd28fa2b8ca4388c90a1906e6002804b00222f5c09e812283471a4c896418b80ce006c002833b061a06a40d18455000a012c9038351109e22d4008800503162f5a0d4c2230461068e00d833b034617843c2920f109a2394903960700360cec2f08bc713de070a0d1c0110bc2040c4ec87852926483c30c884f183e5c6c610418b827a02b49b38122827b02544ab80c51a3e062c691404b8f021e1c69e401797925b145ee4011802e004402580050371012e18f80170022019c02580052bb244242c6963d08d6270a025c04b00360bcc420404b8d3e1bc4002912900b9004600b831f00ce00140d183750352004490d825680230014aec83a900220064026804b027a072405841a980ce343c00b41a3802e019c687801700ce001439685fd0c0a06a412b8565066e09bc378831f107e15f416981a28353019c420801a8347117437884ed2a9e471a0acc50b0205005e033801702b200145038591053e4ae43044159802e001412b827f00ce1cc437885650bfa1814396912d0346102c20983d500361d8c07c80591d5e00c41d3401780ce0c7c1c4800504ae17f400b85650de21c0413f84c507da068c205841307aa006c12380f900b2113c01883cb230206a4b2786971a72047c0ac80cb212a235442c8ae48797001400d806704ae17f400b856504fe073c75783a7809e05620d1c5650e860fa424b82090416068c0e7890d00350e260029109140e16440f3860904161744469431f8a32019a118c23107950a2e6a08d3d05160692107c01b041e03742c883d885e70014392872d0f1201720fdc6610e3207ea15dc18103a208fa0dcc4b500b9006e2c881b9000a27440098015003617449dd95f70c12103c79c84d111924324104820104224b1427692d3056a11ac1d382570576079a00dc1b927c62744008961f26b200141f1801b05e605049c58bd107110bce4e880110b224f8cb0f9359000a107c298952d2bb257441f28a19298a2c0c3ad83bd08ad006e0dc859113a20f8c9ac80f90022587c0028067083e14c4a9695d108920f9423a82f3003653143ad83bd1d5e130c0ba83eb063d0f8eb0f9359000a1d5c3ac8067083e1cac503835707c90dbe838880d13990ca690b87b68577164400285d3140e0a24194887f063a0aec392805c86db3c4c78a8f1b1cc23bac190c5850dcd056607c80591d2641446528fbb0b0a4ed48fe880702b22174823836f07da4eea0adc00502b6281a0dcd61f03720c8424e836d0abe3aba1b6d3e303724d641b683ed071205021b6d35901f20164018836d10aa168419084b1037212cc00283e304ae414474994571f750fae1a18cb687c72c2c19592171d5d0c86190806707da06e4b0f93e300b2078c1f18dd920aa400c1658f7483c7078c65243e3800a1784016823918d615ec63341b983720c8603383ed08f2001412282b68373587c00283bd0b224d644e880110026006c0dc84492bb2061c50c87948373006c0028adf00ba1cd4390872d12c606e4a8f95a307c60c821f2c005221211921efc00522110f7600282dd81ba095a107c00504ad019e0338479041e05041ee800505b9019e002820f00ce05041ee82dd85ba095c00291d90b2226140f380d901ba006c1de42dd800a2a3c4b3896305b90f760028826841f00141078291055a095c2c893591242547c352420f841e05041c493e108ee00140b185d11e920ada1c4c00502c617444c291d90b2203e402c83dd07120f7c197c32f03cd0f7e032844b15ca06d484a43898e6a1e6c1c48b9f00c90f761f98f4923421bec39a806507132534054410f8712) (q (ReplayFast.packedGroup 6 0x13c44258833112a1e14028805514162824162828b0ac2518c07f810129be4c7465494c519d50d8e04780bf14210d4e041819f09e2212440b8c4705160234673863301ba067c1478c0f04aa025413a428b82a205540ab8ca919d61afc17d41b78a9a37ea0c4c7ef031206dc2f2419184520d4c42587e112924ca20a9c229061e0d4c0a984d3033d054e114830f06a62134472884f110a1f3c42588951ade282c5048ce7018a3f6c510836323ee581c508805500a216bc2d585c5004601bc040863b02a60072040c30f02ae065c98e87c1003900c6298851b010214d423f85c127721ccc3978701016e0a2c07c8059210200c41ff819085171ccc3978c4881031a6c38d87270d12491c41f808080ef01dc14540ad80ee02b2149c07705250fae03b85e8875f01dc1d7416180ee05821cec07707390f3603b83cc87d301dc22a43e580ee135a1f1c0770d1d0f7603b871e86f701dc1bd43db80ee1c8a1ecc077124d04e603b813887a301dc410436b80ee0daa1e5c0770e510d5e03b8356878b01dc3b543b980ee1d92198c0770661079e03b81e6876701dc5be43a980ee175a1d3c077137d0a0e03b8282874b01dca5b439f80ee4c4a1ccc0770f29094e03b8252872701dc59a438980ee34a21c0c07716a90dde03b8b6c86e701dc5eb436580ee2d9a091c0770245043603b810c81e701dc079434780ee2c62197c077191d0cb603b8b5a863f01dc594431980ee2b8a06dc07701b5034e03b80d2861b01dc5ce42f580ee2d82179c07717bd0bb603b8bdc85c701dc68b42dd80ee31da16ac07716dd0b2e03b8d3e858701dc6a142c1a2e645b212bcc35156603d20c8c5891fa20dca08dc7f505e9012e015879d0236012a0bec4790c5502c623e8a3880bb0174058412b836a1c2c095409d86863a8a03cd21d063a0b540f5833e809700a404e400582820eb420a858f08f6012c00284b10015012e0c8814107be002c03c8b96800b05640a083ed05da105400282570e7e163c0c8817d057e11ec1d680050bc2012c5ae81db068d012e10780cb145a012c1a042bfaaea0a3a15ccea320fe40cc8468f7d0d0a4212010c34300420cfa15ac08b012a112c14fc53503dd0a4e339863301ba0a3c39f9649050615bc04390d7004a092c2be82b523a109be03b825684d702dc07c4251816e09c407c424589620532118c2350f0a07da0a6c4b5029a1a440058471057a14c41e28f45058603e20a6c691001611c415e8531078a03e415c920705a1039e3488789070227d4005814d0e7612fc073422580aa1f12111c13d13d50886065907882bb0c3c0ae4219827a5a520f9c8bf016d071e65c800a82c700140b141c38bf2002a0e0c13d2cfd06e60028244836304fc0d841a3827a57320d0c13d18a5066600291d8832300146cd418b827a586a0bec0052a59017e09e805e82df00145034159800a57620a6c4bb001504f6637800a82730c1c3e9412b859604aa035c02f00d504d61c991d0811b1c1c04640fb80ce4372068c6b91a5d02962e6857680bb04fc41a403f914201641d99122805b03ec5cf400b82de002a008cbb1012a05a2005c00b000a0044033802d07b6492a016c05d00ce029401680d1082a11ec23484790d6d00b600884a100160014016826b235600fc00585e119ea33b45d881c102d10346008806707da3294757848f01a2176c02c909521b611dc23a8fa311aa040414940d180223abc2478ca5090e034409a8eb51d6611dc23a8ae511aa040432784530b964e8a09ac0111d5e123c068848700ce16147648ec7081e106c23b84750df603e473c88d51aee507a068c011090e019c1f68ed51d6e3b4c23b84751cfa35e476c40a58022128c250803f001600145b28723063201fc02d8eca80bb004424f8011094200fc005805d002217842518139014a0564a7b85dc814b17840028455001600fc0818135111222cc472863f01a216cc0524139800a11540088c0915f230b410c8251298a2fe209ac22504420862068c4550bae535c6c891c5115e1d342d988dd0e2630d2056c257057e079a01fc00b00ba001401f8335033a164458a403f800a095c0338533007d01e600293e1065d00fe033800b007e00146cd858f01a100fe0058005007e1d9c3ac8448807f0044a62805d00ce0a3c105820301b2035449681350f521064057892d01aa03641088f9d03e6285a005c05d0022019c00285fd0c0a071ca62800b0eaa1d843fb8721007e052c3a9870500f20eba01fc00500161d8400880670de617f4302805d298a071c12b80ad0e421fdc317824713ea1bc43aa8531058a0de401f840b08f60b9403c936909be04f46c2403f81a200fc4c4400b801611b4005818b02fa0014033825700ba002c09c814d0dbe0ebc0c5872d002253142988881073e34e423d832d01a105f602e80670bfa004430281c7000a095c056857d25e630fa005c18b0f120014396805d00ce17f40088605038e095c056824705ca531429882c502fa15cc440839f001620ac20c840b023e116c2518cdb15b236120bec72d0f1218142fe85310cd6128c0c883670832102c0be8cdb06b636120c5c05d00ce17f40088605038e001412b80ad0a62256439d955110e505be24f8010827b0044a628005033226fa056c7250e321f6c311405d80ce004410785fd0c0a071c00d8005002e123c1cc87f70afa) (ReplayFast.packedGroup 6 0xcbc06c8b1701de14bc18b84b718d503be06c84b9162d036611a832f02e2036485184f1109620cc5f7878506c631740aa826f04fe03bc085805100aa271c2b0812502234c5ca6f86870b3a1eaa06cc26f01de08d406c8235044e0cbc08884f1109e5314641815703fa1e1450880ef021601444e289c700d61582088cbef01de0cbc3c28235044e05c4005961f0222255c5c880a9192617b421e9287240213cca1a8c74822309bc11a80d9818a0362077c32f0f0a08d4113817118d635bc02d852f048a324c5f792350bda48c45c8843d1096213c27987e10f9e03bc07581f90116096c0bc90a302321ad4a1e82fa82170cbc11a822702161f34426920e821705c474990a3046a089c4298fdb187203661498c7c81a712cc10f40cda76a010c5ea40cb87da036204fd1a32476027c8cf40c98e3a027c8e3827c815b000c0668c031ade306a00dc78d0192032c0b3852b25a60804101801b015a109c06980cb093a12bc0b3852b015a109c20e807d00364b4c0ff878d08d61c74b3c810b107e0e841eb924682171e3400d80cb02ce14ac056841d25a607fc23596790d121a6c04f8c6f01922814a0a857881a7028c39b401b81964b4c0ff852b01921e34069801b02161bcc8c2918d0e7607ec0de410b8506006a069c0cb0a56059c3c6841d084e194c39e92ab00fa0a0c4d840cb815a31bc065852701a6036605b88fc81a7149c05680c90f1a31bc0be40cb98de112c064919b043a08ec00184b1095e1274b3e80d31096032c6838cd91ade042a069cdeb2b520b8a065c1570fc223ec9bf812105ba31943d1852e815b02b4064c07f0a4e12743c685590406032434f879f051e09ba064c4af019603249dc84b118de02dc3c68559040612cc34f92030f3e1cdc40480f900ca59bc1fa8635076602541a240cb82ce14ac20e842718de0e8a064c78d00fe1dc205ac07d016700dc05a40a5a1625702018c2ed012a036a009c01300620292009c535019202cc06580130316081c89540cb81924acc09e8537034207040098e59233e076408880af04de0ef48b58ad7051e15a44778a4c814b004c06480b3027a032c2c980a4819701f423583e68027032c13780c927ea088cb80961f03c250cc10c828f00260e12065c0c918de04f48cf818b2c3e086447e81ef15be14f4701911c81934a5402f9180816747e413740a58d1200e41de841d04de21cc03e849f08d624f4147820b01b21eb4374407f801612bc002c07f0386001203fc07f014a09bc13f801700b23abc059813d01ce032406585d120a24114749879b1f760e4419040b3825e050200bc0a5002d02b600d826f016647e2052c00b00fe09bc056878d014a1cfc21b85d101a614440e3816281a725cc14140a580161e34073801b242e0294064c00b0f1a16440b180b325a614ac34f8203075e1a32056c3df02b202cc2c880ac80ff002c257807e810b0a848af837880ff06e4059826f00160e1c13780b301a6070c09e80c90bc24bdc198807f07da0b64135407f84de4bdc00d80b301a6070c02c827f00fe0212069c20f02820fb4059826f04fe001402c80c9010a034c03fc07f085e41143738fba81a7002c0e78487091e12a4250829d27c235fa064c07f194902ce005819902b64cac0b7407f801612c424e84b3039e3abc14e403988f211ec01c8fdf1f4e587c82a82c51d9e1f2c81082d3210500e6059840d082e00e41d680352c3e1654162807f2c8211a435b81930b0e1c2c0648fd311da221c0a981331356034c86741339f3236647b540d393561a1482340c99f3e436c82690190a8e3f5a03fd61f006a02cc20683ed082e0eb404583cf03360b9423486b706ea0034099907b0326161c006961f058a0d9c1ae864f1fa623b447988a900fe30bc52282cb145a0324284850f172a0df425c84c5076a01da03fc5872c3e0b147e988ed1dde034c8cb9569097213ac1d483db00fe4884a1090ce83273e9486e90e71d9a1a1482940d3a0f6161c006835d0c9e3f4c476888702a601d40c98101047a034c2f38b950ffa16b4115419380b625d416a85e7172a4fb42d687fc82a739e44d58ec0819329145b580c900b63b347658ec11d8e34ec73f413381660dd42068039093a09bc39f8a2d242e073c09981e504b9006603d80190d4a1d846b1412b8b0e04aa08ec101012a2b9c2f68318820306bc2f68252819f00342f68082811b0e9c7158ad9227209a2039c1210f0a1f1a007c27f04dd00360068b45036e12cc67a400d801a05c40db8cf5096242ea006c19f044e06dc67a8083001a1e147c78600801b003c0cf805114162824041878509e2212c44a88fb001a0b140678cfb020233ac0cb815d02ae01cc98e96050c9e02341c14101836e127467a400d8106003c30d819f09e2211c40f8285109620cc8fd8785044e282c50480f1280a16042ce85c702021b0c10b800d19290406041819f001e31c40db8cf51416282467d82f90c01003e0db8cf5001e12c467d40cf836e12c467a400f833e020c278884f10961e14623805100aa089c0db8cf51416282434385ab06a62edc11b8c0f06c6040463886d11952033c508828b03f221a42b0811d001d033e63881b719ea303c11b80830f0a067c113809919c614b401181530326037406791f88517020c3c2819f14224a8c05e8ce7071647e40ae80cf819e33aa080c19f0106)))) (q (q (ReplayFast.packedGroup 6 0xb4c170902080c70b4c0114043819e01fc76690e71fba414c02180c7275e0b9c174901f1a723e940bb802b00c61ef4468859f21d6025c0c140c780fe3b347ee8043100e16843dd88c70b3e43ac9fa89831f49030603f8ecd00b2439c7ee970520a502fe13486b1074e065405240af815e029c012400785ca008a001c007000502e60638b8681670bbc24881f281571ddc2f69114813f41747df8315208502260c990ea80df0224003800300de144c24e8053045a006c16a9231109e22143bd8381018a14942578083074a10c400284c924a101be00d82d5000e000c29283e900a60bd40378319095e08dc258808306ee08b4918884b108e225441d9219093a1d5c3ac832d22b6008c0a5861f07260a0c920838104aa497c1ab831e80df006c16a8053012a4b42003c00700de0226903836480df001c1f4801b05aa17c4029809904de08b4918884f10921f3c40b92c904f603941c0400780a601bc029809f013217bc0558089062609bc13f877d00a657a442688e50c8218fc30a85b3045a213c42487cf102e03ac0768007017e030403187b31e0e0362044c09f01561df42f7805301320224059801b015225ac4b6830716660d8c5bb84f1280a07345088007108e16cc2d780c100c60d3c41d87b3031a2e52059c09f01561df42f78053013202e404f80ab07da05042f78283095e05842d990e68157022402980ab01a602cc0748b6b0f0a57a405482bd06760ce4348884701de04946c98b3310762d7c9268b2681d3022406984b10165034e029809f0bde02643bb822d240102e618392008157022405580b301ce12c45b540b396e2006c5b440ab87da1c040a0809f0bde420204fc08915f2027c2588afc813f1b0c0448af900362bfc2f58053045a0c441e280b88113014c04f8099045e022457f85bd0e9a0e6a044c053013e0264044854d001608bc0548d8909ea100457b81cd024a10fc1e28aee813f09bc04f80530166022404f80ab00a615342f792c100162d640549052816714048f340ab87da18cc07c962f0165027e029822f07da255404f8aff126217ac1bf87af116222bc574889510f2102420383bf01560eac069842909020df41c78af5099615b42de81f9017e03042c5874f0c2e185424688f1000e0482069c053045e027c57f837f116623942f587832c0e2bca055c3ed013e24c457f85eb00a608bc1bf88af10f2101c1df8409115a21f43d78ae90a9a002c577873f15e644c48bd83b128d1027e0448053045e02a404f82bd15de1a7457e409f81121e0c029812500262bdc27a85532dda2ba4062873f15e50226029806f87da0942029c09f00a646ac08440538962014c0d7801b0111014e07b825300de014c05580e902fe513204fc053015601bc07484f909fe042400d81ae80a7094c04480530a2606ec30c806f0426006c08083552925014e1098089003604040d7806f01d2000c05b81410136014a037c06f0113481c084406f803606bc037802304a612c407b826d0cea4fac42588fb095e155c0c2406f84a601bc1098089035e040404f86db0dc21b8c05581f523960cd40dd84a70296597c084409f842602240d7810104de01bc129809f02120c1c25385f3037613dc90d80aa813f034c258809f0376094c07b8269298a041c47184af0309034e129809f0376186410980890202049a04fc06f0a5a08dc0a5861f05050226037869f038101be044806f003605040d782530006084c2f7814b0a52597c84584fb01550226037801b035e0cd40fa86e3042609bc1298777000617bc25880f7093a041c35387490c2618640dd84af01ba06142d9863f06220a3c46f81ed123501be001810900de0cec4b081ae80df002c0379249035d01be00189610211008e04f84af013e008c258852e8047027c25980d3004604bc63380c5021a18644db89b902161b0c3c2822d06562c34278855101e22884a02853f1096213c423805500a216bc2d585e3112a2214915806f01020e343f383c3011222ea097c02301a6043404f8d6f025e2c44471849d162504be04f810d0216034c2d989ed00461b0c25483b88217008c069810d013e006c0068c811ade238c58e84a91911008e04f801b0046034c0068d6f025e2c72011c10d01a6008c6b785b313da04bc5754023813e12cc069810d013e006c107802324f231942898c69054a4b441df808b0a2d008e011809f00360f2c04f86c30656006c107833f206d008e04f8b8b046e2c34361832b136e26e4086878501a657a442488dd102e213c116801b062604cc61b80dd0c9a2f9c1e5815113da0d8ca49960d087a16bc2d586150ce213cc3fd8191003a008c08541338f0a57a442688e5108e207c42787cf268e257c4299253044a4582086c0d301060434097834700b60f7424e809e81a7034c086c4b1013d034e04f80d30a5e043409982390b661a1a099c4af013d04be259809e824b004c2914121889a4abc1e9410b902603661308278813f481c00580ef01b22c5c0858c930242049404f8c4309820af204fc535013d04965f7832f0242042c64980ef01b22c5c0058b91046213cc0a6809f188504860858c9301de036458b8bef065e002c0738c43234648ec5b992ad06d213cc1188b90821703bc06c8b17046a08b4197878517de27b42f69231292621243a688dd0e1e1b1c25c852e80bf14d402f40ef846a) (ReplayFast.packedGroup 6 0xbc03f8299016e0de413383d101d60062017c0110072001c361800d0046028401a95fb009a03a401790ff194900beafd8039006a008c026916b0ad2529401b825f132e00b40ba80a301b23732008c011005e008a008c00d000e00cc00880a105c223543638ca480670044050802f00460b7c170800d05a601fc45080b8805f0044006800706163292008c01101420034003961f112611ec23c846908e659bc1628033025200bc82f8ed9012e0f243e58fe6805f01fc041802f1f5e3d8c7d48fab1ede1c2c2c38104805f01fc01780ab204e408c4c89024815702ac7f087cb1da902ae017807f036a04ac44582e91fc9020e7ba85b920b2401c095905c8067587c2ca889300ee01fc2d9820d00661b1c36281db01060cd48c0851681070c34079960f290e01bc259837280ef0aac0a1826723a100ceb0f82c50d86415404b807700660e9c34083ea806707bc8d1803280ef01dc3e58fe3036a3bea03bced7036a39c2008c0a10022587c01e859508f611e423482d3137a1d9c3b08598802301dc006c00d000e1b0c08b80830efa02ac06785ef00363774a438ce502d2031411684f10a7e49fc29b8010801b47e400386c3022e020c3be8283290e0d348ff80a104aa003419b80cf04ed02ae00386c3022e01fc8294043a3fa410a006c0070d86045c050827f0046001c041877d0d863a4cb0f8043001a006c2618307167e53141a6906f19450036003807f019e003482e8fbf208619d48fe90612bf63c72021c2550966001c041877d008605a41a68849102e09d40088099037e0ad2050c0070d8640bc08b8007173e11e465b4033860a0c32016c03700f60172004c0b10345001e0698007001200b412784b100fe59bc3b6961f09720b4cb8884a105be00f42df826f08d226f4019859506820994518877313ea02842be82f106fa02ac239932f060e039445c889b0aaa0c0c02d8b6503ee2b82072c007001200b412784b100fe59bc3b6961f09720b4c16f803d0b7e09bc23489bd006616541a0826514621dcc183964c81570c1c1b383b72c9a21ba019c0070012587c16982df007a00b412785bf04de11a44de8473007201fcb3783350dd90026003826f005a034c01980372bf6097c2df86a506f2074c0ef8037006a121404980dd00124bda049c4a113e63aba019c0d31d5e039413780ab051200cc003802d01a601fc1418ae5194a0c4c18e832501262e9c1af80ff229a2354153882311da0c6a072c0ab0066001c069807f0b92485c076809300460b8405cc1e300b102ae03b80d28067001c137802d01a601fc9ef93f50ad216fc05580331be902ae9ef856b05be008c9fa807f21aa370c8dd9711110611dc26783430d5a071424a8071aa0e4f94164807081272b945d382c7194901de03f8c9b007e030413980f8809b02e4a83402598ae0b347be400781a62e7c03b802d01ce01fc23d847308d2587c01e84790b2a07a425884b90b7e27d4003823f004a0ae40269181189101367be8ea303d213a44ff902e804b09bc1588327055e368c4fc82870436009402682f080ef034c01c8b9e800f283c0034033a3f20afa016c0d300ee00cc03f802c8067024c06980770156265c8cb817104de01fc06c80e506260ce419b8265063a098c14b961f0066043c07c4033884a00cc1ea84dd2cf100ce8e9873300650396069809300ee02ac8cb899701b203bc19d80e481df2adc14f833c81b309bc03f91f9088a0a3c1d787670ec248ec06c80eb2c3e0cf47578857039d03ae3b0876705c20b4c1248e590afa119c33640d9866e0cccb0f87b71d5d02ae137807f027e00d40c085f727ea0b7c01d8023067a0c8c8fc8df5194a235419482c9174d01de03b80d9007202ac049807f08e611a42e1966f08f212cc15c83e1034e1be4624407781b202ac049834108e611a499784b3240e01da06cc0d3173e02ac049817101a60d0c1a08c5905a60b84189803380b22b9446a8ba70066456203bc07717b102ae04980d300fe05d409f886507b202ac8298fa501b207bc01c85db21cd036623a847308ce4534875896901f5024e03f809301a603641b580eb01e24202075c0eb01a603641b5828301dd03ae0758093205d03ae00d80930fca02a400d807f1caa18f404640d981263a8a055c07f07b23b32049c0d3015603dc04980d901523a4a06cc01b0986036407c94c506c22d72049c0eb01ee034c03f8ecd020203d406d8093058503d62f695e501e904061c485ed1a5503de13780d301560dac97b80ef81de014c0ee8229241e18644279493116a03c43a5801b034903be02d95e516ad03ae13792f70157034c03f80ab01d6329417f803901f103ae13780ab01d63a4c1b5827f01a601fc07680ef01e24174a5c90091f7e16c49da961f049e2014162938920c103c62f683cd00b603d2077c0ab01a63294b0f833b066e039614b80e481db0b4c18e88ee81d7531424c81cf0986006c31040ab84de02aca6281cf09320b4c31080a9280502ae0698b0b01d60d840548335015503ae13483a704de1e1411695e506a21ac442491f9102e1e62074c037298a073c03d82810235039607c810f00fe0d048c0801b0846181c15140ab85060df490b83a7014a09a405586b081b300e475740d381a6006c02140d3a43e034c15e804281a7487c021807f0eda019413540c784de09fc2ce8d80812f)) (q (ReplayFast.packedGroup 6 0xcecb0f404584de003400d80a903d61304119880d18860cec008867a805f014402f801d240e01140bd8849102e0004017804a80a309bcaf6801d240e01140bd884d11ca211c41d8785001a06441b1805500a2012c092805d25461c1cb03808b04e60494009807f0a6a108c66792411a1101760bd88471076212c41988950f0a09bc13f8a25144634946688d1d0d0e446c92085ab0b5e0a6c12c80811a363e24659815502221582025c01d240e011400092a3178e01cc011801d240e01143c2800124a207e42b08119254605ec424881710962254137800d03ee13cc05d802f1a4a33fc24f869f1a3654c499040458f0a05c4183913f061e38ac05494c51caa2f646988cd7242648d40ab884f02ee062200ec26f001a007409184b528fa036a00ed20704de00340b883070756090c3c284b5093e0694096830f02ae3e3c0ae819702f60074022884b109e00ac030889511f622143d9931d2c0a193c2c180fc805f09bc3cc91f880030004137800d095e12dc02e400184de00341d5806d1d26000404a8091013600bc25784b5093e048c12181a5025a055c0ae801d008a012a017c06d290d00060369487000100a61a5884f04de0034749805101c61654b0f83bb058a40bc9ef8f7502e63eec82281fd04820d64035400184de00340368e93005208a425784b5093e000407082d1131a0dcc4c782a3179a023c0288375069605740cb95fd005e212c2cd85830bce2254040406d82e209bc018806d0612008a036c26f0032006c124814d05a601dc1ad405d80a602540d54033850e00ec16f82bb246e1ffa018c011001a0eac13f807f20fe3a8c07c802900ba3f2c01980cd0062587a02ecea3002241fc07c8029001a0eac13f858100ba01b48fe80c7019a28f49fa89a080db017400880f91f820ffc15b405da0fe004475180f9005200341d5827f2c3e00c40668fc28063004475180f90032039c0b8817700da0d6a00cc01104fe01fc00c961f013a0d0c83f80311e523bb40d98f20806300c400c834320fe0274b0f8023001a09fc01985ed06120c2c08e84c104ad00ce03f8ca0806300641a1809d004641fc008800d075609fc184830b00de156c26088c7006216849da8eec8033017400c800d20fe12dc25a807b006601b602b8f7c80bb092416980770032003425b84b500672b6413483a7014a49947154019806601b403e801900da01f402b805d20fe01ec7be4057855605b4133805680f73a8c008800d075609fc03f887102ee033403d8fca80fb003425d803300ba0eac13f802306864a7c29c807c80db0174006806d09762c2a036c05d002200341d5807f00da0b8416984bb06b60e9c05285ed1b4d01b602e8011001a12ec036407b823a3bb2036c07f06b60e9c05285ed1e51017625e800c806700341d5827f0b26092c12484bb00460d0c03e8033097a2c2a019c4bd27ce29c408d4027802200341d5827f00fe0a2402e8085006612ec03d80270b26092c12482eb0046030c03e84bd1c61009e00680330976021402e82890c5a18cc0138135096601b2019c08500ba0a243168633001a00cc4398027026a5444041402790e6021402e800d075609fc011824d013a0d0c94f802720fe3df403e8177058e19840668fb48067017401984f30eb21d9c2c982490db20232042c05d006613cc31686310ece006c5de8085049202368d5802309c648ec4bb40858c6218b45de801b00ba00cc279828910e6021421c875900fe54dc068833d153d021600d86310c5a2ef402e803309e60a240068135096e023202ec289002200f603f8e0280670a243b08011001a01fc0198595007a587c439955300ba37e46e683bb02250176019859510e6587ca8882890c5a04d43198083001900ce14487590ece004403f80330db2396402e807b0196270483f8ea32e0a3eca041c4b700d901ee14486330ec21d9c6e68c591ac6465ca27806d86aa0d6c05f405d84fe020a019c2890c5a18c4008800d075601fc9fa859301a221cc33080330d0604ec3458579232e2c2c70140338cbe4fd403f804711fa00cc6fc404785c20d0a019c07f138241fc7518f7d2e0a16140d681771f8e3bb40da818e802300dc008800d00720ef424f80848023004439f8039006e0034050804703aa072c036807b095a55c402e83d1006501ee00680a1008e00dc03d8097011602a418380a70a6600ca050c011012e00dc05080a2814f12aca6280be814700e4006807f077a10741488295055a00cc36f89e72ae2061ca6281388143004401c8037001a01fc25283bd083a00ca03ed07f1d463df40158177059a03347e64011807202d41f68037001a0ef403e83a3002247743fa81c9056d004601c80b507da00dc060807d00ba0e8c0068097096a004204bc27f0072020e0268e9280f7003425280850a5a00ca026c07f00b2414c7dd81b320a1011e01c83bc80670a4414a82ad22be2622017c00d1d260eac13f807f20863efc82e858528a20dc200cc2d300ed00461d380a90bda0292006c0a1002200d401c800d0032074c017815f132e00b425189e7051900be008801903be074c017833b05a6092403b803704be0b8401a8039000e1b0c0068033008e01b402682870f862302026c01123f2073c51b848f0601011e03f90c3008e4f94a83870b014900ce01b80d5014e01ec35281e70166442a00cc011006e) (q (ReplayFast.packedGroup 6 0xc0008009005a0044007800d001600648cb80150fe200fc7a24015801a2764009c9cb005100460008003007a0174004803b00a6184400f91991012485a004c009001f00341108fee8013128c003c0651d5d000e25c80018002003c00984af00160054008968f000e00240014007801a017c003847503d2005a008c4af0016003402f80070022340c27784f3002e14cc01994791f2d005e081842b2055004e0078001001a009c00d80170026011cabd865b05ed005e02f80270036005c6068bf516f6045200bc05f005d004e006800100be3a4c00d8075002e598c1f4800705ce531404f85eb015a115c277802103e20acc01b8071015e016448f400f896a12c40068001000e007400786b505f60bdc00996a1042205942358661009a1b5c34a8475265e079c03586fe803b3a4c0eb8cbb1fdd004e2df96630d6a364c17b80430056188401285de801f013c17e4001801e12bc005800f002a000481740118016000c1e780130342447423990ca8003007400780011c66007c000837d0021007625a800f8096008c00e801b006238cc1bd803502d62bbc5fa8c0d045a012c35483e902d613c442588fb02aa20cc98a8895108e003c24e86671c0a301c3129337099a012201ac04b1c6600be749802f20a100c600f921709320114141401f806a015402c803d00a201ac48f801f00c23cb4033402f80620f1200ec023009600bc521801c8047008c2588072804712c40258147029a012c01180350d6a5c4402b83c700de0114a278357053601040318209040201b404389f5126a4e54081856723561f22039c04b029a00aa021c39504dd008e13780430045015e13780570045005e1628016802300441374007858a001a013c2c5004d01c6074826e80430b14010401f803e008a037c61d004501b6352826e80d721cc13740679b7609ba032c1cf04dd0186133826e80bf0b14838405d84de04c4011405b858a500a02cc6df04dd0156155802280a71b4c0114051aa26008a027c2c5299501361629412808f0b148b640458552008a020c2db004500f6124802280770a241374035848e008a00ac035000200ec00a961f007a01040548002808309bc260899706de273411991a32476500c948403d8002006c25b8003002612d429a8df3072e447201dc035067612dc0014035896a000413784af006a0b1419f8343033a0e6425b907100760f043518f9703ae340c33a870880770b148388f971a0619d41609054806b12d401182e104de00d4169824900ee000416f83ab096e38cc7498f7520a64154801804100b100d6257800105a6092403b8039096e38cc1ba8473247e037a014c04b005100ce1f48d8922a900c61f4805b26c60854102400d84de0004006402f860e00a61fb83e8803b012c7194015803a001c0d8847b08ee12cc00a401d8052001c0d88181027e11ec03380f900b2019423b847d0972128c087801d253e3294757909511aa15a42b586f51b66243c6e18c9a805312dc003c007000211ec23b8035096a12bc00590711c6a109c88e400788f600a4361800708ee11f425889f5001638bc017820b040609bc01580dd01261af2017c02f005212c411f85a4805f00a4258800b08ee11f44fa8e2f0d86001c011802f0056066c263402fa53e15a40a48477005211f44fa81370962002c71786c3000e16fc250847b004607440a7890f00563b441ce807900e100ae1f481d71a6e3fbc12d8d02805311ec02580270036083c838803508ee38d421380ac804f0fa4183907107ed00765cf8005875617dc01c907f000a28b4453847908e62514a94819b023e2f842d982f28033051401140158016109a001c4b50036002c001801500320004137823f223a4b1c1de82a105ae0a6401b837906921da450e95a280330fb405b95a0802b000c1de837d0036000413784b500230fa47199063059e0a4cb0094f10ba9000e000801b00720eec0a68011059e000c07c401181f2075c001c2711a1e4472000c4af005209bc001802700323dd47498015002209fc03f83ab0056481c0008031003a3c6c7758f1d1e3e0d041698583295216742f385ed06263c0c52387dc805709bc00c80110d86000478d8eeb1e3e160c0634027896a481c13784b70052000c00a80310036007412482d300ee0004008827f075638ac7498f1b1dd600ac78f8583005e52a200ec003000212dc00e835504de009c008803304aa09d440d884d240e0f92019c26f051e02f401e83e3009e138a00ac003096e00cc00d823f0d22164c1378027002209fc34f847508f2093400a800100620cf433f80c9240e0a1c527826509c6086c8e88e35092a0db2019c003008e00c2001c26f0022000a014c03308ee09bc0088028806712dc01893e7007609bc62c82df029e006c19e80332c2d00c6000826f002200c4788402b80fe3a4c78f8f1b1dd600ac2c38f1c805709bc13f80c7019a00ac1064003800614cc014401d803a014a021d51107f100a6001826f001a01fc905400384de00342578051009a07bc001826f008a01fc00e9207073e00a404c8f1d1cde38ac271817700ae3b9a014c0450006481c1cf801d060e09bc13f807f2c4220549008e930052010a028c26f096a0032021cfbf00864172026c26f001a011403f84af08ea11dc2339207073e0222025c00d04dd0116903804504de09fc749902f009a) (ReplayFast.packedGroup 2 0x10966000425b8003001a00140058001001e598c00881a9001200a45fd923b23465314034805b000d0046000800501ae2fec6524009800a07c45cf4005800212dc00084b300060034000800f001200e4002843500c627648d180128013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34722 : (runProg 6 (evenMask 217) (s34722,get4 s34722 0) p34722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h30 h32 h40 h82 h84 h86 h88 h96 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R (R Z7567 u30 30) u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),Z4577,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1944,(R Z5359 u86 86),Z1944,Z1944⟩,⟨Z2791,(R (R (R Z6507 u30 30) u40 40) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z233 65),Z3683,(R (R (R Z7716 u30 30) u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1148,(R Z4795 u86 86),Z1148,Z1148⟩,⟨(R u106 Z2180 106),Z5565,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2991 u42 42),(R (R (R Z6776 u68 68) u83 83) u116 116),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z3863,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1398,Z4953,Z1398,Z1398⟩,⟨Z2362,Z5795,Z2362,Z2362⟩,⟨Z3177,Z6945,Z3177,Z3177⟩⟩,⟨⟨(R u108 Z604 108),Z4144,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1771,(R Z5086 u86 86),Z1771,Z1771⟩,⟨(R u49 Z2542 49),Z6088,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7125 u30 30) u116 116),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R (R Z7617 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z760 15),Z4632,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1973 u104 104),(R Z5393 u86 86),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2826 63),Z6562,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z272,Z3739,Z7744,Z272⟩,⟨Z1242,Z4859,Z1242,Z1242⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5611,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3013,(R (R Z6831 u30 30) u68 68),Z3013,Z3013⟩⟩,⟨⟨Z471,Z3902,Z471,Z471⟩,⟨Z1480,Z4982,Z1480,Z1480⟩,⟨Z2383,Z5831,Z2383,Z2383⟩,⟨Z3212,(R Z6982 u30 30),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z656 79),(R Z4304 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1812,Z5128,Z1812,Z1812⟩,⟨(R u49 Z2609 49),(R (R Z6248 u83 83) u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3324,(R (R Z7154 u40 40) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3594,(R (R Z7649 u92 92) u116 116),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4712,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),Z5465,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6643 u40 40) u104 104) u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3771,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u15 Z305 15)⟩,⟨(R Z1286 u81 81),Z4894,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u108 Z2288 108),Z5651,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3068,(R (R (R Z6856 u40 40) u68 68) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z499,Z4020,Z499,Z499⟩,⟨(R (R Z1550 u86 86) u96 96),Z5018,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5871,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3229,Z7012,Z3229,Z3229⟩⟩,⟨⟨(R Z697 u30 30),Z4400,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1873,Z5162,Z1873,Z1873⟩,⟨Z2700,(R (R Z6323 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3375,(R (R Z7343 u30 30) u83 83),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3642,(R Z7687 u92 92),(R Z164 u20 20)⟩,⟨Z1049,Z4745,Z1049,Z1049⟩,⟨(R u106 Z2119 106),Z5519,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2947 113),(R (R Z6719 u68 68) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z3827,(R (R (R Z7827 u40 40) u104 104) u116 116),Z353⟩,⟨(R u82 Z1332 82),Z4917,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2329,Z5759,Z2329,Z2329⟩,⟨(R u63 Z3127 63),Z6891,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4084,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5048,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6008 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z718,Z4456,Z718,Z718⟩,⟨Z1913,Z5192,Z1913,Z1913⟩,⟨Z2753,(R Z6456 u92 92),Z2753,Z2753⟩,⟨Z3434,(R (R Z7392 u83 83) u116 116),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R Z7576 u92 92),(R u1 Z7 1)⟩,⟨(R u79 Z747 79),Z4585,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1950 u40 40),(R Z5378 u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2801 u86 86),(R Z6520 u30 30),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z244,Z3699,(R (R Z7727 u30 30) u116 116),Z244⟩,⟨(R u88 Z1159 88),Z4803,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2212 u44 44),Z5576,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u106 Z2997 106),(R Z6808 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z437 65),Z3873,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1406 32),Z4964,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2369 u42 42),Z5807,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3191,Z6965,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z621 15),Z4168,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1782,Z5098,Z1782,Z1782⟩,⟨(R u49 Z2547 49),(R Z6108 u83 83),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),Z7129,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R (R Z7633 u30 30) u92 92),(R u1 Z36 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4640,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1977,(R Z5411 u86 86),Z1977,Z1977⟩,⟨(R u127 Z2840 127),(R (R Z6575 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z284,Z3747,(R (R (R Z7751 u40 40) u104 104) u116 116),Z284⟩,⟨Z1262,Z4865,Z1262,Z1262⟩,⟨(R u108 Z2275 108),Z5616,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3025 63),(R (R (R Z6836 u30 30) u68 68) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3942,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1491,Z4988,Z1491,Z1491⟩,⟨(R u106 Z2387 106),Z5835,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3216,(R Z6990 u30 30),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z660 79),Z4336,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,Z5148,Z1817,Z1817⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R (R Z6266 u40 40) u83 83) u104 104),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3328,(R Z7160 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z7663 u92 92),(R u1 Z104 1)⟩,⟨(R u84 (R u82 Z905 82) 84),Z4720,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z2095,Z5473,Z2095,Z2095⟩,⟨(R u88 Z2900 88),(R (R Z6650 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z318 15),Z3794,(R Z7791 u116 116),(R u15 Z318 15)⟩,⟨Z1292,Z4899,Z1292,Z1292⟩,⟨Z2301,Z5668,Z2301,Z2301⟩,⟨Z3089,(R (R (R Z6865 u40 40) u68 68) u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u106 Z503 106),Z4036,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5023,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5960 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z705,Z4408,Z705,Z705⟩,⟨Z1885,Z5170,Z1885,Z1885⟩,⟨(R u49 Z2713 49),Z6348,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3392,(R (R (R Z7350 u30 30) u83 83) u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z194,Z3651,(R (R Z7694 u30 30) u116 116),Z194⟩,⟨(R (R Z1070 u81 81) u86 86),Z4749,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5546,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2956 113),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3831,(R (R (R Z7831 u40 40) u104 104) u116 116),(R Z375 u40 40)⟩,⟨Z1343,(R Z4937 u86 86),Z1343,Z1343⟩,⟨Z2342,Z5776,Z2342,Z2342⟩,⟨(R u63 Z3138 63),(R Z6917 u83 83),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4104,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1724,Z5052,Z1724,Z1724⟩,⟨(R u113 Z2525 113),(R Z6028 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),(R (R Z7075 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z722,Z4476,Z722,Z722⟩,⟨Z1922,(R Z5331 u86 86),Z1922,Z1922⟩,⟨Z2761,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2761,Z2761⟩,⟨Z3452,(R Z7412 u30 30),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,Z7588,(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z4600,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1959,(R Z5382 u86 86),Z1959,Z1959⟩,⟨(R Z2805 u86 86),(R Z6532 u30 30),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z255,Z3706,(R (R Z7731 u30 30) u116 116),Z255⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4822,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 Z2219 108),Z5582,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u106 Z3003 106),(R (R (R Z6818 u30 30) u68 68) u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z449 65),Z3879,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1418 u20 20),Z4971,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u106 Z2375 106),Z5811,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3200 u30 30),(R (R Z6971 u30 30) u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z632 15),Z4176,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1797,Z5111,Z1797,Z1797⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6132,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3296 127),Z7135,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R (R Z7637 u30 30) u92 92),(R u1 Z42 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4680,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1999 u40 40),(R Z5415 u86 86),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2850 127),Z6608,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3760,Z7764,(R Z294 u86 86)⟩,⟨Z1268,Z4871,Z1268,Z1268⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5624,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3049 127),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z488,Z3976,Z488,Z488⟩,⟨Z1497,Z4993,Z1497,Z1497⟩,⟨(R u106 Z2391 106),Z5858,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3221,(R (R Z6994 u40 40) u104 104),Z3221,Z3221⟩⟩,⟨⟨Z678,Z4360,Z678,Z678⟩,⟨Z1828,Z5153,Z1828,Z1828⟩,⟨Z2659,(R Z6280 u83 83),Z2659,Z2659⟩,⟨Z3341,(R (R Z7295 u83 83) u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z146,Z3619,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z146⟩,⟨(R Z940 u20 20),Z4733,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2105 u42 42),Z5486,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2921 49),Z6668,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3800,(R (R Z7801 u40 40) u104 104),(R u79 Z334 79)⟩,⟨(R (R Z1314 u18 18) u30 30),Z4903,(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2314,Z5683,Z2314,Z2314⟩,⟨(R Z3096 u44 44),(R Z6870 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,⟨(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),Z5027,(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32)⟩,⟨(R Z2477 u44 44),(R (R Z5982 u68 68) u92 92),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3244 63),(R Z7024 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z709,Z4416,Z709,Z709⟩,⟨Z1896,Z5184,Z1896,Z1896⟩,⟨(R u113 Z2732 113),Z6412,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3399,(R (R Z7359 u83 83) u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3661,(R (R (R Z7698 u30 30) u40 40) u104 104),(R u1 Z206 1)⟩,⟨(R Z1075 u81 81),Z4763,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u106 Z2171 106),Z5550,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2966,(R Z6730 u68 68),Z2966,Z2966⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3847,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1366 u31 31),(R Z4943 u86 86),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2347,Z5783,Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z565,Z4112,Z565,Z565⟩,⟨(R Z1736 u42 42),Z5056,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2530 113),(R Z6056 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),Z7105,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4500,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1930,(R Z5337 u86 86),Z1930,Z1930⟩,⟨Z2773,(R (R Z6482 u92 92) u116 116),Z2773,Z2773⟩,⟨Z3458,(R Z7434 u30 30),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,(R (R Z7612 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z4616,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1969,(R Z5387 u86 86),Z1969,Z1969⟩,⟨(R u63 Z2814 63),(R (R Z6544 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z263,Z3722,Z7735,Z263⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4834,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2235,Z5588,Z2235,Z2235⟩,⟨(R u106 Z3007 106),(R (R Z6827 u68 68) u92 92),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨(R (R Z1470 u30 30) u31 31),Z4976,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u106 Z2379 106),Z5816,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3208,(R Z6978 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z645 79),(R Z4256 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,Z5119,Z1808,Z1808⟩,⟨(R u49 Z2595 49),Z6148,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3318,(R (R Z7145 u40 40) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3585,(R (R Z7642 u30 30) u92 92),(R u65 Z68 65)⟩,⟨(R u79 Z789 79),Z4696,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2016,Z5427,Z2016,Z2016⟩,⟨Z2860,(R (R Z6632 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R Z298 u86 86),Z3764,Z7772,(R Z298 u86 86)⟩,⟨Z1280,Z4878,Z1280,Z1280⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5647,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3057 127),(R Z6848 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4000,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1536,Z5013,Z1536,Z1536⟩,⟨Z2398,Z5867,Z2398,Z2398⟩,⟨Z3225,Z7000,Z3225,Z3225⟩⟩,⟨⟨Z693,Z4383,Z693,Z693⟩,⟨(R (R Z1843 u40 40) u44 44),Z5157,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2670 u20 20),(R Z6308 u30 30),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3355,(R (R Z7334 u83 83) u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z156,Z3635,(R (R Z7682 u92 92) u116 116),Z156⟩,⟨Z1032,Z4739,Z1032,Z1032⟩,⟨(R u106 Z2112 106),Z5511,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2932 49),Z6712,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3817,(R (R Z7819 u40 40) u104 104),(R u79 Z343 79)⟩,⟨(R u82 Z1322 82),Z4908,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2319,Z5755,Z2319,Z2319⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6882 u68 68) u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z524 15),Z4064,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5035,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2504 u104 104),(R Z5992 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3250 127),Z7033,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z714,Z4436,Z714,Z714⟩,⟨Z1901,Z5188,Z1901,Z1901⟩,⟨(R u113 Z2743 113),Z6436,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3418,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3672,(R Z7710 u30 30),(R u65 Z225 65)⟩,⟨(R (R Z1099 u18 18) u24 24),Z4767,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5557,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z2987,(R (R (R Z6741 u40 40) u68 68) u104 104),Z2987,Z2987⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨(R Z1390 u92 92),(R Z4948 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2352,Z5787,Z2352,Z2352⟩,⟨(R u127 Z3164 127),(R Z6930 u83 83),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4132,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u106 Z1755 106),(R Z5079 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2535 113),Z6064,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R Z7116 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4560,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1934,(R Z5348 u86 86),Z1934,Z1934⟩,⟨Z2781,(R Z6492 u92 92),Z2781,Z2781⟩,⟨Z3464,(R (R Z7454 u40 40) u104 104),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),Z4579,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1945 u40 40),(R Z5373 u86 86),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2793,(R (R (R Z6508 u30 30) u40 40) u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z237 65),Z3684,(R (R (R Z7717 u30 30) u40 40) u104 104),(R u65 Z237 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4796 u86 86),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u106 Z2182 106),Z5573,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2992,(R (R Z6781 u68 68) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z424 1),Z3864,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1400 32),Z4956,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2363,Z5802,Z2363,Z2363⟩,⟨Z3182,(R Z6959 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4152,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1772,(R Z5087 u86 86),Z1772,Z1772⟩,⟨(R u49 Z2543 49),Z6094,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),(R Z7126 u30 30),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R Z7620 u116 116),(R u65 Z32 65)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4633,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1974 u104 104),(R Z5395 u86 86),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2829,Z6564,Z2829,Z2829⟩⟩,⟨⟨Z275,Z3742,Z7746,Z275⟩,⟨Z1254,Z4860,Z1254,Z1254⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5613,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3018,(R (R (R (R Z6832 u30 30) u40 40) u68 68) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z480,Z3918,Z480,Z480⟩,⟨Z1481,Z4983,Z1481,Z1481⟩,⟨Z2384,Z5832,Z2384,Z2384⟩,⟨Z3213,(R (R (R Z6985 u30 30) u40 40) u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z657 79),Z4316,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1813,Z5129,Z1813,Z1813⟩,⟨(R u49 Z2610 49),(R Z6256 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R Z7650 u92 92),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4716,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),Z5469,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6644 u40 40) u104 104) u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3773,(R (R Z7780 u40 40) u104 104),(R u15 Z308 15)⟩,⟨(R Z1287 u81 81),Z4895,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2293 108),Z5652,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3071,(R Z6859 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z500 106),Z4028,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5019,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5872,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),(R Z7013 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z702,Z4404,Z702,Z702⟩,⟨Z1874,Z5163,Z1874,Z1874⟩,⟨(R u49 Z2701 49),Z6328,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3376,(R (R (R (R Z7346 u30 30) u40 40) u83 83) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3644,(R Z7688 u30 30),(R Z165 u20 20)⟩,⟨Z1063,Z4746,Z1063,Z1063⟩,⟨Z2121,Z5530,Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R (R Z6720 u30 30) u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z354,Z3828,(R (R Z7828 u40 40) u104 104),Z354⟩,⟨(R u82 Z1334 82),Z4918,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2330,Z5760,Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R (R Z6894 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4088,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5049,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),(R Z6016 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),(R (R Z7065 u83 83) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z719,Z4460,Z719,Z719⟩,⟨Z1918,(R Z5323 u86 86),Z1918,Z1918⟩,⟨Z2755,(R Z6464 u92 92),Z2755,Z2755⟩,⟨Z3437,(R Z7394 u83 83),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R (R (R Z7581 u30 30) u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),Z4587,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1956,(R Z5379 u86 86),Z1956,Z1956⟩,⟨(R Z2802 u86 86),(R (R Z6522 u30 30) u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z247,Z3701,(R Z7728 u30 30),Z247⟩,⟨(R u88 Z1165 88),Z4813,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2214 u44 44),Z5577,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2998,(R Z6809 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1407 32),Z4966,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2370 u42 42),Z5808,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3194,Z6967,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),Z4172,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1788,Z5105,Z1788,Z1788⟩,⟨(R u49 Z2549 49),(R Z6122 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,(R (R Z7634 u30 30) u92 92),(R u1 Z37 1)⟩,⟨(R u15 Z765 15),Z4644,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1993,(R Z5412 u86 86),Z1993,Z1993⟩,⟨(R u127 Z2846 127),Z6596,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z286,Z3756,(R (R Z7752 u40 40) u104 104),Z286⟩,⟨Z1264,Z4866,Z1264,Z1264⟩,⟨(R u108 Z2276 108),Z5620,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u63 Z3031 63),(R (R Z6837 u30 30) u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z484 u42 42),Z3954,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1494,Z4989,Z1494,Z1494⟩,⟨Z2388,Z5837,Z2388,Z2388⟩,⟨Z3217,(R Z6991 u30 30),Z3217,Z3217⟩⟩,⟨⟨Z669,Z4340,Z669,Z669⟩,⟨Z1818,Z5149,Z1818,Z1818⟩,⟨Z2652,(R (R (R Z6267 u40 40) u83 83) u104 104),Z2652,Z2652⟩,⟨Z3331,(R Z7167 u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R Z7665 u92 92),(R u65 Z127 65)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4724,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2096,Z5476,Z2096,Z2096⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6651 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3795,Z7792,(R u15 Z320 15)⟩,⟨Z1298,Z4900,Z1298,Z1298⟩,⟨Z2302,Z5670,Z2302,Z2302⟩,⟨(R Z3092 u44 44),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u106 Z504 106),Z4040,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),Z5024,(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5968 u68 68) u83 83),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,Z4412,Z706,Z706⟩,⟨Z1892,Z5178,Z1892,Z1892⟩,⟨(R u49 Z2719 49),(R Z6404 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3393,(R (R Z7351 u30 30) u83 83),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3652,(R Z7695 u30 30),(R u1 Z199 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4750,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5547,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2958 113),(R Z6727 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3832,(R (R Z7832 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1349,(R Z4938 u86 86),Z1349,Z1349⟩,⟨Z2343,Z5778,Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R (R Z6920 u83 83) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4105,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1733 u42 42),Z5053,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2526 113),(R Z6040 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z723,Z4484,Z723,Z723⟩,⟨Z1923,(R Z5332 u86 86),Z1923,Z1923⟩,⟨Z2767,(R Z6470 u92 92),Z2767,Z2767⟩,⟨Z3454,(R (R Z7423 u30 30) u92 92),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R (R Z7590 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),Z4604,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1960,(R Z5384 u86 86),Z1960,Z1960⟩,⟨Z2806,Z6540,Z2806,Z2806⟩⟩,⟨⟨Z259,Z3716,(R Z7732 u30 30),Z259⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4823,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 Z2223 108),Z5583,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3004,(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z4973,Z1447,Z1447⟩,⟨Z2376,Z5812,Z2376,Z2376⟩,⟨(R Z3201 u30 30),(R Z6972 u92 92),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z633 15),Z4180,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1798,Z5113,Z1798,Z1798⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6140,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3298 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R (R Z7639 u30 30) u92 92),(R u1 Z44 1)⟩,⟨(R u79 Z785 79),Z4684,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2001 u40 40),(R Z5416 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2852 127),Z6624,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z295,Z3761,(R Z7766 u116 116),Z295⟩,⟨Z1273,Z4872,Z1273,Z1273⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5628,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3050 127),(R Z6842 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3980,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1499,Z4998,Z1499,Z1499⟩,⟨(R u106 Z2392 106),Z5863,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3222,Z6997,Z3222,Z3222⟩⟩,⟨⟨Z682,Z4364,Z682,Z682⟩,⟨Z1834,Z5154,Z1834,Z1834⟩,⟨Z2664,(R Z6288 u83 83),Z2664,Z2664⟩,⟨Z3351,(R (R Z7296 u30 30) u83 83),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z150,Z3620,(R (R (R Z7671 u40 40) u92 92) u104 104),Z150⟩,⟨(R Z941 u20 20),(R Z4735 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2107 u42 42),Z5495,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2926 49),Z6672,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3810,(R (R Z7802 u40 40) u104 104),(R u79 Z335 79)⟩,⟨(R u82 Z1319 82),(R Z4905 u86 86),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2315,Z5700,Z2315,Z2315⟩,⟨(R Z3097 u44 44),(R (R Z6871 u68 68) u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),Z4052,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5028,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R Z2478 u40 40),(R (R Z5984 u68 68) u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7026,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z711,Z4420,Z711,Z711⟩,⟨Z1897,Z5185,Z1897,Z1897⟩,⟨(R u113 Z2733 113),Z6420,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3412,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3663,(R (R Z7702 u30 30) u116 116),(R u1 Z211 1)⟩,⟨Z1086,Z4764,Z1086,Z1086⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5554,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2976,(R (R Z6736 u68 68) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u88 Z382 88),Z3848,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1383,(R Z4944 u86 86),Z1383,Z1383⟩,⟨Z2348,Z5784,Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z6926 u83 83),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,Z4116,Z567,Z567⟩,⟨(R Z1737 u42 42),(R Z5074 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2531 113),(R Z6058 u30 30),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R (R Z7107 u30 30) u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z730 15),Z4504,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1931,(R Z5338 u86 86),Z1931,Z1931⟩,⟨Z2774,(R Z6486 u92 92),Z2774,Z2774⟩,⟨Z3460,(R (R (R Z7437 u30 30) u40 40) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R (R Z7614 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z4617,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1970,(R Z5388 u86 86),Z1970,Z1970⟩,⟨(R u63 Z2815 63),Z6548,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z267,Z3724,Z7737,Z267⟩,⟨Z1235,Z4836,Z1235,Z1235⟩,⟨Z2241,Z5593,Z2241,Z2241⟩,⟨(R u106 Z3008 106),(R (R Z6828 u68 68) u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z460,Z3885,Z460,Z460⟩,⟨(R (R Z1471 u30 30) u31 31),Z4977,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u106 Z2380 106),Z5824,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3209,(R (R Z6979 u92 92) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z646 79),(R Z4276 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,Z5123,Z1809,Z1809⟩,⟨(R u49 Z2597 49),Z6156,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3319,Z7148,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3589,(R Z7644 u92 92),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z791 79),Z4700,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2022,Z5429,Z2022,Z2022⟩,⟨Z2870,(R (R Z6639 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R Z299 u86 86),Z3765,(R Z7773 u116 116),(R Z299 u86 86)⟩,⟨(R Z1282 u81 81),Z4879,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u108 Z2285 108),Z5648,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3061 127),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z496,Z4004,Z496,Z496⟩,⟨Z1545,Z5015,Z1545,Z1545⟩,⟨Z2401,Z5868,Z2401,Z2401⟩,⟨Z3226,(R (R Z7002 u40 40) u104 104),Z3226,Z3226⟩⟩,⟨⟨(R Z694 u30 30),Z4384,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u108 Z1846 108),Z5159,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2671 u20 20),Z6312,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3357,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,Z3637,(R Z7683 u92 92),Z159⟩,⟨Z1039,Z4741,Z1039,Z1039⟩,⟨(R u106 Z2113 106),Z5512,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2940 113),(R Z6713 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3820,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u79 Z344 79)⟩,⟨(R u82 Z1323 82),Z4911,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2321,Z5756,Z2321,Z2321⟩,⟨Z3124,(R Z6885 u83 83),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4068,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5044,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),(R Z5996 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),(R Z7034 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z715,Z4440,Z715,Z715⟩,⟨Z1905,Z5189,Z1905,Z1905⟩,⟨(R u113 Z2744 113),Z6444,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3420,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3677,(R (R (R Z7712 u30 30) u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4786 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5558,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z2988 u42 42),(R Z6744 u68 68),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z4949 u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2356,Z5788,Z2356,Z2356⟩,⟨(R u127 Z3165 127),(R Z6931 u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4136,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1761,(R Z5082 u86 86),Z1761,Z1761⟩,⟨(R u113 Z2537 113),(R (R Z6074 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7118 u30 30),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4568,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1941,(R Z5350 u86 86),Z1941,Z1941⟩,⟨Z2782,(R Z6494 u30 30),Z2782,Z2782⟩,⟨Z3465,(R (R Z7461 u40 40) u104 104),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R Z7572 u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),Z4580,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1946 u40 40),(R Z5374 u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2796,(R Z6510 u30 30),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z238 65),Z3686,(R Z7719 u30 30),(R u65 Z238 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z4797 u86 86),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u106 Z2187 106),Z5574,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z2994 106),(R (R Z6782 u30 30) u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1401 32),Z4957,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2364,Z5803,Z2364,Z2364⟩,⟨Z3185,(R Z6960 u30 30),Z3185,Z3185⟩⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,⟨Z1773,Z5092,Z1773,Z1773⟩,⟨(R u49 Z2544 49),Z6096,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7127 u30 30),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3555,(R Z7627 u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z762 15),Z4635,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1975,(R Z5405 u86 86),Z1975,Z1975⟩,⟨(R u127 Z2834 127),Z6566,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z277,Z3745,(R (R Z7748 u40 40) u104 104),Z277⟩,⟨Z1259,Z4863,Z1259,Z1259⟩,⟨(R u108 Z2273 108),Z5614,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3019 63),(R (R Z6833 u30 30) u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3922,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1482,Z4986,Z1482,Z1482⟩,⟨(R u106 Z2385 106),Z5833,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3214,(R Z6986 u30 30),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z658 79),Z4320,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1814,Z5134,Z1814,Z1814⟩,⟨(R u113 Z2632 113),(R Z6260 u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3326,(R (R Z7156 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R (R (R Z7653 u40 40) u92 92) u104 104),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4717,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z5471,Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6647 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,(R (R Z7781 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1288,Z4897,Z1288,Z1288⟩,⟨Z2295,Z5663,Z2295,Z2295⟩,⟨Z3082,(R (R Z6860 u68 68) u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u106 Z501 106),Z4032,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5020,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5956 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),Z7014,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z703,Z4405,Z703,Z703⟩,⟨Z1879,Z5164,Z1879,Z1879⟩,⟨(R u49 Z2706 49),Z6336,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3378,(R (R Z7347 u30 30) u83 83),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3647,(R (R (R Z7690 u30 30) u40 40) u104 104),(R Z166 u20 20)⟩,⟨Z1064,Z4747,Z1064,Z1064⟩,⟨Z2135,Z5542,Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R Z6721 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z364,Z3829,(R (R Z7829 u40 40) u104 104),Z364⟩,⟨(R Z1337 u92 92),Z4919,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2338,Z5764,Z2338,Z2338⟩,⟨(R u63 Z3136 63),(R Z6898 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4092,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5050,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6024 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R Z7070 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z720,Z4464,Z720,Z720⟩,⟨Z1919,(R Z5327 u86 86),Z1919,Z1919⟩,⟨Z2756,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2756,Z2756⟩,⟨Z3445,(R (R Z7395 u83 83) u116 116),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R Z7584 u30 30),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),Z4588,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1957,(R Z5380 u86 86),Z1957,Z1957⟩,⟨(R Z2803 u86 86),(R Z6526 u30 30),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z249,Z3703,(R Z7729 u30 30),Z249⟩,⟨Z1171,Z4816,Z1171,Z1171⟩,⟨Z2215,Z5579,Z2215,Z2215⟩,⟨(R u106 Z3001 106),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z4969,Z1410,Z1410⟩,⟨(R Z2373 u42 42),Z5809,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3198,(R Z6968 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z630 15),Z4173,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1789,Z5106,Z1789,Z1789⟩,⟨(R u113 Z2572 113),(R Z6126 u30 30),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3293 127),Z7131,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R (R Z7635 u30 30) u92 92),(R u1 Z39 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4648,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1996,(R Z5413 u86 86),Z1996,Z1996⟩,⟨(R u127 Z2847 127),(R (R Z6603 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z288,Z3758,(R (R Z7753 u40 40) u104 104),Z288⟩,⟨Z1265,Z4867,Z1265,Z1265⟩,⟨(R u108 Z2277 108),Z5621,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u63 Z3037 63),(R (R Z6838 u30 30) u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z485 u42 42),Z3958,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1495,Z4990,Z1495,Z1495⟩,⟨Z2389,Z5855,Z2389,Z2389⟩,⟨Z3218,Z6992,Z3218,Z3218⟩⟩,⟨⟨Z671,Z4352,Z671,Z671⟩,⟨Z1821,Z5151,Z1821,Z1821⟩,⟨Z2653,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2653,Z2653⟩,⟨Z3333,Z7168,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u65 Z129 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4728,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z2102,Z5477,Z2102,Z2102⟩,⟨Z2912,(R (R Z6652 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z3797,(R (R Z7799 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1304,Z4901,Z1304,Z1304⟩,⟨Z2312,Z5675,Z2312,Z2312⟩,⟨(R Z3094 u44 44),(R (R (R Z6867 u40 40) u68 68) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u106 Z505 106),Z4044,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),Z5025,(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32)⟩,⟨Z2454,(R Z5978 u68 68),Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z707,Z4413,Z707,Z707⟩,⟨Z1893,Z5179,Z1893,Z1893⟩,⟨(R u113 Z2727 113),(R Z6408 u30 30),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3395,(R (R Z7352 u30 30) u83 83),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3658,(R Z7696 u30 30),(R u1 Z200 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4758,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5548,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2961,(R (R Z6728 u68 68) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3842,Z7838,(R (R Z377 u24 24) u40 40)⟩,⟨Z1356,(R Z4939 u86 86),Z1356,Z1356⟩,⟨Z2344,Z5779,Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R (R Z6921 u30 30) u83 83),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4107,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1734 u42 42),Z5054,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2527 113),Z6052,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),Z7103,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4492,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1924,(R Z5334 u86 86),Z1924,Z1924⟩,⟨Z2768,(R Z6472 u92 92),Z2768,Z2768⟩,⟨Z3455,(R Z7424 u92 92),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z7594 u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z4608,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1967,(R Z5385 u86 86),Z1967,Z1967⟩,⟨(R u63 Z2808 63),(R (R Z6542 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z261,Z3719,Z7733,Z261⟩,⟨(R u88 Z1218 88),Z4824,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 Z2224 108),Z5584,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u106 Z3005 106),(R (R Z6823 u68 68) u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1465,Z4974,Z1465,Z1465⟩,⟨Z2377,Z5813,Z2377,Z2377⟩,⟨(R Z3202 u30 30),(R Z6973 u92 92),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),Z4184,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1799,Z5117,Z1799,Z1799⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6143 u40 40) u104 104),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R Z3316 u96 96),Z7139,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R (R (R Z7640 u30 30) u92 92) u116 116),(R u65 Z66 65)⟩,⟨(R u79 Z786 79),Z4688,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2002 u40 40),(R Z5417 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2855,Z6628,Z2855,Z2855⟩⟩,⟨⟨(R Z296 u86 86),Z3762,(R Z7767 u116 116),(R Z296 u86 86)⟩,⟨Z1274,Z4874,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5630,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3051 127),(R Z6844 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z491,Z3992,Z491,Z491⟩,⟨Z1532,Z4999,Z1532,Z1532⟩,⟨(R u106 Z2393 106),Z5864,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3223,(R Z6998 u116 116),Z3223,Z3223⟩⟩,⟨⟨Z689,Z4368,Z689,Z689⟩,⟨(R (R Z1839 u40 40) u44 44),Z5155,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2668,(R Z6292 u83 83),Z2668,Z2668⟩,⟨Z3352,(R (R Z7321 u30 30) u83 83),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z152,Z3632,(R (R (R Z7672 u40 40) u92 92) u104 104),Z152⟩,⟨Z1023,Z4737,Z1023,Z1023⟩,⟨(R Z2108 u42 42),Z5503,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2929 49),Z6700,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3813,Z7813,(R u79 Z340 79)⟩,⟨Z1320,Z4906,Z1320,Z1320⟩,⟨Z2317,Z5702,Z2317,Z2317⟩,⟨(R u108 Z3100 108),(R (R Z6878 u68 68) u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4057 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1659,Z5033,Z1659,Z1659⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z5986 u30 30) u68 68),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),(R Z7031 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z712,Z4424,Z712,Z712⟩,⟨Z1899,Z5186,Z1899,Z1899⟩,⟨(R u113 Z2738 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3413,(R (R (R Z7370 u40 40) u83 83) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3665,(R Z7704 u30 30),(R u1 Z213 1)⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),Z4765,(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5555,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z2978,(R Z6738 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u88 Z393 88),Z3854,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z4946 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2350,Z5785,Z2350,Z2350⟩,⟨(R u127 Z3162 127),(R Z6928 u83 83),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z573,Z4117,Z573,Z573⟩,⟨(R u106 Z1749 106),(R Z5075 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2532 113),(R Z6060 u30 30),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4508,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1932,(R Z5342 u86 86),Z1932,Z1932⟩,⟨Z2776,(R Z6488 u92 92),Z2776,Z2776⟩,⟨Z3462,(R Z7443 u30 30),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3533,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u65 Z27 65)⟩,⟨Z758,Z4620,Z758,Z758⟩,⟨(R Z1971 u104 104),(R Z5389 u86 86),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2820 63),Z6556,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z269,Z3733,(R (R Z7741 u40 40) u104 104),Z269⟩,⟨Z1236,Z4839,Z1236,Z1236⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5594,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3009,(R (R Z6829 u30 30) u68 68),Z3009,Z3009⟩⟩,⟨⟨Z462,Z3886,Z462,Z462⟩,⟨Z1478,Z4978,Z1478,Z1478⟩,⟨(R u106 Z2381 106),Z5828,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3210,(R Z6980 u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z647 79),(R Z4284 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1810,Z5124,Z1810,Z1810⟩,⟨(R u49 Z2598 49),Z6164,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,Z7150,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3591,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z793 79),Z4704,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2024 u104 104),Z5441,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2880 u40 40),(R (R Z6640 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z300,Z3767,(R (R Z7776 u40 40) u104 104),Z300⟩,⟨(R Z1283 u81 81),Z4881,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u108 Z2286 108),Z5649,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3062 127),(R Z6850 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z497,Z4012,Z497,Z497⟩,⟨(R (R Z1547 u86 86) u96 96),Z5016,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5869,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3227,(R Z7006 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R Z695 u30 30),Z4388,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5160,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R Z2672 u20 20),Z6316,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3359,(R (R Z7339 u83 83) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3639,(R (R Z7685 u92 92) u116 116),(R Z162 u20 20)⟩,⟨Z1046,Z4742,Z1046,Z1046⟩,⟨(R u106 Z2115 106),Z5517,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2943 113),(R (R Z6715 u68 68) u83 83),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3823,(R (R Z7821 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1324,Z4912,Z1324,Z1324⟩,⟨Z2326,Z5757,Z2326,Z2326⟩,⟨(R u63 Z3125 63),(R Z6889 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4072,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5045,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),(R Z7035 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z716,Z4448,Z716,Z716⟩,⟨Z1906,Z5190,Z1906,Z1906⟩,⟨(R u113 Z2745 113),Z6448,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3432,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3680,(R (R (R Z7714 u30 30) u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R Z4789 u86 86),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5562,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z2989 u42 42),(R (R Z6745 u68 68) u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 Z1395 32),(R Z4950 u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2357,Z5791,Z2357,Z2357⟩,⟨(R u127 Z3166 127),Z6933,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4137,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1765,(R Z5083 u86 86),Z1765,Z1765⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6075 u40 40) u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7121 u30 30) u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4572,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1942,(R Z5351 u86 86),Z1942,Z1942⟩,⟨Z2787,(R Z6504 u30 30),Z2787,Z2787⟩,⟨Z3467,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R (R Z7575 u92 92) u116 116),(R u1 Z6 1)⟩,⟨(R u79 Z746 79),Z4584,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1948 u40 40),(R Z5376 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2800,(R Z6512 u30 30),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z239 65),Z3697,(R Z7722 u30 30),(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),(R Z4798 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2189,Z5575,Z2189,Z2189⟩,⟨Z2995,(R (R (R Z6786 u40 40) u68 68) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,Z4962,Z1404,Z1404⟩,⟨Z2368,Z5805,Z2368,Z2368⟩,⟨Z3188,Z6961,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z619 15),Z4160,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1774,Z5093,Z1774,Z1774⟩,⟨(R u49 Z2546 49),Z6100,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7128,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3559,(R Z7630 u116 116),Z35⟩,⟨(R u15 Z763 15),Z4636,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1976 u104 104),(R Z5408 u86 86),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2837 127),Z6568,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z282,Z3746,(R (R Z7750 u40 40) u104 104),Z282⟩,⟨Z1260,Z4864,Z1260,Z1260⟩,⟨(R u108 Z2274 108),Z5615,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3024 63),(R (R Z6835 u30 30) u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3934,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1490,Z4987,Z1490,Z1490⟩,⟨(R u106 Z2386 106),Z5834,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3215,(R (R Z6989 u30 30) u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z659 79),Z4332,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1815,Z5136,Z1815,Z1815⟩,⟨(R u113 Z2634 113),(R Z6264 u83 83),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3327,(R (R Z7157 u40 40) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R (R (R Z7660 u40 40) u92 92) u104 104),(R u1 Z101 1)⟩,⟨(R u84 (R u82 Z904 82) 84),Z4719,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z2083,Z5472,Z2083,Z2083⟩,⟨(R u88 Z2889 88),(R (R Z6648 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z315 15),Z3793,(R Z7784 u116 116),(R u15 Z315 15)⟩,⟨Z1291,Z4898,Z1291,Z1291⟩,⟨Z2300,Z5667,Z2300,Z2300⟩,⟨Z3086,(R (R (R Z6863 u40 40) u68 68) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z502,Z4033,Z502,Z502⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5021,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5958 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z704,Z4407,Z704,Z704⟩,⟨Z1880,Z5168,Z1880,Z1880⟩,⟨(R u49 Z2707 49),Z6344,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3380,(R (R Z7349 u30 30) u83 83),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3649,(R Z7691 u30 30),(R Z167 u20 20)⟩,⟨Z1065,Z4748,Z1065,Z1065⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5543,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2955 113),(R Z6722 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3830,(R (R (R Z7830 u40 40) u104 104) u116 116),(R Z374 u24 24)⟩,⟨Z1341,Z4920,Z1341,Z1341⟩,⟨Z2339,Z5767,Z2339,Z2339⟩,⟨(R u63 Z3137 63),Z6899,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4100,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,Z5051,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z6026 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),(R Z7071 u30 30),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z721,Z4468,Z721,Z721⟩,⟨Z1920,(R Z5330 u86 86),Z1920,Z1920⟩,⟨Z2757,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2757,Z2757⟩,⟨Z3451,(R (R Z7396 u83 83) u116 116),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R Z7586 u30 30),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),Z4592,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1958,(R Z5381 u86 86),Z1958,Z1958⟩,⟨(R Z2804 u86 86),(R Z6528 u30 30),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z250,Z3704,(R (R Z7730 u30 30) u116 116),Z250⟩,⟨(R Z1181 u83 83),Z4817,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u108 Z2217 108),Z5581,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3002,(R (R Z6815 u68 68) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1413 32),Z4970,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2374 u42 42),Z5810,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R Z3199 u30 30),Z6969,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z631 15),Z4175,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1796,Z5110,Z1796,Z1796⟩,⟨(R u113 Z2573 113),(R Z6128 u30 30),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3295 127),(R Z7134 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R (R (R (R Z7636 u30 30) u40 40) u92 92) u104 104),(R u1 Z40 1)⟩,⟨(R u15 Z767 15),Z4676,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1998 u40 40),(R Z5414 u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z6604 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z291,Z3759,(R Z7763 u116 116),Z291⟩,⟨Z1267,Z4870,Z1267,Z1267⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5623,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3045 127),(R Z6839 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z486,Z3966,Z486,Z486⟩,⟨Z1496,Z4992,Z1496,Z1496⟩,⟨Z2390,Z5857,Z2390,Z2390⟩,⟨Z3220,Z6993,Z3220,Z3220⟩⟩,⟨⟨Z676,Z4356,Z676,Z676⟩,⟨Z1822,Z5152,Z1822,Z1822⟩,⟨Z2658,(R Z6272 u83 83),Z2658,Z2658⟩,⟨Z3335,(R Z7170 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3618,(R (R (R Z7669 u40 40) u92 92) u104 104),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z938 u20 20),Z4732,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2104 u42 42),Z5484,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2920 49),Z6660,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3799,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u79 Z331 79)⟩,⟨(R Z1311 u30 30),Z4902,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2313,Z5676,Z2313,Z2313⟩,⟨(R Z3095 u44 44),(R (R (R Z6868 u40 40) u68 68) u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z506,Z4045,Z506,Z506⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z5026,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5980 u68 68),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3241 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z708,Z4415,Z708,Z708⟩,⟨Z1894,Z5183,Z1894,Z1894⟩,⟨(R u113 Z2731 113),Z6410,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3397,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3660,(R Z7697 u30 30),(R u1 Z201 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4759,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u106 Z2167 106),Z5549,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2965,(R Z6729 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3843,(R Z7849 u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1364 u31 31),(R Z4942 u86 86),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2345,Z5782,Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z6922 u83 83),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z562,Z4108,Z562,Z562⟩,⟨Z1735,Z5055,Z1735,Z1735⟩,⟨(R u113 Z2528 113),(R Z6054 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R Z7104 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4496,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1929,(R Z5336 u86 86),Z1929,Z1929⟩,⟨Z2769,(R Z6480 u92 92),Z2769,Z2769⟩,⟨Z3456,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7602 u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z754 79),Z4612,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1968,(R Z5386 u86 86),Z1968,Z1968⟩,⟨(R u63 Z2811 63),(R (R Z6543 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z262,Z3721,(R (R Z7734 u40 40) u104 104),Z262⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4828,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 Z2225 108),Z5586,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3006,(R (R Z6825 u68 68) u92 92),Z3006,Z3006⟩⟩,⟨⟨Z455,Z3882,Z455,Z455⟩,⟨Z1467,Z4975,Z1467,Z1467⟩,⟨Z2378,Z5814,Z2378,Z2378⟩,⟨(R Z3203 u30 30),(R (R (R Z6975 u40 40) u92 92) u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z643,Z4188,Z643,Z643⟩,⟨Z1801,Z5118,Z1801,Z1801⟩,⟨Z2594,(R (R Z6144 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3317,(R Z7142 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3581,(R (R Z7641 u30 30) u92 92),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z788 79),Z4692,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,Z5421,Z2015,Z2015⟩,⟨Z2859,(R (R Z6631 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z297 u86 86),Z3763,(R (R Z7769 u40 40) u104 104),(R Z297 u86 86)⟩,⟨Z1277,Z4875,Z1277,Z1277⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5645,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3056 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3996,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1533,Z5012,Z1533,Z1533⟩,⟨Z2394,Z5865,Z2394,Z2394⟩,⟨Z3224,Z6999,Z3224,Z3224⟩⟩,⟨⟨(R Z692 u30 30),Z4381,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5156,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2669 u20 20),(R Z6304 u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3353,(R (R (R Z7332 u30 30) u83 83) u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z154,Z3633,(R (R Z7675 u92 92) u116 116),Z154⟩,⟨Z1025,Z4738,Z1025,Z1025⟩,⟨(R u106 Z2110 106),Z5504,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2930 49),(R Z6706 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3814,(R Z7815 u116 116),(R u79 Z341 79)⟩,⟨Z1321,Z4907,Z1321,Z1321⟩,⟨Z2318,Z5703,Z2318,Z2318⟩,⟨(R u108 Z3109 108),(R Z6880 u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4060 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5034,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 Z2493 108),(R (R Z5988 u30 30) u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3249 127),Z7032,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z713,Z4432,Z713,Z713⟩,⟨Z1900,Z5187,Z1900,Z1900⟩,⟨(R u113 Z2739 113),Z6428,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3417,(R (R (R Z7377 u40 40) u83 83) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3666,(R (R (R Z7705 u30 30) u40 40) u104 104),(R u65 Z221 65)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),Z4766,(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5556,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z2986 u42 42),(R Z6739 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3858,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z4947 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2351,Z5786,Z2351,Z2351⟩,⟨(R u127 Z3163 127),(R (R Z6929 u83 83) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,Z4120,Z579,Z579⟩,⟨(R u106 Z1753 106),(R Z5078 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2534 113),Z6062,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R (R Z7115 u92 92) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4556,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1933,(R Z5343 u86 86),Z1933,Z1933⟩,⟨Z2778,(R Z6490 u92 92),Z2778,Z2778⟩,⟨Z3463,(R (R Z7446 u40 40) u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R (R Z7616 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z4628,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1972 u104 104),(R Z5392 u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2821 63),(R Z6558 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z270,Z3735,Z7742,Z270⟩,⟨Z1239,Z4845,Z1239,Z1239⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5608,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u106 Z3010 106),(R (R Z6830 u30 30) u68 68),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z470,Z3898,Z470,Z470⟩,⟨Z1479,Z4981,Z1479,Z1479⟩,⟨Z2382,Z5829,Z2382,Z2382⟩,⟨Z3211,(R Z6981 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z648 79),(R Z4300 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1811,Z5125,Z1811,Z1811⟩,⟨(R u49 Z2607 49),(R Z6244 u83 83),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3321,(R (R Z7152 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3593,(R Z7648 u92 92),Z88⟩,⟨(R Z810 u96 96),Z4708,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z2025 u104 104),Z5464,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6642 u40 40) u104 104) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3769,(R (R Z7778 u40 40) u104 104),(R u15 Z302 15)⟩,⟨(R Z1285 u81 81),Z4890,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u108 Z2287 108),Z5650,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3063 127),(R Z6852 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4016,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5017,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5870,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3228,(R (R Z7009 u40 40) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R Z696 u30 30),Z4392,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1871,Z5161,Z1871,Z1871⟩,⟨(R Z2673 u20 20),(R (R Z6322 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3372,(R (R Z7341 u83 83) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z163,Z3641,(R (R Z7686 u92 92) u116 116),Z163⟩,⟨Z1048,Z4743,Z1048,Z1048⟩,⟨(R u106 Z2116 106),Z5518,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2946 113),(R Z6718 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,Z3826,(R (R Z7822 u40 40) u104 104),Z349⟩,⟨(R u82 Z1331 82),Z4916,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2327,Z5758,Z2327,Z2327⟩,⟨(R u63 Z3126 63),(R Z6890 u30 30),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4076,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5047,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),Z7036,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z717,Z4452,Z717,Z717⟩,⟨Z1912,Z5191,Z1912,Z1912⟩,⟨Z2750,(R (R Z6452 u30 30) u92 92),Z2750,Z2750⟩,⟨Z3433,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3682,(R (R (R (R Z7715 u30 30) u40 40) u104 104) u116 116),(R u65 Z232 65)⟩,⟨Z1129,(R Z4790 u86 86),Z1129,Z1129⟩,⟨(R u106 Z2179 106),Z5564,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2990 u42 42),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z3862,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R Z4951 u86 86),Z1397,Z1397⟩,⟨Z2358,Z5792,Z2358,Z2358⟩,⟨Z3175,(R Z6943 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u108 Z595 108),Z4140,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1770,(R Z5084 u86 86),Z1770,Z1770⟩,⟨Z2541,(R (R Z6076 u40 40) u104 104),Z2541,Z2541⟩,⟨(R u63 Z3270 63),(R Z7124 u30 30),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4576,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1943,(R Z5353 u86 86),Z1943,Z1943⟩,⟨Z2790,(R (R (R Z6506 u30 30) u40 40) u104 104),Z2790,Z2790⟩,⟨Z3498,(R (R Z7472 u40 40) u104 104),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34722 ok34722)
