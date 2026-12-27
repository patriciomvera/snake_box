import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s42920 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023647) (lf 9002902918560800620594) (lf 57349)) (node (lf 778273) (lf 12482723875) (lf 778273) (lf 778273)) (node (lf 98531217821735768159698950) (lf 117660227125306) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 1062964968028889170) (lf 1892547) (lf 1892547))) (node (node (lf 13490004103) (lf 3408159) (lf 1098992666073038928) (lf 13490004103)) (node (lf 10994520702000933650442) (lf 12482723856) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249124497688531386436) (lf 8265123241897275113548) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16846250155) (lf 7453376393276635529224) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570224147) (lf 3391821) (lf 5570224147) (lf 5570224147)) (node (lf 134702859460787) (lf 9297996766251510611992) (lf 134702859460787) (lf 134702859460787)) (node (lf 123159329751240) (lf 1062954524816015372) (lf 123159329751240) (lf 123159329751240)) (node (lf 13724936103172250681396) (lf 115458653700116) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 31337759285257) (lf 3228021) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393267) (lf 12080021550) (lf 138001394393267) (lf 138001394393267)) (node (lf 12765696389844703002650) (lf 15570821224) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1153058410315186360) (lf 129754720993336) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1335431) (lf 3162371) (lf 7453331383668640809016) (lf 1335431)) (node (lf 1237135) (lf 14362632278) (lf 1237135) (lf 1237135)) (node (lf 128106595147973) (lf 14362935382) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 7231754255613330292744) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3408175) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 136352864600080) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 9150593986731289870426) (lf 114912724033677) (lf 114912724033677)) (node (lf 909419) (lf 8707529812508821061644) (lf 909419) (lf 909419))) (node (node (lf 29139004497941) (lf 3359063) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 7896125281440327368728) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929206034056095482002) (lf 909808494965243924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549813) (lf 8560172037099036901396) (lf 16980549813) (lf 16980549813))) (node (node (lf 828750302635278472) (lf 3473789) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107381) (lf 113263120072750) (lf 12685107381) (lf 12685107381)) (node (lf 1794205) (lf 1062940778773078054) (lf 1794205) (lf 1794205)) (node (lf 16846119099) (lf 127556503011396) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 9002947957855609290808) (lf 10000375941)) (node (lf 1335331) (lf 981896879892283468) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 119861129461846) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257831) (lf 107761266884616) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246859) (lf 3506487) (lf 10537246859) (lf 10537246859)) (node (lf 133602945179827) (lf 1135026961187029008) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405666967755) (lf 828737104602660872) (lf 131405666967755) (lf 131405666967755)) (node (lf 1657395038999380048) (lf 7231952416195958210572) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 99516071190661) (lf 3375457) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 10469359644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 12819152934) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880247) (lf 127554489745446) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 112161125400592) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 123157382692916) (lf 581699) (lf 581699)) (node (lf 778331) (lf 945863680263340100) (lf 778331) (lf 778331)) (node (lf 16980598973) (lf 129756331606096) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 11208351879) (lf 3490065) (lf 1044938474623008828) (lf 11208351879)) (node (lf 15503646887) (lf 1116976278524854288) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478226456770) (lf 1008919579651211342) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712016073) (lf 801715506368626696) (lf 16712016073) (lf 16712016073))) (node (node (lf 13892706439) (lf 3227973) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864371) (lf 98966247473176) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223439) (lf 1062954524547579912) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 8707773006888699510796) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 3309929) (lf 5838921751) (lf 5838921751)) (node (lf 12416622745) (lf 119857237147676) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553951382) (lf 13288333382) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 108863597101106) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386186389) (lf 10940022812) (lf 103914386186389) (lf 103914386186389)) (node (lf 15369576645) (lf 113261912113206) (lf 15369576645) (lf 15369576645)) (node (lf 1153045214564843680) (lf 111057050468426) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1007727) (lf 9002857875967457067046) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 548869) (lf 9445859000902036996286) (lf 8560199075189475590194) (lf 548869)) (node (lf 188431) (lf 1638435) (lf 188431) (lf 188431)) (node (lf 127008023060679) (lf 138550948364346) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 127550328922200) (lf 1990851) (lf 1990851))) (node (node (lf 13490135177) (lf 3522847) (lf 13490135177) (lf 13490135177)) (node (lf 12550758539) (lf 13690830864) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 8265105228598277226574) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501035) (lf 8560226073697495678984) (lf 8389501035) (lf 8389501035))) (node (node (lf 10403094675) (lf 3408207) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 117657945423896) (lf 134702591025301) (lf 134702591025301)) (node (lf 63227757748243) (lf 14966489108) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712114419) (lf 134150351650836) (lf 16712114419) (lf 16712114419))) (node (node (lf 48932092846089) (lf 3375481) (lf 48932092846089) (lf 48932092846089)) (node (lf 7010609527555859234970) (lf 1135006070465789998) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14698569883) (lf 15839256684) (lf 14698569883) (lf 14698569883)) (node (lf 8389615707) (lf 111063291478076) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335443) (lf 3227907) (lf 8560136028093227171896) (lf 1335443)) (node (lf 8191210140627507527822) (lf 15033720928) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128106595147913) (lf 16913072252) (lf 128106595147913) (lf 128106595147913)) (node (lf 1099008067021611204) (lf 8707493781512778776584) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 11476885643) (lf 3522863) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 1008918473160097808) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15906480325) (lf 1826879) (lf 15906480325) (lf 15906480325)) (node (lf 7449731119) (lf 101164465455116) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836929063844724740) (lf 3539287) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65424633258023) (lf 8265069170114444247064) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443400389) (lf 945860935041040404) (lf 16443400389) (lf 16443400389)) (node (lf 8121147507) (lf 8560226080294565445652) (lf 8121147507) (lf 8121147507))) (node (node (lf 1946378251) (lf 3383707) (lf 1946378251) (lf 1946378251)) (node (lf 16980091067) (lf 1008923970718318638) (lf 16980091067) (lf 16980091067)) (node (lf 1843405) (lf 891813887665029176) (lf 1843405) (lf 1843405)) (node (lf 68727732084797) (lf 13288276038) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1105927) (lf 3293449) (lf 7453367414664683094076) (lf 1105927)) (node (lf 1368227) (lf 1008919579315667022) (lf 1368227) (lf 1368227)) (node (lf 99739700883462732043010058) (lf 123159932829786) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781927) (lf 115457848393736) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758603405) (lf 3359035) (lf 13758603405) (lf 13758603405)) (node (lf 102816619585683) (lf 85772107743256) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717255) (lf 1004410478170505224) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986913395) (lf 8707691942095406694412) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537312389) (lf 3490145) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 7527082315773431414812) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 12819251250) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150697582724241866934) (lf 101166478721066) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15944730714125) (lf 10939990040) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 927851486481334324) (lf 1630403) (lf 1630403)) (node (lf 1827035) (lf 1062957271447494724) (lf 1827035) (lf 1827035)) (node (lf 17249050861) (lf 129756465823826) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 13356032135) (lf 3227925) (lf 7674755369545411149892) (lf 13356032135)) (node (lf 1368201) (lf 1134992876326060048) (lf 1368201) (lf 1368201)) (node (lf 8634058124478159274122) (lf 1135024767264325718) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 6936804508817045258248) (lf 7315742795) (lf 7315742795))) (node (node (lf 18143082815497) (lf 3162439) (lf 18143082815497) (lf 18143082815497)) (node (lf 33538930286613) (lf 7896017195049270280216) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750395921) (lf 12818939916) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315699) (lf 9002947933666353479692) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429659287) (lf 3309933) (lf 14429659287) (lf 14429659287)) (node (lf 1116994424628740248) (lf 927851484870721564) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 53332287348761) (lf 14966931530) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955257345633878072) (lf 11946098738) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 88521223348365) (lf 1008895937198424092) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758931077) (lf 136351656640566) (lf 13758931077) (lf 13758931077)) (node (lf 827459) (lf 1062960569982378058) (lf 827459) (lf 827459)) (node (lf 974911) (lf 6936804527508742930474) (lf 974911) (lf 974911))))) (node (node (node (node (lf 286739) (lf 8658067553) (lf 8560226096787239862322) (lf 286739)) (node (lf 1319063) (lf 13690830883) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 9150503897146556252218) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315726437) (lf 134153237332056) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3309863) (lf 2885787659) (lf 2885787659)) (node (lf 1548459) (lf 15033171984) (lf 1548459) (lf 1548459)) (node (lf 13758980293) (lf 9298167932724164952142) (lf 13758980293) (lf 13758980293)) (node (lf 13429788191944845590604) (lf 1062924286098604040) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12013756563) (lf 3211601) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 138548666662936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12470512453668770955282) (lf 801722103908155412) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662517) (lf 6936804515414115024916) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094462613) (lf 3506553) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227823600260169882) (lf 1638446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 16375513183) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 127555966140476) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1409359877) (lf 3293443) (lf 7674728341350577111096) (lf 1409359877)) (node (lf 6509830173) (lf 16912769148) (lf 6509830173) (lf 6509830173)) (node (lf 128107132035209) (lf 123158993305676) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 7674512142180183867400) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3277107) (lf 1155085) (lf 1155085)) (node (lf 63225610018867) (lf 1008919572671741968) (lf 63225610018867) (lf 63225610018867)) (node (lf 8707800064226900869260) (lf 860268901815189512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976937) (lf 111060070252556) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516071190675) (lf 3277145) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407757334) (lf 9150548914451132366872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1613973) (lf 81370236518420) (lf 1613973) (lf 1613973)) (node (lf 7986896951) (lf 97867675353126) (lf 7986896951) (lf 7986896951))) (node (node (lf 6107389979) (lf 3506559) (lf 6107389979) (lf 6107389979)) (node (lf 1135011022429913244) (lf 100067638165556) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15101173917) (lf 1044936275599810616) (lf 15101173917) (lf 15101173917)) (node (lf 14020102025499227619436) (lf 114362765934666) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 4764803079) (lf 3195149) (lf 7674755365147364638780) (lf 4764803079)) (node (lf 30239724199943) (lf 810731499300257808) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416455883) (lf 138555109113976) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032807) (lf 134149546344456) (lf 8121032807) (lf 8121032807))) (node (node (lf 1140973575) (lf 3506491) (lf 1140973575) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 8264843990133075312664) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191291231262545068174) (lf 945860934235734024) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986896979) (lf 8707709956493916209164) (lf 7986896979) (lf 7986896979))) (node (node (lf 1237015) (lf 3195235) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 8264952078723155656732) (lf 66524279119897) (lf 66524279119897)) (node (lf 103367511432038939215052822) (lf 14966784056) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440295513) (lf 114360618450986) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 33537050976269) (lf 109962102767640) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221259950268482) (lf 7896125296833490157620) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 12987084341976450662480) (lf 108858027212870) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 16980549821) (lf 129757942218856) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13745036271621) (lf 3424537) (lf 8707800059272789360708) (lf 13745036271621)) (node (lf 15637733513) (lf 109963242799120) (lf 15637733513) (lf 15637733513)) (node (lf 44535388921869) (lf 1135043458961997944) (lf 44535388921869) (lf 44535388921869)) (node (lf 7181262891) (lf 8707691939896383438856) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389081661512728588) (lf 3293511) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11363464596172608782356) (lf 900819991233216536) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 114912858317001) (lf 909832137485139980) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727597867123) (lf 93468420816916) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642887) (lf 3408241) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 1117002669220626460) (lf 32439015923739) (lf 32439015923739)) (node (lf 1549291054346977304) (lf 14966980688) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 141303956283625) (lf 103366441533496) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12684894365) (lf 1597486) (lf 12684894365) (lf 12684894365)) (node (lf 56630687948871) (lf 8265060179407863906358) (lf 56630687948871) (lf 56630687948871)) (node (lf 942115) (lf 114355585351760) (lf 942115) (lf 942115)) (node (lf 2105583) (lf 828760193877082162) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1204357) (lf 17249050873) (lf 1044932977064869938) (lf 1204357)) (node (lf 1269911) (lf 13825064995) (lf 1269911) (lf 1269911)) (node (lf 8486430125394151096454) (lf 9150566947541339553850) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 5460866824533992112136) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033517067) (lf 3244331) (lf 5033517067) (lf 5033517067)) (node (lf 1941693) (lf 113263120072720) (lf 1941693) (lf 1941693)) (node (lf 13758980237) (lf 9298140915524447191126) (lf 13758980237) (lf 13758980237)) (node (lf 15906676941) (lf 6789068428839538032652) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 3227987) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 981894680130830360) (lf 1499191) (lf 1499191)) (node (lf 16309248211) (lf 882786897200971796) (lf 16309248211) (lf 16309248211)) (node (lf 136905641205941) (lf 846758099712180244) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6789122479188201341064) (lf 3375485) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570860061) (lf 14630469678) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980386011) (lf 909818390569893926) (lf 16980386011) (lf 16980386011)) (node (lf 16846315739) (lf 111063828348996) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 8707773031077955321912) (lf 4630683653)) (node (lf 10805813401) (lf 136352864952440) (lf 10805813401) (lf 10805813401)) (node (lf 1044945627757707400) (lf 119860592590926) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 6912794663) (lf 93467615510536) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 3424565) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 1008923970718318608) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 43435743043599) (lf 9127583752) (lf 43435743043599) (lf 43435743043599)) (node (lf 8657903697) (lf 127552744914956) (lf 8657903697) (lf 8657903697))) (node (node (lf 12147925139) (lf 3391835) (lf 12147925139) (lf 12147925139)) (node (lf 100617327796375) (lf 9150593950447406153752) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 1062930883168428052) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 108862791794726) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 100066497314832) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 112162266251316) (lf 516143) (lf 516143)) (node (lf 2072733) (lf 945860937725395004) (lf 2072733) (lf 2072733)) (node (lf 139105067245805) (lf 134153975529546) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9597689991) (lf 3375377) (lf 936852082492309564) (lf 9597689991)) (node (lf 10846928735012479320070) (lf 927825091356721168) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314800843) (lf 1008918480139583564) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257865) (lf 7305712368694143107080) (lf 15638257865) (lf 15638257865))) (node (node (lf 3154239495) (lf 3350935) (lf 3154239495) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 963853888912736280) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1712209) (lf 74773166751752) (lf 1712209) (lf 1712209)) (node (lf 7718199347) (lf 882782498684698636) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838675991) (lf 3342691) (lf 5838675991) (lf 5838675991)) (node (lf 101717107974297) (lf 13423050780) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164759) (lf 13154902084) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306077753) (lf 134151828045866) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478020867438799962124) (lf 1008889885857439768) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11953940561512599404548) (lf 9298122882434240004148) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 106390194929471083827036192) (lf 1099000917913403462) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056887) (lf 7231952430489609371686) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1188963496839159814) (lf 3473693) (lf 8707800062571324244042) (lf 1188963496839159814)) (node (lf 15637880969) (lf 1008905279020367888) (lf 15637880969) (lf 15637880969)) (node (lf 59928820162629) (lf 9150512914241415659596) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 846751502642413576) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675923) (lf 3244363) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447603) (lf 102264782405656) (lf 103916265447603) (lf 103916265447603)) (node (lf 1008921229322191048) (lf 1004418175020449804) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 68727597867061) (lf 107762072190996) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13745439023113) (lf 3506545) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 8043744272225569259548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 1564760) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 114361557975096) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12684861581) (lf 12080144436) (lf 12684861581) (lf 12684861581)) (node (lf 12027736550504854511682) (lf 8265123229802647207990) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990885) (lf 1099000918584492112) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 7674737345251296985138) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 90117) (lf 2023615) (lf 7674755359649806499890) (lf 90117)) (node (lf 221207) (lf 12483584058) (lf 221207) (lf 221207)) (node (lf 118211393167559) (lf 119859250413626) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892515) (lf 1098993770618060882) (lf 1892515) (lf 1892515))) (node (node (lf 10268778629) (lf 3440927) (lf 9003056057440805912656) (lf 10268778629)) (node (lf 10994736874783047434250) (lf 1008908577555300368) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12248998395249496195084) (lf 9150593979034708475980) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15772246187) (lf 7748542312855034740744) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570256915) (lf 3457357) (lf 5570256915) (lf 5570256915)) (node (lf 134702322573461) (lf 13423018008) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 1062926485121916940) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724918087124272316468) (lf 9932832788) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 48929945329673) (lf 3277173) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 109963242799150) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696389844702937114) (lf 15570108511) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1153058410180968632) (lf 134152767569976) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1597575) (lf 3187075) (lf 7674692312553558081592) (lf 1597575)) (node (lf 1564823) (lf 14362894422) (lf 1564823) (lf 1564823)) (node (lf 110514274869385) (lf 14631370842) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 7453115184498247565320) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3440943) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810471) (lf 138551887888400) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906513101) (lf 9298167939321234718810) (lf 15906513101) (lf 15906513101)) (node (lf 909415) (lf 91268860657676) (lf 909415) (lf 909415))) (node (node (lf 29139004465157) (lf 3424599) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508519) (lf 8043699234030272217112) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728709) (lf 1004413777510744084) (lf 1728709) (lf 1728709)) (node (lf 16443547829) (lf 8707745989688981749780) (lf 16443547829) (lf 16443547829))) (node (node (lf 828750302635262088) (lf 3506557) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103916399665309) (lf 117661166649390) (lf 103916399665309) (lf 103916399665309)) (node (lf 16980336845) (lf 1004417078058942514) (lf 16980336845) (lf 16980336845)) (node (lf 9298289549712696230074) (lf 129755526299716) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13221601413) (lf 3211529) (lf 1044936275599753272) (lf 13221601413)) (node (lf 319523) (lf 1008918477656555596) (lf 319523) (lf 319523)) (node (lf 58829979639883) (lf 123159664394326) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911047) (lf 108860778528776) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758472331) (lf 3522871) (lf 13758472331) (lf 13758472331)) (node (lf 102816485367955) (lf 1117015860944044048) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858300559) (lf 1004403881100640264) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657395038999347280) (lf 7453313345080875483148) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 10268876933) (lf 3408225) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 109961632137244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 14966636582) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781975) (lf 129753513033766) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 113260637044752) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 136351522422836) (lf 614467) (lf 614467)) (node (lf 778327) (lf 107758045659199) (lf 778327) (lf 778327)) (node (lf 141304224719085) (lf 134154378182736) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355835527) (lf 3522833) (lf 1098981670956761148) (lf 13355835527)) (node (lf 15503515783) (lf 10469212176) (lf 15503515783) (lf 15503515783)) (node (lf 8043708269824413548682) (lf 1117005970708299854) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117020816129425608) (lf 8560090965708674318344) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 113259295359110) (lf 3260741) (lf 113259295359110) (lf 113259295359110)) (node (lf 33538661834773) (lf 900818891721572376) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750412305) (lf 1062924286098661384) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 936825694213242892) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893331) (lf 3342697) (lf 10268893331) (lf 10268893331)) (node (lf 16711622837) (lf 123155772080156) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553853078) (lf 14966898758) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950812216) (lf 111062620389426) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537361557) (lf 13087506460) (lf 10537361557) (lf 10537361557)) (node (lf 13490495621) (lf 117659958689846) (lf 13490495621) (lf 13490495621)) (node (lf 843877) (lf 122609103208522) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 891803991590617126) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 90119) (lf 2105473) (lf 9002920932959310135346) (lf 90119)) (node (lf 778263) (lf 1638563) (lf 778263) (lf 778263)) (node (lf 118210990497927) (lf 918844287629230138) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 129749620555839) (lf 1990819) (lf 1990819))) (node (node (lf 900803497552822404) (lf 3162407) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15772115115) (lf 13825064976) (lf 15772115115) (lf 15772115115)) (node (lf 14027432139) (lf 9150548944137946316878) (lf 14027432139) (lf 14027432139)) (node (lf 7315742797) (lf 9002947931467330224136) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013707411) (lf 3457359) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 119856968712216) (lf 134702859460757) (lf 134702859460757)) (node (lf 12470512453668972421186) (lf 747678908379611156) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905641320629) (lf 7231871355800711905300) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84628054252200188107210772) (lf 3408249) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150620029098) (lf 12214255662) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16846119115) (lf 15838576735) (lf 16846119115) (lf 16846119115)) (node (lf 8389615675) (lf 114361826410556) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 8707709980683172020280) (lf 7158066364012550996100)) (node (lf 1318945) (lf 15033983072) (lf 1318945) (lf 1318945)) (node (lf 128107132035269) (lf 113263388508236) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 81372987424776) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3162419) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 1117004865827602448) (lf 1466419) (lf 1466419)) (node (lf 13758931085) (lf 1564767) (lf 13758931085) (lf 13758931085)) (node (lf 16040943823) (lf 103363488743436) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182836931262867980292) (lf 3178841) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633258007) (lf 9150512885654113337368) (lf 65424633258007) (lf 65424633258007)) (node (lf 14161584277) (lf 945837291984273428) (lf 14161584277) (lf 14161584277)) (node (lf 8121147479) (lf 9002947938064399990804) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 3408255) (lf 3959660571) (lf 3959660571)) (node (lf 12685058205) (lf 1117010363385823278) (lf 12685058205) (lf 12685058205)) (node (lf 2072801) (lf 945857083193573432) (lf 2072801) (lf 2072801)) (node (lf 68727732019261) (lf 127556637229126) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 7674728343549600366652) (lf 1006706695)) (node (lf 1400995) (lf 1008923975214694486) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 136354072559706) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 9127526408) (lf 15503777959) (lf 15503777959))) (node (node (lf 918820095354028164) (lf 3391803) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 133603213631667) (lf 900805697581842456) (lf 133603213631667) (lf 133603213631667)) (node (lf 113813078204559) (lf 891787499385962504) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255348851) (lf 7231970430594467725324) (lf 8255348851) (lf 8255348851))) (node (node (lf 12147990677) (lf 3514795) (lf 12147990677) (lf 12147990677)) (node (lf 31339772813337) (lf 7600869292068403839004) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 14966734898) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 103365502009386) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025429) (lf 10201096216) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663171) (lf 963880283500363828) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 909835982755938374) (lf 1827031) (lf 1827031)) (node (lf 17249050813) (lf 15570108504) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 7305658333200028598407) (lf 3277077) (lf 909834882774548548) (lf 7305658333200028598407)) (node (lf 1908903) (lf 376848) (lf 1908903) (lf 1908903)) (node (lf 1679437) (lf 1008926176720978010) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 7231952413996934955016) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 3211591) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524332597) (lf 8264952076524132401176) (lf 64325524332597) (lf 64325524332597)) (node (lf 5436448785) (lf 9396019212) (lf 5436448785) (lf 5436448785)) (node (lf 16309182643) (lf 1062926485121859596) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 3342701) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 963880281889751068) (lf 1531963) (lf 1531963)) (node (lf 66526426882073) (lf 13959299135) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775554793) (lf 127555295051826) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914654638229) (lf 376867) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369543813) (lf 138550679928886) (lf 15369543813) (lf 15369543813)) (node (lf 876647) (lf 1099000918181838922) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 7453331375972059414570) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1056889) (lf 9002947954557074407474) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 13691543628) (lf 1319055) (lf 1319055)) (node (lf 127007486173319) (lf 8265069188806141919290) (lf 127007486173319) (lf 127007486173319)) (node (lf 7852597349) (lf 1062977062656868447) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 3326247) (lf 5033271307) (lf 5033271307)) (node (lf 1400973) (lf 16643981328) (lf 1400973) (lf 1400973)) (node (lf 130305886871749) (lf 9298276019115222040654) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484331) (lf 9003056017858387312648) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161240211) (lf 3342673) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319124) (lf 918844285347528728) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14698602707) (lf 1004400583371014164) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 7674674278363839266836) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520954912905) (lf 3539321) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548349) (lf 13690830894) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 16376389748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 129754989428796) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 882806687940509752) (lf 4630585349)) (node (lf 2214797329) (lf 16913031292) (lf 2214797329) (lf 2214797329)) (node (lf 1044949476249747652) (lf 136353133035596) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047274535) (lf 7748299118475156291592) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559947) (lf 3309875) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439150206995) (lf 1117005965339246608) (lf 32439150206995) (lf 32439150206995)) (node (lf 1695823) (lf 666607518017028104) (lf 1695823) (lf 1695823)) (node (lf 7449944145) (lf 114358605185036) (lf 7449944145) (lf 7449944145))) (node (node (lf 10268876947) (lf 3293529) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957927) (lf 9298122867041077215256) (lf 101717107957927) (lf 101717107957927)) (node (lf 2007189) (lf 122605479329812) (lf 2007189) (lf 2007189)) (node (lf 7986798679) (lf 101166210285606) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537361555) (lf 3539327) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 9297978767246163886132) (lf 1564735) (lf 1564735)) (node (lf 16980385949) (lf 1062950674377728056) (lf 16980385949) (lf 16980385949)) (node (lf 114852675792889672658419772) (lf 13556711498) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 8560199080687033729084) (lf 2617434119)) (node (lf 56628540203047) (lf 10200743952) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509478091) (lf 927853686846767180) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121032805) (lf 747672310840082440) (lf 8121032805) (lf 8121032805))) (node (node (lf 3154255887) (lf 3522875) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 810731499300438040) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092566125297806) (lf 945830694914506760) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986896947) (lf 9002857861673805905932) (lf 7986896947) (lf 7986896947))) (node (node (lf 1677910035) (lf 3228003) (lf 1677910035) (lf 1677910035)) (node (lf 11511308765289750364184) (lf 9297969746852769595420) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 103367511432038389123694614) (lf 12819333180) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528440295481) (lf 11409227818) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85835946946058649289785356) (lf 109961363873816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459208065340948484) (lf 8265060178308352278580) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 12986944728738332016672) (lf 122608834773062) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 16980484285) (lf 134155988795496) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 9739988966106397196292) (lf 3490073) (lf 1062957271447437380) (lf 9739988966106397196292)) (node (lf 1515657) (lf 918833285130780688) (lf 1515657) (lf 1515657)) (node (lf 59928551710789) (lf 7896134317226884448332) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 7231970428395444469768) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389081661512728584) (lf 3342663) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11363716799950966136882) (lf 7527091320773662916632) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123709085573325) (lf 909804096918732812) (lf 123709085573325) (lf 123709085573325)) (node (lf 66528306159669) (lf 97866467393556) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14429905047) (lf 3441009) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 8265060165114212745244) (lf 67623924949035) (lf 67623924949035)) (node (lf 12691900407449987498008) (lf 14094426194) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141303956283577) (lf 107764488110136) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914386137229) (lf 13423108142) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834057990151) (lf 9150503894947532996662) (lf 47834057990151) (lf 47834057990151)) (node (lf 106994141370981130044981282) (lf 122609505861712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105567) (lf 9002857882564526833714) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1335429) (lf 17249050849) (lf 1098976173398622258) (lf 1335429)) (node (lf 1269903) (lf 13825761358) (lf 1269903) (lf 1269903)) (node (lf 8486466154191170060422) (lf 9150593969139103825978) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 76974940848136) (lf 7852564549) (lf 7852564549))) (node (node (lf 80396297311661228071944203) (lf 3309867) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1941645) (lf 117661166649360) (lf 1941645) (lf 1941645)) (node (lf 130305886871693) (lf 9150593984532266614870) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484301) (lf 7231790286609372577804) (lf 16980484301) (lf 16980484301))) (node (node (lf 15944596496403) (lf 3277139) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772796967) (lf 1008916277895102488) (lf 31339772796967) (lf 31339772796967)) (node (lf 14698569875) (lf 1004410478975811604) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 9002857866071852417044) (lf 16712114357) (lf 16712114357))) (node (node (lf 720660063086346376) (lf 3391869) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723570810909) (lf 15033172014) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101288605) (lf 936839988334166054) (lf 15101288605) (lf 15101288605)) (node (lf 16846315707) (lf 114362363281476) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 936849883469054008) (lf 9463472261)) (node (lf 15100813469) (lf 136352864600131) (lf 15100813469) (lf 15100813469)) (node (lf 1044949476249747592) (lf 123159127523406) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040927463) (lf 97865662087176) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887580933094851559428) (lf 3506485) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 1117010363385823248) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465358) (lf 14966390792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380159482921549904) (lf 129751768203276) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 86321931657349) (lf 3473755) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418983) (lf 9298167903037351002136) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587207) (lf 1062972117538930708) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 114360350015526) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 1335312) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 113261777895476) (lf 1564859) (lf 1564859)) (node (lf 1135030266031079580) (lf 1044940129527726140) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 16980599029) (lf 115462680232016) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 10134560903) (lf 3408145) (lf 8560226102284798001212) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 963853888912556048) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439435) (lf 1117004871196672076) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835899593) (lf 7453286321284087955464) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5301723143) (lf 3547567) (lf 5301723143) (lf 5301723143)) (node (lf 1482805) (lf 1008889885857529880) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 122604674023432) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 8707745985290935238668) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691175955) (lf 3178857) (lf 3691175955) (lf 3691175955)) (node (lf 12416639129) (lf 112160655638556) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 13154115652) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305946681) (lf 101167015591986) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10478020865789331144716) (lf 1008895936929988632) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13758963909) (lf 102266795671606) (lf 13758963909) (lf 13758963909)) (node (lf 17248821457) (lf 936859779543466058) (lf 17248821457) (lf 17248821457)) (node (lf 1056879) (lf 8707691956389057855526) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1188963496839159812) (lf 3490077) (lf 1062960569982320714) (lf 1188963496839159812)) (node (lf 127555698213000) (lf 12214255632) (lf 127555698213000) (lf 127555698213000)) (node (lf 44535388872717) (lf 8043744298613848326220) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 9002857859474782650376) (lf 16040943819) (lf 16040943819))) (node (node (lf 1812111379) (lf 3260747) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 7527109335172172431384) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229322191048) (lf 76971720040460) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 66528306044981) (lf 108861583835156) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 31337759301641) (lf 3539313) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124557991190806554) (lf 8265105201110486532124) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 50033349713947) (lf 778328) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360888) (lf 115461069619256) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6936696433977169445004) (lf 12215148598) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027664488512300269574) (lf 13423296570) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876131) (lf 115455096979538) (lf 1876131) (lf 1876131)) (node (lf 2056415) (lf 7748524321546269409330) (lf 2056415) (lf 2056415)))))) (node (node (node (node (node (lf 155653) (lf 1958111) (lf 7748542335944778924082) (lf 155653)) (node (lf 221199) (lf 12482797626) (lf 221199) (lf 221199)) (node (lf 127007486189767) (lf 123157785346106) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990891) (lf 1099000918718709842) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 3473695) (lf 1099005860212703320) (lf 110511187370117)) (node (lf 10994736881380117200906) (lf 1135009369000722448) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12249124497688531386380) (lf 9298167931624653324364) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9224444023324234301610) (lf 8707773004689676255240) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570453523) (lf 3490125) (lf 5570453523) (lf 5570453523)) (node (lf 103916265447573) (lf 112160387203096) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 12819005460) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798452) (lf 127553281785876) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 48932092846101) (lf 3309941) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001260109995) (lf 918833285130780718) (lf 138001260109995) (lf 138001260109995)) (node (lf 14698569931) (lf 15571083368) (lf 14698569931) (lf 14698569931)) (node (lf 2056315) (lf 107764756545596) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204363) (lf 3195139) (lf 7748479288848530505784) (lf 1204363)) (node (lf 1826967) (lf 14631067738) (lf 1826967) (lf 1826967)) (node (lf 128107132035271) (lf 15034024032) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 7748263089678137262088) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3457327) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 927853678659469328) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027432077) (lf 9298276029010826690656) (lf 14027432077) (lf 14027432077)) (node (lf 909391) (lf 93467883945996) (lf 909391) (lf 909391))) (node (node (lf 10182728842672787832836) (lf 3473751) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424767508503) (lf 8265060162915189489688) (lf 65424767508503) (lf 65424767508503)) (node (lf 2007251) (lf 936830092729516052) (lf 2007251) (lf 2007251)) (node (lf 9298276040563618513076) (lf 8707773011286746021908) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (node (lf 139100906021045) (lf 136352864600110) (lf 139100906021045) (lf 139100906021045)) (node (lf 14698520733) (lf 1004418177570586674) (lf 14698520733) (lf 14698520733)) (node (lf 2072701) (lf 134153572876356) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221666949) (lf 3227913) (lf 1062950674377670712) (lf 13221666949)) (node (lf 352291) (lf 1135019267223158860) (lf 352291) (lf 352291)) (node (lf 50033081278475) (lf 136353804124246) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911015) (lf 111059801817096) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246853) (lf 3178809) (lf 10537246853) (lf 10537246853)) (node (lf 133603213615283) (lf 1135030259721961488) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405666967751) (lf 860290892048072712) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657395038865129552) (lf 7674674273965792755724) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 12147957909) (lf 3440993) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651826838) (lf 98966515908636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 12819185706) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 134151559610406) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618171440365453450) (lf 123156241842192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 138550545711156) (lf 680003) (lf 680003)) (node (lf 778319) (lf 107758515585092) (lf 778319) (lf 778319)) (node (lf 17249050869) (lf 14093582418) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 11208417415) (lf 3178773) (lf 9003056046445689634876) (lf 11208417415)) (node (lf 1035927981061849222) (lf 109961631989776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 1008923977697722454) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 8707664918298619166728) (lf 1925227) (lf 1925227))) (node (node (lf 9346855575561) (lf 3293509) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299827) (lf 7527082313574408159256) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436465169) (lf 1098983321566609416) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 8560226075896518934540) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 3178861) (lf 10268893319) (lf 10268893319)) (node (lf 136901614280857) (lf 136349911810076) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076798001593970114710) (lf 13557555274) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 114361155321906) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537361549) (lf 918823944650850332) (lf 10537361549) (lf 10537361549)) (node (lf 125907571875973) (lf 119858981978166) (lf 125907571875973) (lf 125907571875973)) (node (lf 876645) (lf 1044946171204460618) (lf 876645) (lf 876645)) (node (lf 974959) (lf 1044926379995103270) (lf 974959) (lf 974959))))) (node (node (node (node (lf 155655) (lf 8658067577) (lf 7748569357542543196210) (lf 155655)) (node (lf 86441664369572614215221262) (lf 1638467) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007083520135) (lf 1117002671233892410) (lf 127007083520135) (lf 127007083520135)) (node (lf 8929278100447367282850) (lf 129749620613208) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3211559) (lf 1138699) (lf 1138699)) (node (lf 15771984011) (lf 14362001424) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323595) (lf 8265123242996786741326) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389501029) (lf 8707809033486695284744) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 3490127) (lf 12013723795) (lf 12013723795)) (node (lf 846777897163571348) (lf 123155503644696) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12470404365078690807826) (lf 1004393986301149204) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549875) (lf 6936777493816350752788) (lf 16980549875) (lf 16980549875))) (node (node (lf 84628054252200188107210760) (lf 3424633) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150620029082) (lf 12482723886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698504347) (lf 15839518828) (lf 14698504347) (lf 14698504347)) (node (lf 8255332443) (lf 115461338054716) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1089541) (lf 3260675) (lf 9002857885863061717048) (lf 1089541)) (node (lf 2214830105) (lf 16644333688) (lf 2214830105) (lf 2214830105)) (node (lf 114912455598217) (lf 117661435084876) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 6936642379230459625480) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3195187) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 1135019264605519888) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886822541) (lf 122609640030271) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 107761535320076) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836931263069331460) (lf 3211609) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 65424633159703) (lf 9298086838244058185752) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443400341) (lf 1004418175557320724) (lf 16443400341) (lf 16443400341)) (node (lf 8121147447) (lf 1062930883168370708) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107144219) (lf 3441023) (lf 6107144219) (lf 6107144219)) (node (lf 16980091061) (lf 1117015860944044078) (lf 16980091061) (lf 16980091061)) (node (lf 1843357) (lf 105015709204536) (lf 1843357) (lf 1843357)) (node (lf 70926889558125) (lf 129755660517446) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1543577607) (lf 3522827) (lf 8707746011679214305340) (lf 1543577607)) (node (lf 1466531) (lf 1008926174237950042) (lf 1466531) (lf 1466531)) (node (lf 99740291233316286277107722) (lf 136354475212896) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9076870068535266164902) (lf 127552476479496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 3440955) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 7526974227183351070744) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405532684431) (lf 909801897895477256) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679251) (lf 7674692288364302270476) (lf 7852679251) (lf 7852679251))) (node (node (lf 12147925125) (lf 3539297) (lf 12147925125) (lf 12147925125)) (node (lf 66524279136309) (lf 7896017197248293535772) (lf 66524279136309) (lf 66524279136309)) (node (lf 103366625961301253300994070) (lf 12819300408) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440393833) (lf 107763548586026) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 33537051025421) (lf 13087473688) (lf 33537051025421) (lf 33537051025421)) (node (lf 1728707) (lf 1008916279774150708) (lf 1728707) (lf 1728707)) (node (lf 1827023) (lf 1004417079401119814) (lf 1827023) (lf 1827023)) (node (lf 16980549869) (lf 15838576728) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1122313) (lf 3293461) (lf 8707773037675025088580) (lf 1122313)) (node (lf 12416508041) (lf 123151745138704) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921925) (lf 1117015866312949856) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960491) (lf 7453313342881852227592) (lf 7449960491) (lf 7449960491))) (node (node (lf 82209907356971112272592904) (lf 3227975) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64325255864341) (lf 9297969744653746339864) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223377) (lf 14966423564) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 9003056020057410568204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642899) (lf 3285391) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 981894680399265820) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526963769369) (lf 13960208464) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775554745) (lf 129754318340146) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805813397) (lf 1335342) (lf 10805813397) (lf 10805813397)) (node (lf 8412634141899923931268) (lf 918844287360794678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942183) (lf 945870277333106768) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 7453367404769078444074) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1106053) (lf 8658034785) (lf 945853784188928050) (lf 1106053)) (node (lf 1564833) (lf 13690830915) (lf 1564833) (lf 1564833)) (node (lf 8486466157489772093634) (lf 8265105217603160948794) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047258181) (lf 1099005865245966440) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 3162411) (lf 2885804043) (lf 2885804043)) (node (lf 1941675) (lf 16912449552) (lf 1941675) (lf 1941675)) (node (lf 112713566560397) (lf 8265123247394833252438) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726093) (lf 9003074032256896827400) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161436819) (lf 3162451) (lf 14161436819) (lf 14161436819)) (node (lf 1098981675319574676) (lf 927851484602286104) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16309215443) (lf 828743701672427540) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028021) (lf 828743701202665492) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 101715631349909) (lf 3187075) (lf 101715631349909) (lf 101715631349909)) (node (lf 33539064504349) (lf 13825065006) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843419) (lf 846767993639108646) (lf 1843419) (lf 1843419)) (node (lf 16980599019) (lf 134153036005436) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409392645) (lf 3326211) (lf 8707746009480191049784) (lf 1409392645)) (node (lf 6509830169) (lf 112163608428579) (lf 6509830169) (lf 6509830169)) (node (lf 936859236700815496) (lf 138552156323916) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986798663) (lf 8707529810309797806088) (lf 7986798663) (lf 7986798663))) (node (node (lf 42332338626571) (lf 3326259) (lf 42332338626571) (lf 42332338626571)) (node (lf 63225475784723) (lf 1135020364117164048) (lf 63225475784723) (lf 63225475784723)) (node (lf 44535523139655) (lf 1004384089891045384) (lf 44535523139655) (lf 44535523139655)) (node (lf 8657936489) (lf 115458116829196) (lf 8657936489) (lf 8657936489))) (node (node (lf 99516339626131) (lf 3342681) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 8265123213309972791320) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443285653) (lf 1044940126843371540) (lf 16443285653) (lf 16443285653)) (node (lf 7986667575) (lf 103365233573926) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 1335363) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 102266661453876) (lf 516155) (lf 516155)) (node (lf 2072781) (lf 1098983324787834936) (lf 2072781) (lf 2072781)) (node (lf 14020102025499227619388) (lf 127556905664586) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 4765048839) (lf 3293453) (lf 8707773033276978577468) (lf 4765048839)) (node (lf 56628003266567) (lf 109961363521552) (lf 56628003266567) (lf 56628003266567)) (node (lf 113813212455051) (lf 963882483865796684) (lf 113813212455051) (lf 113813212455051)) (node (lf 1621361843598311524) (lf 6567806576947399835656) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 5301739535) (lf 3178813) (lf 5301739535) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 10200924184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092566125265038) (lf 1004418174752014344) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255332435) (lf 7453367388276404027404) (lf 8255332435) (lf 8255332435))) (node (node (lf 1677910023) (lf 3260771) (lf 1677910023) (lf 1677910023)) (node (lf 1405189058262908952) (lf 100066027552796) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 135804116164807) (lf 12617244732) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621122649) (lf 127554758180906) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10477894764999764770828) (lf 918823944382414872) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953940561512599404548) (lf 8265069185507607035956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12987084341976450662432) (lf 1044943972181205062) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445872513900345131196) (lf 134156257230956) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1188959098322862084) (lf 3375389) (lf 1044943972181147718) (lf 1188959098322862084)) (node (lf 1908921) (lf 927840484519739408) (lf 1908921) (lf 1908921)) (node (lf 42336231399437) (lf 8043708269816829296716) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 7305757404690416893960) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389081661512712200) (lf 3162443) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11363716799950764785684) (lf 7896026202248525037592) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 123709085573321) (lf 1004417075508805644) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727329415221) (lf 101165002326036) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7896026202252887867526) (lf 3457393) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 67623924883483) (lf 9150503880653881835548) (lf 67623924883483) (lf 67623924883483)) (node (lf 1549304248486510616) (lf 14093639762) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 136905641238713) (lf 108863999754296) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537312397) (lf 12080021539) (lf 10537312397) (lf 10537312397)) (node (lf 56630151012359) (lf 8265069186607118663734) (lf 56630151012359) (lf 56630151012359)) (node (lf 1892581) (lf 1062963868517261392) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 7748515314347014651954) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1138823) (lf 17249018081) (lf 7231970454783723536440) (lf 1138823)) (node (lf 1564827) (lf 13825065027) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 9298167921729048674362) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906709733) (lf 6567671468958578475016) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3326251) (lf 9597722763) (lf 9597722763)) (node (lf 15906349197) (lf 119860189937680) (lf 15906349197) (lf 15906349197)) (node (lf 14027432133) (lf 9298167937122211463254) (lf 14027432133) (lf 14027432133)) (node (lf 1135037413930598604) (lf 7453151215494289850380) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 29139004465171) (lf 3293523) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772796951) (lf 1117002668952191000) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309182611) (lf 891794096455729172) (lf 16309182611) (lf 16309182611)) (node (lf 16980549861) (lf 7453367392674450538516) (lf 16980549861) (lf 16980549861))) (node (node (lf 828750302635278484) (lf 3416479) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1423205656064114740) (lf 16643981358) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1794253) (lf 945847187588923430) (lf 1794253) (lf 1794253)) (node (lf 16846250203) (lf 115461874925636) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 8560226100085774745656) (lf 10000343173)) (node (lf 15100813465) (lf 927853684363739212) (lf 15100813465) (lf 15100813465)) (node (lf 1044949476249731208) (lf 136353267253326) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577798375) (lf 101164197019656) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797105876965343236) (lf 3359031) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102816619602099) (lf 1135024762163740688) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929432590) (lf 747672311309844488) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395038999380072) (lf 134149814779916) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 99516339658901) (lf 3490139) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968418967) (lf 9298275989428408090648) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254355) (lf 1098983322371915796) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130743) (lf 115459861659686) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 1597456) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 117659824472116) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 909834883244310596) (lf 1826911) (lf 1826911)) (node (lf 139105067245757) (lf 13959364688) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 11208302727) (lf 3440913) (lf 8707800054874742849596) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 981868287690473488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206509461643) (lf 1135019269706186828) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712016101) (lf 7674647250169005228040) (lf 16712016101) (lf 16712016101))) (node (node (lf 5301985295) (lf 3178821) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286643) (lf 1116976278525034520) (lf 33538930286643) (lf 33538930286643)) (node (lf 5436465229) (lf 1044940126038065160) (lf 5436465229) (lf 5436465229)) (node (lf 16846332147) (lf 7674755338759085572108) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691175943) (lf 3211625) (lf 3691175943) (lf 3691175943)) (node (lf 16711622839) (lf 113260167282716) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951430) (lf 14966882372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66527500640313) (lf 103366038880306) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10478020867438799912972) (lf 1008889885857701912) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 125907840344261) (lf 13423263798) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101206689) (lf 1004417079669555274) (lf 15101206689) (lf 15101206689)) (node (lf 1056863) (lf 7748479278952925855782) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10268778631) (lf 3522845) (lf 1044949469739286608) (lf 10268778631)) (node (lf 1400875) (lf 1008906378532012048) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 8265105227498765598796) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 7453367386077380771848) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 3293515) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025331) (lf 8264979098121896673304) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912791199944) (lf 122604942458892) (lf 114912791199944) (lf 114912791199944)) (node (lf 68727329300533) (lf 111060607123476) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 48929945346057) (lf 3178869) (lf 48929945346057) (lf 48929945346057)) (node (lf 103916399648939) (lf 8265123215508996046876) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696389844703002698) (lf 1826904) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1153058410315284664) (lf 12348751928) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270363) (lf 13087719478) (lf 270363) (lf 270363)) (node (lf 12027736546106338197510) (lf 112162668904506) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925351) (lf 122609640079442) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 891810588660383794) (lf 2056383) (lf 2056383)))))) (node (node (node (node (node (lf 286725) (lf 1958079) (lf 909824987169898546) (lf 286725)) (node (lf 778267) (lf 13087752250) (lf 778267) (lf 778267)) (node (lf 113812943986823) (lf 136351925076026) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925283) (lf 127556167467096) (lf 1925283) (lf 1925283))) (node (node (lf 13490004101) (lf 3490079) (lf 13490004101) (lf 13490004101)) (node (lf 90068884532267569981440010) (lf 1638416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124497688531337228) (lf 9298276018015710412876) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941613) (lf 936823495189987336) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3359055) (lf 10134659219) (lf 10134659219)) (node (lf 134702859493557) (lf 113259898847256) (lf 134702859493557) (lf 134702859493557)) (node (lf 63228026216531) (lf 9932890132) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250566708) (lf 129752305074196) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 31338296188937) (lf 3252619) (lf 31338296188937) (lf 31338296188937)) (node (lf 138001260109979) (lf 1008905279020367918) (lf 138001260109979) (lf 138001260109979)) (node (lf 16846119123) (lf 15838576703) (lf 16846119123) (lf 16846119123)) (node (lf 8389615731) (lf 108864268189756) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1335435) (lf 3219847) (lf 846777890921480248) (lf 1335435)) (node (lf 1564815) (lf 14631329882) (lf 1564815) (lf 1564815)) (node (lf 114912455614601) (lf 16644636792) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 630578720528236552) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3506479) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 963882476215304208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323533) (lf 122604673818632) (lf 130306155323533) (lf 130306155323533)) (node (lf 909359) (lf 97865930522636) (lf 909359) (lf 909359))) (node (node (lf 10182836931263069331474) (lf 3490135) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 30239992635415) (lf 9150503878454858579992) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728661) (lf 1004417076045676564) (lf 1728661) (lf 1728661)) (node (lf 2023543) (lf 936830092259754004) (lf 2023543) (lf 2023543))) (node (node (lf 1946378259) (lf 3359103) (lf 1946378259) (lf 1946378259)) (node (lf 12685107357) (lf 1117005965339246638) (lf 12685107357) (lf 12685107357)) (node (lf 16980336797) (lf 860290895269298232) (lf 16980336797) (lf 16980336797)) (node (lf 68727732084845) (lf 114362497499206) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 882786900221427845) (lf 3260681) (lf 1098979471933505592) (lf 882786900221427845)) (node (lf 417827) (lf 1008919577168183374) (lf 417827) (lf 417827)) (node (lf 99740291233317385855918146) (lf 138552827412566) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781959) (lf 114358336749576) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758472325) (lf 3326265) (lf 13758472325) (lf 13758472325)) (node (lf 133602810945683) (lf 1135043453861691408) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912858267791) (lf 882780300131205128) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990771) (lf 828739303156154380) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626117) (lf 3473761) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 900818891990007836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 14966669354) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 97867943788586) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 10200834072) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 918844287226576948) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 1044942872669577284) (lf 1843423) (lf 1843423)) (node (lf 141304224719037) (lf 127557442535506) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13355901063) (lf 3195157) (lf 891820484265033796) (lf 13355901063)) (node (lf 1515687) (lf 1008892084880637968) (lf 1515687) (lf 1515687)) (node (lf 8634058123378647646346) (lf 1117010368754810966) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255283307) (lf 9002812823478508863496) (lf 8255283307) (lf 8255283307))) (node (node (lf 44531361898505) (lf 3342661) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412501) (lf 7600869289869380583448) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223437) (lf 666609717040283660) (lf 6510223437) (lf 6510223437)) (node (lf 16846315731) (lf 8707800028486463782924) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282175639) (lf 3244397) (lf 12282175639) (lf 12282175639)) (node (lf 16711622809) (lf 138548935098396) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769431) (lf 13556768842) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445145505848) (lf 115460666966066) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12684861595) (lf 1008892084880695324) (lf 12684861595) (lf 12684861595)) (node (lf 15369609413) (lf 123157516910646) (lf 15369609413) (lf 15369609413)) (node (lf 942181) (lf 1062960575552520266) (lf 942181) (lf 942181)) (node (lf 974943) (lf 7674647268860702900266) (lf 974943) (lf 974943))))) (node (node (node (node (lf 155659) (lf 1056893) (lf 936846584934170674) (lf 155659)) (node (lf 1319067) (lf 1638595) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 8265060181606887161914) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 129757338239064) (lf 1876069) (lf 1876069))) (node (node (lf 1812045835) (lf 3227943) (lf 1812045835) (lf 1812045835)) (node (lf 1053944578863022218) (lf 14630469648) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912724082829) (lf 9150593980134220103758) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 9002956938666584981512) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161207443) (lf 3539279) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520925874) (lf 136349643374616) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12470512451469747699730) (lf 1004396185324437524) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664576181) (lf 7231925398996240449556) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84122774184073) (lf 3449251) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 109963645501486) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16846119067) (lf 16376127604) (lf 16846119067) (lf 16846119067)) (node (lf 8255332411) (lf 12617187388) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 872488965) (lf 3285391) (lf 7453367412465659838520) (lf 872488965)) (node (lf 2214830097) (lf 16644595832) (lf 2214830097) (lf 2214830097)) (node (lf 128106595131529) (lf 119860458373196) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986815079) (lf 7231790284410349322248) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3227955) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30240126951443) (lf 963883575726948368) (lf 30240126951443) (lf 30240126951443)) (node (lf 15906480269) (lf 14965997631) (lf 15906480269) (lf 15906480269)) (node (lf 131407344877774) (lf 108861046964236) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 86321931657363) (lf 3227993) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 8265105198911463276568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2007237) (lf 105013293285396) (lf 2007237) (lf 2007237)) (node (lf 7986896983) (lf 93469628776486) (lf 7986896983) (lf 7986896983))) (node (node (lf 3959644179) (lf 3473791) (lf 3959644179) (lf 3959644179)) (node (lf 16980091037) (lf 6863008549512073887796) (lf 16980091037) (lf 16980091037)) (node (lf 16980385997) (lf 1044940129259290680) (lf 16980385997) (lf 16980385997)) (node (lf 68727329366077) (lf 134153707094086) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617319431) (lf 3178765) (lf 9002893916859104002108) (lf 2617319431)) (node (lf 1368103) (lf 1117015863829921888) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 138553498501216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908841) (lf 129751499767816) (lf 1908841) (lf 1908841))) (node (node (lf 1140973579) (lf 3473723) (lf 1140973579) (lf 1140973579)) (node (lf 133603213598867) (lf 8043483061248158040088) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092566125297862) (lf 936823495659749384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679219) (lf 8560136003903971360780) (lf 7852679219) (lf 7852679219))) (node (node (lf 6641530511650192507012) (lf 3162467) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524279136281) (lf 8043591149838238384156) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038939215151126) (lf 12348809272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393817) (lf 111062083518506) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 18143888187405) (lf 109961363611672) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1135017069340753972) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 945864779774967878) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 16375513176) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13745036271623) (lf 3326229) (lf 936856480538820676) (lf 13745036271623)) (node (lf 15637880999) (lf 12080021520) (lf 15637880999) (lf 15637880999)) (node (lf 59928820162635) (lf 1135030264822464608) (lf 59928820162635) (lf 59928820162635)) (node (lf 8255266891) (lf 7674674271766769500168) (lf 8255266891) (lf 8255266891))) (node (node (lf 10035389073414974177288) (lf 3260743) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325524299797) (lf 100065759117336) (lf 64325524299797) (lf 64325524299797)) (node (lf 12396644407632502292496) (lf 882782499154460684) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007157) (lf 91269397528596) (lf 2007157) (lf 2007157))) (node (node (lf 12282159239) (lf 3375473) (lf 12282159239) (lf 12282159239)) (node (lf 33539064422427) (lf 1008916278163537948) (lf 33539064422427) (lf 33539064422427)) (node (lf 1549304248956297302) (lf 13959422032) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905775456441) (lf 134152364916786) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805813389) (lf 548910) (lf 10805813389) (lf 10805813389)) (node (lf 1630279) (lf 963880283634581558) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 1004418179583852624) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 6936804531906789441586) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1138821) (lf 1056865) (lf 8560235103986494619698) (lf 1138821)) (node (lf 1826977) (lf 13691805772) (lf 1826977) (lf 1826977)) (node (lf 7896134315035445444742) (lf 9298122885732774887482) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852630117) (lf 1099008066416705644) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885902347) (lf 3195179) (lf 2885902347) (lf 2885902347)) (node (lf 1548429) (lf 112163608428560) (lf 1548429) (lf 1548429)) (node (lf 15906480331) (lf 9150566962934502342742) (lf 15906480331) (lf 15906480331)) (node (lf 16980484325) (lf 81373255860236) (lf 16980484325) (lf 16980484325))) (node (node (lf 7748434236364146507923) (lf 3195219) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675520925844) (lf 963880281621315608) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14430134419) (lf 860290892853379092) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 7231970434992514236436) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715094446217) (lf 3219847) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860085) (lf 14362001454) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101288653) (lf 882796792805621798) (lf 15101288653) (lf 15101288653)) (node (lf 16980598971) (lf 108864805060676) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 7674755362948341383224) (lf 4630618117)) (node (lf 6509830161) (lf 123158725419104) (lf 6509830161) (lf 6509830161)) (node (lf 8560226109437932765320) (lf 117661569302606) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798631) (lf 91268592222216) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944059559941) (lf 3375413) (lf 15944059559941) (lf 15944059559941)) (node (lf 63225878437907) (lf 981902372551442448) (lf 63225878437907) (lf 63225878437907)) (node (lf 61028197556295) (lf 12818907144) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315726417) (lf 9395961868) (lf 7315726417) (lf 7315726417))) (node (node (lf 10537312403) (lf 3359067) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669491) (lf 9150566928849641881624) (lf 135802102669491) (lf 135802102669491)) (node (lf 134154513055892) (lf 1044916484390510612) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712130803) (lf 107763280150566) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 89620398407696) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 13423247412) (lf 516151) (lf 516151)) (node (lf 1679517) (lf 891817742196850748) (lf 1679517) (lf 1679517)) (node (lf 14020102025499227553852) (lf 129755928952906) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 79187223900077411688054791) (lf 3326221) (lf 9002920938456868274236) (lf 79187223900077411688054791)) (node (lf 56628540137479) (lf 918817891967762448) (lf 56628540137479) (lf 56628540137479)) (node (lf 129206375243915) (lf 981896882375311436) (lf 129206375243915) (lf 129206375243915)) (node (lf 16712016103) (lf 7305676339897124077576) (lf 16712016103) (lf 16712016103))) (node (node (lf 5301723147) (lf 3326269) (lf 5301723147) (lf 5301723147)) (node (lf 8929061900174174208146) (lf 109961363701784) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8781650092016033906830) (lf 105012487979016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 7674728317161321299980) (lf 8255332403) (lf 8255332403))) (node (node (lf 3691192343) (lf 3309923) (lf 3691192343) (lf 3691192343)) (node (lf 12416639157) (lf 102265050841116) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 14966816828) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077785) (lf 129753781469226) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10478020867438799962132) (lf 918841536568459288) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1459221259480481796) (lf 8265105214304626065460) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 12987084341976450596896) (lf 1062958370959122502) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056891) (lf 6936804525309719674918) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1188963496369373188) (lf 3391773) (lf 936859779073704010) (lf 1188963496369373188)) (node (lf 1908873) (lf 963869282075574288) (lf 1908873) (lf 1908873)) (node (lf 59928551710733) (lf 8265069198701746569292) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 7748479262460251439112) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (node (lf 11363716799950966136852) (lf 9150404799263056248856) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 123709085556937) (lf 945832893937762316) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727597867109) (lf 103364025614356) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 8265069172313467502620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1549304248956297240) (lf 14966997074) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 141303956185273) (lf 111063023042616) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12684861589) (lf 12080930868) (lf 12684861589) (lf 12684861589)) (node (lf 56630687883271) (lf 8265105215404137693238) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925349) (lf 1062972121565462608) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 7453376416366379712562) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204359) (lf 141304157634784) (lf 7305757431078695960632) (lf 1204359)) (node (lf 1826971) (lf 13826023502) (lf 1826971) (lf 1826971)) (node (lf 114912455614661) (lf 13691846732) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 6789032397843495747592) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403029131) (lf 3359023) (lf 10403029131) (lf 10403029131)) (node (lf 129754989936780) (lf 123158724870160) (lf 129754989936780) (lf 129754989936780)) (node (lf 130306155323589) (lf 9298276023513268551766) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 666609716570521612) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496389) (lf 3342675) (lf 15944596496389) (lf 15944596496389)) (node (lf 65424767508531) (lf 7600977376260437671960) (lf 65424767508531) (lf 65424767508531)) (node (lf 133605361377491) (lf 1004411578487455764) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664461493) (lf 7748515297854340235284) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 828746454143238280) (lf 3441021) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11658900734477227950108) (lf 16912449582) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 2072795) (lf 1044926379995160614) (lf 2072795) (lf 2072795)) (node (lf 16846250171) (lf 13154058308) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221568645) (lf 3408135) (lf 8707800052675719594040) (lf 13221568645)) (node (lf 123156108116120) (lf 963882476215304227) (lf 123156108116120) (lf 123156108116120)) (node (lf 1663051) (lf 138552290541646) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 103363220307976) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797112474035109892) (lf 3424567) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 100617462112403) (lf 1008926169741606928) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858300615) (lf 860285394489851912) (lf 114912858300615) (lf 114912858300615)) (node (lf 1657385143260479568) (lf 6936804511016068513804) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10537345173) (lf 3318163) (lf 10537345173) (lf 10537345173)) (node (lf 7010591510958326464662) (lf 810733698323693596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106587159) (lf 1099000914557960212) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880279) (lf 11140792358) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 13423108112) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 119858847760436) (lf 565315) (lf 565315)) (node (lf 794719) (lf 936856481008582724) (lf 794719) (lf 794719)) (node (lf 16980599021) (lf 127557308317776) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 9002947960054632546364) (lf 13355786375)) (node (lf 12282290311) (lf 1008889885857349648) (lf 12282290311) (lf 12282290311)) (node (lf 129207314768011) (lf 963883583377424462) (lf 129207314768011) (lf 129207314768011)) (node (lf 15638241481) (lf 7748434226463977652232) (lf 15638241481) (lf 15638241481))) (node (node (lf 13892706443) (lf 3195205) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 6715425574329711493144) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523155985) (lf 1044909887320743944) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662547) (lf 909804096448970764) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838659591) (lf 3260777) (lf 5838659591) (lf 5838659591)) (node (lf 136901614297241) (lf 117658213859356) (lf 136901614297241) (lf 136901614297241)) (node (lf 999917328870719638) (lf 13289119814) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950943320) (lf 107764085456946) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86322065875085) (lf 1116976278524944408) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342661) (lf 112162400469046) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345375905) (lf 945866978798223434) (lf 141302345375905) (lf 141302345375905)) (node (lf 1007735) (lf 846767995316830246) (lf 1007735) (lf 1007735)))) (node (node (node (lf 110511187370119) (lf 3359007) (lf 1062963868517204048) (lf 110511187370119)) (node (lf 58827831894059) (lf 1135007169977434128) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551661581) (lf 9150548943038434689100) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250187) (lf 8707745983091911983112) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570207763) (lf 3342667) (lf 5570207763) (lf 5570207763)) (node (lf 103915996995733) (lf 9150422813661565763608) (lf 103915996995733) (lf 103915996995733)) (node (lf 123159329751244) (lf 1044912086343999500) (lf 123159329751244) (lf 123159329751244)) (node (lf 13724936103172250681444) (lf 114359142055956) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 18143619751945) (lf 3195253) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399648923) (lf 837768490630152238) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765570287405265141786) (lf 15570108479) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1121531563521933496) (lf 127555697705016) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 270351) (lf 1008906383028650038) (lf 270351) (lf 270351)) (node (lf 12027736550504384708614) (lf 113262180548666) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990887) (lf 1044950569250971730) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 8560181060790966075442) (lf 2023663) (lf 2023663)))))))
set_option maxRecDepth 524288 in
private def p42920 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x438e37487a105ad436e07f812aa19f1d1c0b98560a19708c410685d510fe26a44a050b1878a1b3407f85109eaf1ed4079899b133a216a435c96d10d527ce1068939133a220247ec8f5132a213a475c76b0ee22022446c04307d921ce439894b1321222e1db81570e5a0cc43b388bd135226222f0c5c70bc120ce1e58832907320e40ca814e907309641148191029d20ce34180ad08c920ae0c4875b14c1209e3cf838a84b304240838228800f001c86a8259053600c42988f0684b3435401990ea81cf22ac4ca897c80131954419888a800f096406980e700e20354018802d0012001486a800710720f1c8588eff094227cc14980c11de2439c44b8899104e20ac44688eb123223f48718eef1df60924034841f0c9600ac1f6841b0c4e145c29c8f091e021b3428749f380620a4c77889f321ce3d5c77d50b1800e14c441c508b878e107c25f83ed0bee11927abcf5721c527ce20f8b42800f27cc01684ab000e433c86d90cb21152b5e0ef81e9018208a40838ad6800f00b41e38007219e0fb48588fbf08423e9a858d0cb083e3eaa845c26b1e7527ce0198f9b1f4227cc8584ad78492032c01581df211527ce01980311df201b401680071f2e0f24212827513e62d0c56b81e9018243d685281a0a16309ac79b508b83d2422a84dc24d0606426a449c009000642c2269c5cd09a520de41b8892800f002400380010c72096c1fe90f3912223c649f88f0a1e31fac36189a721df26a44b750c7932a23d27abc66d112d23a641188e891fb001c000863304b522c64748833932a256a12cc0d301ce035410281ff006600bc018802d0012001c00181c721aa431c12c90ef0196028405188b11eae19c4141889b106623f422581d5090e21e4481c977120543be25684a11f813d5e14d8fb691630a6c7ab425984b2435425590c684b343540e3802d0196028400e88b1218e0f1c12c80d301ce01c406a803121de3bfc7788eef21ce225444b8823104e24ac47590e31df6107c325841b0a0614e42e785711e053d3e33586691e9d43be29890c6a1db265444a50c7a1aa00cc86390eb85363e8a863c0d31162435441cc03300623be4863883921ce2254411895b12fa43ac2998fa4a1d718443d790d90eae3e7a874c66d11ed235633588d4a1cf001c001866b050543960b48228918f20dc4634fed8cd619a47f6491b905e246a871c0090002438631883fca1bf19544aec82712b9436632a85ed0dfd22c607390d91161437631090caa1b34354018802d219e436c86585311dfd433e018862121b122c612c80331e6e09ac7d048ad905e22c2336c82711d509660e380d301ce00cc018802d000e000412c866d0c66096c445882312b6435441c88ad0942032c0508ef105363d5c30885350caa128406580a11eb21d5c7a950b18cd2112a336c033005a435433688390c42432c456c2931ea120e61498f4c8cdb0a4c7aa4281911a265c456425981a6039c10281ff005e00c4003800300020964319825b11162234411882712b6225c14185e50cd619b432a88130d8225c441c887703a9096606980e701aa00cc0168009000e000c000828121aa096486d90cf078e432c14d8fc10cd60a0c44b889b104e20cc44688fd04b618e47d3842107da11ac24a90b0a19f00cc003800300023e6c14d8fa30cd60a0c44b8827111a096c31c8f97084a2e4246ac9650d2109660198031000e000c00085f90bf6436c310861d219e3d7c77c90c71f46042c33587af0506225444b8823104e2354446825906320b5416c82db06d60e7286dc03300623e8486cc5311e09435e22590c311354356019802f00623a5c2988eaca1a71a44868c8f5132a2592864c80f0d8542f64cb888c8503034c07380d5006600b4004800700060004864825b111a22444138833112e23dc478828107fa0db485e90c5218e188486590cd852e3e2a864c033006200b40038005000600042f585ed0c720a0c44b88991136209c4158833111a22bc47e8259063642f4864836d05760b9486690cf21a2432c77f85351f85432e1e3842b2195434613a8f72a19f187c3108fa4a19b3e8478285351fa5432686490c4a19712841f650c9852e09d47b850c7852e3e12862c2971f2142f6019802f005a002400190bd1d5a3acc75c8eaf218a0f1c212866b07da11ac244844b1d6142c622590b0a18b42f47568eb31d723abc75d83c7084a127c1f650c3906623f2860c88d132e225a85fc8130ec542f675686211d7142ee4ca888aa173259c41589810e0942de45790b5930e2262859c6330ca942c67d884a11f3142be07a90ad928e42ae4bb885ea15305b40b8802aa14f05bc0b5802aa14b05940b1802aa147034c079483d919226a44cc483b8d4e139c40b85c101a608dc2eb8941128e20f441d893710be25d42c180f108ee1b02850c2fb02160b5284fd09f06a20d34577509f97d20d2c587509d883613c420e509b82161b8416a5095964e320c2b48c7e8c03180481c847f205d180623b84752069008e12480230c020992849c2490bfe0b2c1325091a122425484950999ef23e2c16e8f64a12b42547ca50978fea1fb4144838ea123424417582dd1edd42561708f5ca1273dc4848cf8305ca3d6a847cc5909da2a5a846c06121170194114508986b6059c0cf43d3877e0f4a843d087211200bc74b50899c56421e01880351c35) (q (ReplayFast.packedGroup 6 0x241e4d48906919326a446448bd935222f24b6c96d130524c64b6893091f3261c47c4853930e214a496c997125924464cb8910910f26544434821932a208248ac99512291fae4d787ea92b326cc3f5495793561faa4aac9b10fd5254e4d687ea92a3269c3f545f392aa17ca4a7c9530be522264a885f2910f253c2f9488592b217ca441c9570be50836443820c90ff2214106484d9112083241fc883041920d643f820c8137213404d4057907e015a009c835002520c64188012905b20b400948299052004a412c82500252086410801290ef08c42df85d71286267443b81ab03ae266c3c587b5128226a446482e706ed0dee1da837a86ef0ed41bb4379876a0de22c0c5c10b01152e2e1854a8a9f170c2a745538b86154a2a6c5c30a9915462e18550897b171425e444987861122226c3c30899111e1e184468a230f1428845d58b7e17522e8c5bf0ba1174e2df85d2a30f0eec8c3514f8b96453a8bcc24b22f145c61dd9170a27708dc89d51458ce24512894c3cb225144ae1e5912aa2631bac89851178796445a873c3bf21cd438e12690e2a22b0ed488a4edd87963b72885c3c1221544461e39110911b0f1c44648278776209a26bc5cd09ad0fb61e383ec88d30f2c23444638796118a230c3cb08c1428612690a089a3173426844cf8b9a133a26ac5cd09a90d061de8340868b0ef41a24347877a0d1a1c8c3bb07210e2e1dd838a87130eec1c4426584920992168c24d05a10b5612682d48a430f34290441b8792106a2b2c5cb0ac9158e2e585628ac3172c2b0433f877a0cfa1a1c3bd06850b6612682d885a7093416942d7849a0b5a147c24b051d10761e4841c88330f2420c44158792105220bc3c9082d11961e5846488cf0f2c233455d8b9615722afc5cb0abd164e2e48592a3230f248c8518d86be4632867c5cb219d443e126910ea1f30ef487c50dd808643728d9c61f0e4946c60c591af928a21c64c78870a35b04fc0cd4881910208328d5c03907ad46a609591a7a2820f5a8d2c0ff2301468e2ff8724924f252c49348bf931e22fa073c0e7057146860db81faa33f1c0c8cec3d7233723944c2519981fa46028cbc86d1309465611e81a0a32701740348438a32301a4325841ca31f09343cb879305b10f5e1df83d6a31b0ef439e816706852a962738aa4a12f06fc84b517d82d245f28c5c1ab03ad4626118894d03ae21f646d887ca30f1e5c1c545d98b7e17628c2c3bd02ce0cfa8c1c945131b263c4c65181877e00e4094914107ad45fe0da80c103f545f62e587430812158a8bdc439087a12fc20e4b27964e02e4530517987961a0c306438d87760e328bbc20f043206628bac66b012217cc1418959113b236444e46498c92191440442b9848e0ae28b9c239033145c63cb838ca2df18c4028916d8caa45ae03b90ef92c2212649f8848913f43bc44f516981a60aa231bc6370da60ca42f9825d106e25621c7c3bb071d459e1dd8797071d455e40686f90f6902ee048866b0176455c8b051658c2a19528b1c53b0ae9458612280910509457e21e8439098a10728aec43d213a10e274fc56b0ad231b274cce9f0312060c74c4e9f9d8e060474f515b8c2a0f5a8acc09108ee435a89bc66b048a024489b828522af43b44275155a13e45545d8834f1785455684f8ae0a2a71fdc3f68780a2a3203c3da514f82d215828a6c3bb0dba1b841c850d7878619c486b9144a29700dc1ea5149841e08640cd514787761b74370838aa28b091404c8284904711fc30c866b077e091404880371045239649f88e4a287083c10c81a090db24fc436514191ce21be46c886ea27f17f42ff87a2913317dc2fc87a290bf13b411b88170b7e1a9c1dc80d306d625044a389a912ee21fc44f89a710be25d489e82a901e203cc36086c304fa18cc0278091005e19ac30882851136226449f89871062254c44780130be609740ad8731041a1fac0d28785071d44f635383b901a60a9a4b8c80f0f121a3c3db86c1133626744b8513b8b7e205c27685d695af03240608ad700c200aa89cc3bf08f20f5630c83d4a26f024488351038c2e440a89ad069103220223bbc3c90b9a172c20e476f8ede1ddc4045133830604a2455c9951155068e7d186171f49067e0cf8211034544c608a8520865f0edc197512f9086237a896c03307a93f9e12282471fcd0b3601590a7059a0d0a895c0a308c544a60dc81b508c52a9627684e11549449e4d4889ea24b16fc2eb81d52247250c890c99d10ed447e0b481a0a23b205c2df86a5097a41e63619071a1de241a834c7950f261832773c67b0d5d3b7605184649daf3b748388ed720d13b7676e847508e63b9a76ed07908fe3b7288dc20501e144660d685829daf11dc2398ed6a22f028c23349499296252288ac79103620dda889c5c907761e844045111808a0fb2887c6eb022a0b52880c5f322021a42886c2e701fa04aa885c63900aa0ffa421c99710851e0e01d80ca8eff1e0c3f7877ea21301040fa80caa20f00bc23e80eb0179441647488dc87a30efc1e851038f5e1a42880c965132a253a1ecc3bf07b143fe11c819ca1fb0f5434890fb91c2259e4c38966912b1ebc382482f905e260c3824823850a225441188dd07b143e63a38173068543de04f90f691eb23d44ca88dca1ef007400b809d011643ae0c9818f0451439e30d803907b1) (ReplayFast.packedGroup 6 0xcc639a816106614b760ac872b0a9d4b6e45f88cca5b30aac3778314a4030e649004c9f8ada15a464f52d7a14e00ac15f8342a5ab0b0c1c652d38e5a0d3c3b04c6389c2318a968c157259f1cb419852cd96364b2e74f8c64a59305cc2b252c78f1247da962d2c318ce15b458b52c38ace15a458e52c18e561d8a83dc1b303f5044e2b69094821f044c0878228a0e7146c2dd4eeba0f63bac23a9072a57f144c2ae52bd827200aa0c6c815046a15b40c652bb836e0e8c0fd52b9a5722b0c26d8ab2a57313a426f8c8ea56f0eec0db8228a47b06dc1c75093a12648f295ad2b509da139464752b59586138455951e981be47a2940c16125014ace2768c6ca5630b6c9479090a4bb49741ec48a191422b0c2738aaa914313b42758c8286f744f4450837aa55f08bc40780b9248d48de4a89236a23708bc430887b22354aae05c822f09d24aaa956c0d5045e138c955d21d255342b407848c182c21cd410688c1065d4a9e0998143005548ee91d80f0a54b144c2b052a38c461c92950c04f04b94a7e090822d03ad4a763c487b6a4e749cc0eb529b807a022a94cc16b067d4a5e4858946a52b0cfc3a082d6a52703240fd5291855a4452943c161250d4a3e08582d0a51b05cc2b1528b82d2158a944c5d5237746ec3da52878b860ed439a82ad250b0cbc4618958a50703540698ba6a3ef20448fb52818e6a0cba93fc9410bad467e8cf81a1033e050c852519f80fa020c852919ea4fb007c0a7527b82c21cd48a5527980da03ca93bd1cd01e530663c58789183149d68ff81d8a493449c49b9249227949ce43d88d09143232c450520183561e2c90081d8a4e3013c319915aa4df0aac1a1526d92ba2222935c221068949a628990cea4cf06bc1bb5265817a498e42b88e6a4c30a14027925f9062226a92ec65524b7257446f52598f3e0a2c1c75229877648a292bc03d22d200aa92ac647083514fe46c81ad0f12083429f8580a4a7059c0ce524585124912928c9231289493e2018432a49b24e44a1524b81aa03c2924c9950b05491e347921ea48b0b2401552438dca1d22920c9490bad22b60aa8153057222b441650e58356439291fc1b3036a00aa872c39921c948f619c82d4a47742ac43f52399272242291bc96f0d8148d611c813f033948ce07890ab128e44ea41dc1b10f2220ea4b5c85712d548c62208907097548be39f8808a45b1104915c6a9097548a63cd838d244f1b9440452258d520a9a911c037017d48863cf838ea43f034c3539132a43b20442eb521b90be44ea90cc27d227943963c583788277172c872412f827604bc015521787b610f28eac13f033d46be8ea86c0831b17648d7818ca37b205c8de913aa42b449c42c521384420662908c7910882160a907d0a70689483606e84bca4171e842c952098a26164a903c73502c21542902c1670685476e35291daa407010406551ed8d1e203c0d6878908821edc8f685829103448444052018f6e47fe43e89a4a38f07648e380f0a3fb0f6c25851fb842608840cd51f982ce0d128fbd1bd0bad446e88d81d8a3eb18fc26751f38d4a12ea8f8c64b083547be3c48582a3db23644d151e1846247828f5c86f126947a622a80aea3cf100c26847db88061354362c7ff0ac51afe36287db0d7d479611885d6a3c71edc3f086c0a3c344ec89181d8a3bf20844328128a3bb252445351db81aa12ea8ecd0ab01e5475e0ec91230bad47568e785d8a3a711dc07a51d18bae473e4a48978a39b241c42c51cb8d520aa28e4d12d0d85471e8558878a38b246c47151c38f1216028e0c4751f3546fe11081a0a37b1edc8ddc983128546e689d91b7a15a03ca8dac8e5110546b644e8884a33f00ac8bdc133033945d641a8940a2d3016402d8228a2b720c444150af89da42bc89d514b841a2552899c0f10d8244b6431897aa24b186c8cf511d8a4e433a88cc239235944362018562a1fb1e244bb50e181aa03ca86cc1730e8e433c28a8347022a0b5a86bc8110ba9432e469894ca13b045437582d6a1171ed430b87b690bf0eec42f4ad780822b5a4d9c3cb22f526c61229174859b0ef416649af8b7e432a4d6c3bf21f926ae30990d88c6f090c31b49a9846244924d3c0312265222e1a7888a933b138488e499b88fe452a4cbc03322b5265604c90d6931f0ee48b443d5877e0f524c3c3bf225925de2e0911892970f04870493f8072443249ec48921150a9e1dc82a6850b09141424287848a0a1a141c2450505113e1e1844e8baf16fc2eb43f987820fe21ffc3c107fd0cc61db833084bb090c12e425b8486096a154c3b90551112e1e1844a854b0ee415242bb848e0aea46dc3c92139143e1e2850e87f70f041fd43fd87820ff2200c3c10801142e1e2850a8a1b0f14286457f8b8215fa2c1c5c10b0512ee2e284ba8afb17042be484d91b6213204dc8db0135234e46d88d29187236c46148a991b622a2431c8db10c508364a5820c90f7252c43d490592962412486c94b121923664a5893c90c3252c430401391b2004a46bc8d911ad215e46c88569097236442548b591b222d2418c93f106124ce49f893290ab24fc42a491d927e24724bac97712e9242e4bb890a914b25dc45248b9931e22e2491c98f1245260e4ce899a9273267449c4901933a2402465c99d119525464d48950906b26a441a4937935224da490c9a91241))) (q (ReplayFast.packedGroup 6 0x1fd440182670ef5465e02880769957181439246d39ab20b6c9a88e07077a357c6a48cab1a9a09b465b803300a2465c6c786cf05ce0b946828d530da61e941eb88e711c6212c4b680770dfe4c1e0bb93068da70eec369519785b64d446a48cab1a9a425468282e30532354a84acd791c0e357c1368cb700a200cc6c0863107ae237429688e91ae614ec1ff4cab85b60eec17082df05ba363c6828d530f9e1b4e0fb83b0876735649a28e07212a357c6c48d810d9e09a465b8cab0c62091c1df83b30da6359469a8d450cd6465c4415095a68a36047038d5f1a92362498e8631077e0eec1de8d730d9a425413285fd0bfe0b64012810b051e34146a28039048a19ac8da83d6a12b0efc1dd83bd0092007400f805d05b232dc3028997051e23746a2824521294d161dd83bd268a35249a9801f05b21b846c75353a6a635249aa8d58a6af01440c08076a6ab0eec1de82650bfe0b6408580f705b6363c68282fd230235340c09346a6a735249a8c3bb077a4d3e16982d10bfe007c1325345a68a36029a6c0a1051d4d2e2fe862b1dba12cc1fe5349812202f29a2d345268f09a465b53459c0e363c6af83b31ab232ac6c486d3268a3592369c0330c6201441e0824708e619a41ec88dd11ce237c474888710961b4a9a2c6310782091c69a8d450cd6465c441933d8db24cee2928d72a4db17f4132519780664bf269ac3bb0daf1a0c056828e8da725744a583ff0db21b5c36980770caa1a9496e8813124e255258ecb1d07c234d284ac6310782425269acd41163a18843138d351af142564748887129619c433584b308ca379a708c6cf1b5b49b432a4d359c0e200c11185631abe36b43fa88030ef2319c29d8d349a7b19ac4434d358a4635ca089cb2518fa044c5904d2984d6350265fc67108952fce65f8bf299cb0b6c1694cd780623412592c539212a159c2b58b2499a317f42324cbf869e30ca658c0fd05ce34bc8cb89a6963b350458e83ed04d24cec2158531267a34a46588cdd19ae32fc2978ce4997f18c430987570caa256c4af891512da34bc65f931d19a214ec07f86cd0a1d34be30982e71c2134a658e83ed04d24cec215853100a214bc9a28d351a5e34f431886130eae19544ad88e907fe14ec2918d28a68b35e46c0803103064cdc6c74dad84ce36b29a1c3ff0bda143a9a0c50f267f246c477533d9a82381c6af533b9c0e09ac21d53398ad615b455c4abb957629842b48ac2a66f184c3ab916ea66b0b446a44e158b8a03741064b1d877a0054022803f07c609943208d05163a32da708c6cf26452c7611187f5042a200c297819b0ef236046bc8d8f03061d5c58e4e07877a36be325806904c936b66d68daf1c221d647034daf8eba1d6c70a4dad9b5a36bc3ab8db4a66719dc88b533181164cbe00e80caa65b062403b532b8c620fe2994c585222d4c9e02f841a889b0264338844ca64b024c05f53238eae1c0a990cb8b069e2b5298fc3990cdd4c761dd83bd2637045437582d8a63319dc34e5317885e4c5601f83eca6270a5c18b531191522562987c129232e1c0a986c6e105a54c2e04880bea61319ac8b053078e960da2982c631260701441ff53018fea200c3c052ff8c62459297ec8e507ad4bee31f841aa5f31b64082850ea5ef061409452f38d4e1b0296ec56b25b94a4e1da878b12a149e6109821b252549265db839717f5489e9138c6109ca2a7a913c4ed09c22a628e9c6e9244d28163c587b6940302e411781d88fd3189c446466f8dde474c5ab92f3180e19bc6028a810b5630242ca8c030f1220342d48bfd09d61a3c3d889a112ea1b043538b8c8cdf474c5ab92f3180e14bc3778a051402173c11888150cde2ff42da859d1812300c1cd81ad0f122a0489d84ed128a25044a18947131a241c49b8983215625d44bb85810f6210fc343924917fe1a9406a8445097a0fbc93c84b1016226a407680ff00621fa402891dea4f32a045ff80d50d4a1404361864f24f210e2924d13b128212cc9248b8c8cdf19bc54052f58cf21a72978c2190b2548ae06e922aa5df246c2f94c0182d2066a337c46b23a62d5c9798c07102a08c42e785250a5e1bbc05c84e90bae25144c6866f0e42167c5da8c03035a4bbc4d48af905d24bc43b187610ace193c5fd8c0102d2157c044840309fe10f2337cb57046220542eb894712ea250c4c1890108d6173c5028a01181216ec34787b1090a121c3c287e10cde1e1c21f86bb0b26194c32881a5110e26a446e91aaa5e71c4c38d8c0907362ed2978c7270e56453c60047e98ada26a40c081790ec61fa44d752ef8b9e2d5c2bc81ad0b761c843898bb5180e048440a89a8a3a71bbc2d685b90b4216dc6028c0918062ff4408878923a608ac97751d38b7230242d08c030f1216b460288110b6e2ff437791d315f208d4977ca8109d248744a189830d1e1ec28e9c5b91812168460185b717fa14cc1c986ef25e24bcc036878910224bbc90e89411286251c49b898321561ec454091d3016203b40698b8ca3a701b40fd81a523a6160a979c4e915014bc629983931406281c8a4819b03f645fc06290a4a5df08dc54051bb8f122044118921d073646ea976c04f006601dc89783d2a5d72064389877ca513204494452e9903a1df2973c1ab0f160dda972c3a922cd4b8e3a28346a5c320742f085a909f94b7e11b84e32495) (q (ReplayFast.packedGroup 6 0x106400e8464a667105420e805f0879434e049866908ee434c225531f851206fc1c450b984f2067270ac96d057624fc6a0c3990e0934063898368976711cc6804baf820a1b642884b7f9c2a25524b4c4730cd21a42459c18300ed22be00782ba8bd317a46a48d5919d225a46a6937b115e2ecc6828d5305c603f46ac83bf00460eec1de88b31a8a0db45bf8baf04a609d4139935f1b0232dc4cb918111be05dc4ae83690e961952459cd5305c603f41df8d351a824d3498f8d651b1219946c784730c321b3c4594bb38bd24dec6a48bb31aa60b949a84bb3a6f6354c2f48d491ab233a44b488af052635141b683bb176922ce01182430ffa1fd41de86ef0f5e1f545c4910104a62eca457cd531a9a352416d933b1a0a0c246c7861b0d9e22bc6a28d351a824d346b28d890cca11cc3d790b9220522be6a683091b1e186c16d8d53115e04149a248af86da1b3c15d88b3115e22ac48e90b512fa1c143d78d89228a359499985790b0a14446b9533b9a92046499d8314a65312649944885857622d4442533ba67a354c16d80fd263e35141b68039057622d49c3933aa63f34d46a0934d1aca362433284730c324c7a9c3c8e7123e143c288857927160f54235847908e635b46b2912b097e35e429d8d5ea6f70a5c67452fd897e028c2c284629c070ef45d849699a9233a44b486191b1235046a2802306360eec1de8bdb06da0a746a949699a9225a46748d0525fa14cc6c78e03268b149c6b94e038d9e008c18d81051c054bf616e93909c070ae4455897d0e061d6c6bc49699a92008c18d80fd00720b7c4b48d73270e04a443288ab05721b3c2928d8e92d30b7c01c80fd00460c6c36c82b925fa22ca2f4c3bb077a17a46ac8ce926f60b6c4b48d8f06061b841808d0505b2380c00c8025053634146a982931a8a00e46c4866b263e11ac8d3812b038e032a98fc03907760f6447388e110de259c095931f0d2125a6674938b263a35cc2f48ce926f60b6c6ac8969268a34149c4889527214e2601c919c930320844324969a71618149a68d450bf217fc98e8d730d9a19ac4c0800526d6341417f8d530f5e4bf44b449818c0a4d346a2866b0bf217fc98e8d730d9a0b6c9c68d0505fe354c3d7870512d2260448e89670a22440c2bc846b27114e36302931d1ae61b3416d938d130a4e4c382538d8d9a4e329c9c7af27230a5c6a9537ba63a0eec1de82d1251e0b4c07b80250bfe1b1c30285f90dc20a3c6a2937b272207e41d853919b1e35cc6ac8d050f4a0a746c4866b12d24e36472938d08d6439a4b4c3bf0046090c4b4898511061a4437f86390c6611e43a58d5f1b0235b49c7c4250cc54e3648e88e50a22439c2bc938988e6445c6b2537b9b1e34146a9938926f64e2e14d8d88a7131ff43fa829b0fa94dee17787af178917a62f4861b1ab117a698e83bb077a35646c786e105b20b4c18180f71ae6341401c86150c32179c2f4802304860eec1de86e126f60b64169801f05b636046748d891a9a35046a2938910ca245428785110a7215e49998d65013220840278055196e357c31f842908354e260949387830a35e29c2c3ab062d4e0e2ff85f90cc54cc601d9330a70347142874e0381ee380a9bfc5c30a1d4df630e8662a6f70eec1de86e105fa0b4a44ac6cd11294d361dd934ca6f3129428153598d1e44ca9aac019003e022a9a3c019004a032a999c49b266535061dd8679269934a6318805100ea13941fe44ad8eba1952011cd4104d2008c9aa8cb7005e33a2011d359095a4d5469480231b024dc46ac84a10d6e35b2256d355004635049a384ad04d24dc29a3d3551a8233a40179346a6ab008c9aa937926f612b66ac84ad1b114de69bc8d8926f734a46c093551ab2008c35b849d1ad94de69bc82951a894de69aa8d29004611ac6a08e071b02357c6ac8ce9093e124c0488d6d1aca12d4338844b11ee19b44a58051268d4dde44d885526154d5669493551b014dd60e8930aa6ab1854011846b1a82381c1ec88df12ba099c6af8d4d26aa4bfa9b9c0ff0251008e6a0826b00454dc60198cb6a6df2f741a78c26a6db18141474e0381fe0eec1de931d05b21b84701536b81fa03fc9b4cd49263a35ca9b3c03307ae44bc03a536591e2220a9b1c8e911ba0f5a8d6c671235a45129b0c03311ce237c425895d00ee0d3c8b24b1d909601da011cb1d00464d7e6c086151ab1008e58e80231a8120fe45f883ea6bb17f434e535b862e4d14187535984d235029a5c10510414d161dd83bd10e7042c16c46d382b24b04439818a87674bcc44f898e80471b4c1d98d590046360284ac6771db9008e7038d5f0c620efc1de9095196e017413682651a9a17d42fe934512b6258447488e507ae000401b8ce92696359401180391a09008e1de805d04ca17fc0118249077600f409c802b05b2352412380a11a8a19c444386cf26a314cc6c75345a5fe1d646c787210d3942563188051077e265c46e88e907fe237c4ae88e7109600cc97f80770ad635e2369c3b30da61fd4401934526a24d643c08d5904460854136909503354d661d986d31ab24d14703935904da425465b8d051af210e40c18ae2a6b30ecc369934526024d461de935122aa0da46a653518da62f0c6ac8d8126a235240bb91991a0a42546a693558eba35e29a2cd811b1e4d145e187571af14d4e07e8128a68b) (ReplayFast.packedGroup 6 0x498e985926307a94f4e01d808aa7a323a448a850f0a1a17b422083f8a79f171c2e484af0f9a16ea9e6c0550c720ff29e5c42d09f520b648d882c905320a447c937aa793056411a8569102246c42ea53c780be1dda9e2c47307a14f062e585cd27814f0e16d8128905f20bc47153c180be108c20b53bf825221ac47183d2a77b11d41ec53bb885a4c529dcc5c90b9a126489553b38a661f529d8c5c90b9a395e056868308d1318e37082d68a8b125c72b44b998c631b225bc5470a8a12e425b914a81b7469c09240d781ae036c41053af92da1bfa9d5c5cb0b9239d29d2c343068a0b04130860ca747089410b85310339489606e9224a74308c49cfd1ad0bad4e6e2b89395925a237a99cc0ff0d9a456a965c5c70b9617349658ab9154e136c55752cb8b96173496584e309d231ca965c5c70b96173464484df18f947c640b84ed227646b68e786c2a22b214c41450c38e96171c2e5856d25953a062b58bd69c2b1b3c07e83d711ba239c47188ab10de385273ac3cd2261395e2e485cd157719dc2304a3f80be105a51ac7a103860e3a48ec39915f124662f183d687ef01a48f843f5a3061d8a12bc35b0689095630a84ac80af00fc725803f008a38ac9d7805704aa0bbc71f93b505b603fc36683e9002e095c72284670af216842cf8511123e22741d893950532393a12bc03f008a38ac12a82ed1c7a0bbc71f93b505b603fc36683e3005a006400a83c50126095c48f8919123622d447c82991c9e185c334937b07ea090c1228e371c720ccc9cf82d087eb12cc00983f50be5095e01f80451c5609541778e3f276a0b6c07f86cd00320f14287825707ee14ec71b85ff0c56390c12182d70c7e0dac1be8e4d1c72184c8d64255807e011471580ff0d9a0fa41f18017002a09547278a35123a430c288850f0af214e42338e451c964dec29d84b3274928d601f82551c9e185c0228e2b01fe1b341f483e3005a005c00a83c5130a1c0c3828e4b050e393451f8e45146a143c1fb853b0c7e390a51ac4770cd2024c48c891b11f24dec2598a35105a220c1fac62b07ea4e8251fc0ff0d9a119c2bc85950a22247c43781290ada1a3c62c44f9a6722aea12ac255130a00fc0228e2b01fe1b340168e4b053238fc9cd8865122a143c1fb853b1c8618fc72682878c264c8a12bc03f008a38ac07f850f07ee14ec3258e4284ab00fc0228e2b005a21b49cd82991c7d036602a825a80af00fc022805701fe38aa02bc03f008a38ac9d793b30bfa1b341f483e307d600fc01683c500ae091c1738cbb196e391404983f7123e246c48a886f116a004c4be939b02520ae47258e3f030a34bc71e8e4d01b2185c9d58e4e81b319942f9825704de38da02bc03f00ae03649d985fd0cca1b341f483e307d601140168019002a0f147278e451c7619e40498e3907ee247c48b8919123a21bc44e8013125a23e49cd8e3f1c964ec427c888304aa38f417692f684ab181433282f905ae0b541b58333050e095471b44f99c961f4c3398675196e32ec2fe86131c9a13e42bc8a3f030a38f43b78662947f04a409286fb038e15cc2e785ba89f3392c65b8cbb0bfa199422784b32746391c9d484f91c7a067c2ca818516310fde1f1803f002a143c9d88e4a81b3091472786791c71015e9d986050bfa0fa41f1803f005a006400a85050c2e4e4402b80d91c8a38e471d8e3f08ee0df416c8e4b219e4ec451f40d98c2e199436683c501b20fdc44340d980ae00b430b93910c0a00fc00c88651c7238ec71f837d05ae0b6c17c812901b238f21fbc057005a185c9c893b30bfa1b341f483e3007e00541e289150a22143c29c841b222a4ee441083f71cea395c7408e5906fa11dc60553b98126391288ad1150f2206c446888d9277220840498582a7730fdc7214057805a185c9c886650d9a0f1412293b900ae221a9dcc091048a00b430b93910c0a199436683e3007e006400a8e3b1c7e4ee48b0836b05ae0b6c17c93bd1c79015e048824521da458402b8282a767181433286cd07c600fc022802d003200541e286770d064ecc9dd82ab1c56393c71c80ff0c2e09140489391277238fc8b0828306d60b5c17c8e3d277a015c44353bd807e0114715802d10ca04a406cc1851c95015e1e2891510421444287815f01b209541fb91151196015a9ddc015003200b4022803f07c64ecc34186770bfa199436683c51c56393c71c8e3b01fe185c122809127720a0c72593b10a1e247c48d88b5002617cc15c82550632099471b53b18a7214ec9d853b98bfa19941e2889b216a2474418894f0a1e14e41fb93b0a76f0aec85b9308a7674ecc9dace3b05ce38aa9d9c2db0d0619dc30285fd0d9a0f1416b82d506d638ac7278e3901fe0bb41228091261238f444d8333123a20c471b850f00aa14e49d8c41b1c854ebe01f8e50a75b0dac98453ab8fa64ea634e85fd0cea19cc3b7937ca74f18fc20c53a5882e390a9d1c4b3096a4e8620c8e42a73f0dac1be8e3b05ce0aea9cec7570add4e6e17781d121b54e6634786fea72f1a0c233537b812619a49bd539586d60df49848e38a72718c402883fca7230bbc44a81d1130a21b486d538d8c664a829c5c6310ca94e2685e8824a70f01ec05c8124a6f711dc225535186660b529a6c91f10de04a29a2c47f07b14cf63fb87ef0e3e1f52964c74725914cee2fb85f5097e)))) (q (q (ReplayFast.packedGroup 6 0x210c41254af8e5615424c5c9831315174640b85d0a95b09640ba54ab8f12308aa54c56d184d529e396834f0ecd52961f087230c51528e20186aea94343b48b046018c023b2476084731d85527e3d38950a93b18e420043d588e60f52a4dc0ff0a1d52660b98344a92f42b407640d98c72036294ec2110ac50df610885e083fb06b493a929c83bb0df418941db83b607f40ee54958406075aa49d4372246077243bc81110ed496e8b2925b07a1524653d834d14dd523e1738ef0a91b3ebc77d82e71ec1522e01f808aa9133e8c75d84751f6d521ea258fa308f63aeaa42c1c30721520e897807aa903013ca2b53b5a76a39421fac6f907ea1762a3fc2350ada1cb40ab88150bb2251443888bf131a50840c582e70ec551f640686f90ec551ee3968157229551e62398f9ea8ef205411a856d0bb151d67e182e11ec951ce1738f30a8e3212444d546f88e6261a369c1210da551b644888f1221551ae2398e44a88f005ca2354698fe21ffc38c865d0ef5519e0188e40a8cb13d42f05463a3621762a30c10b05a9517e12c814ea8bb051418b54578066515aa2dc42900be4e9aa2cc48b2675515e03a9455a25e261aa29d1830bb151464c68972a89f251c4ba86baa89b51347cc84771d59513623f84731d61512e23c847d1d5951267cd847f1d65511e00e808aa88b043416a5443a77a01d2a20c05f083150fe36780fd057550f608882d4994f03f4653543b93121d8a56bc24915ad15161e28544a4bb185492e46d38ad61b4a460c5c311810b3630482cc935b18644d6489585de22529c8c61727210ece35383b2a127019484952af89d64aba43bc39710ed4f1630c93c4a83318eca0c5233846e48caa1cc6152355039e17380e684ab18cc12a49698c3225a2916c0dd245948460d89210a82705bca09425782ce095a973c39925cd50de118921ca86b08f488f499b877e266a4cbc3bf132d50ce5018a3107322782a18c615130d50be048942d8cd60a0aa15c61b07ad50a62c28466a84f115406f84d0a51b1d1c94654258c7618f440453178c424c5aa11c62111195086396832ea52f175c94b84bca83f1294012801903de032aa0ec2ed1ca1506e0338416a83319cc30e860ca82f190c20c541580c608a2a09c25f0689504678182e31ed1503e8e982d6964b1d2c5928c7d0ada2c82656c567195950362df85c319354f76355860ca5871fe4269523381a613b49194dfd81aa139435284bc9a5302ac2c6846699b720643bc4cd58e361dfa657c6a523e132b640a92c0994f1b3c15c4b1985ce352a1f9c52f07e5273e48a850e8da314ec97c43f387e64f9a2bfd3e922c9151e17e82d48a8303fc07e8da487e7350c134852507e64f841f7864f0872357430a803907ae239c42588dd122a23a42e385cb0a8e060c66a853b01fe1504632454791d200e49f08cdb27ba34a46f94541846a44c42de81830ad2335465383f90a1e1a9427088170da21b544a8927e87e7046410b822503364f841f7864f0872357430a803907ae239c425886f11ba350c3f985c70b9620042e485cd162e2c6458a8b1b139e14941f980f701fe03f46fe8da525861b843c0871b26a10fce1f983c10b7a049406b8821046206b42228541195e336c6fe80730a8e138c059923a8a8316f42a0853b195a27cc2bf540b8dc21c92490c921131150266a582e31aad501e00083d6a80b171c2e692ef894a13fa697d2ef0a1d039e07e86cf01ce34baa01c7d10e494d5e0189356a7c3172c2e693e0a80300ec05080caa5ef03fc97b53ff8a4214da9fec5311a114fee4218866a7c702240d053bda1762102857c29b215d44c62e585cd27c542be0af8cec9d03172c2e68a3e9a7f212c4794ae995d23a045754ae98ace15b45744d3d8b8e173425284fa9a6723a48854d13846e42ba687c2450c2234f2686c2d50721151608286d91109057e0af854527f636340af8d85277a4ec4687866b048a343430883cb1a26148c69683c51a65344e2e585c91a3614dc1df899b2262237469f8d12a77b057c9fd8d851b1a4ec4687866b012218442978d1b006e11fc4d687a5277a1adc2458d26a7f736340af8d852762351c33580910c2214c46ae803708fe26b43d293bd09164fe635b8d70a7ef496c8b251b5a36a266a9fac02f22dd4fce3668702a7e300940a753ef91ce215c9a453ed8216053a9f5c4b5279935061ca8d40a7d3496c1eb53bd8b8e17242dd81c70ce34f541ec415f9a12149c6c2815f1b1a18449de8d690cd211dc9f385311b26357433889ad0f5e0a446ab53e78a6634229f2d3c11ac54ef601b8baf8a6235722bdc61507ad057e68485311b0a15ec0af86151ab915ee01b8d5c82bf34242988d5d02be11d46b4415f9a124f944738531277a23746ae88e312da24546c288570a660efc29385bd1a96364c6bb8ca91ad2091c08286d9175e024c2bd80130a1e02fc05e80d102be08bc41a8d7d10ea1d5c0eb82e50e054f9629883d71ab94ef62988d85275614cc14a86718b9617346ae8d931aee35a46a383bf0c2a00dc36693bd048a19c446e888727c718cc31893e19a8646446b14d3f848e221c36c86cf1a5a149469f4d339a1a14bc69f8d330d9a1d5c6d64d0d8b96173431986311a1a464468f53dfa1be25fa9eec5c70b9a14029edc10b05ad4f668e786c0a7af1b84085830305ad4f564738857017d) (q (ReplayFast.packedGroup 6 0x11bc81753efa7de0f62836c58903893b8633d84609db73b6c238847b20d93b6e76d846d1dc15486a9090ceac2f02a41c18111038941be771907708ea41bab0ac403251934ce69988dcac273acc2368eb0abff57fc7555611837e56729ecc0391dfd467630d8039233a1c1a2e8c81727b21742b07cb050ad230b2b06d1d12bab575462651d1902e4744360560b8e4258261d6945cac0f0534023544f902e513c2eb5605828a067ab01c47f1359580626e8c8e997f190c26286ae8133026465f55ff9f0a11d47c45443809e510aafec05522b557ee30d8fd2abf3013c0288f38abef101c21a55f58c3218547e855f39f8211cc7d855f180664492af7c6cd224957b607e80ff1cbd57ae23c952aabd31b3438255e7828a066a9cfc817273d2c4e5898c5aabcb1c5466d55e38c223f2aaf0cf0303023df2773c4c91dcd520e4c380332905577e01c9124abbb18640d1471f8e3e18a2aedc8172359576660f95d789ce30925f0c34f17c1555e764847120710e961d2838eaa7b555ca9e55d5988615ac58655d38bae2c32ae8c5632589573e2e891cfa39e1afaae6c14b062d46be40b91aeab9715b461255c992ea1af2788c1831e21571e38a877aa74b0d5ca8493a4962715b458955c596de15b456555c387920f1c21c55c1822a14daadfc3a7071d56f63c581ab29a156ee3c481ad0b015346a6887b6a1cb24044a150cba86e432c87252a5a54a16ea28dc1bd0a3552eea5d8316a8cb08f4a3255b98c46502aadbc475206d528e32194a2a87b0e3ca1e838aa9f71da4a7d43f5902a0fd2656c8150ace514c65655b5ab522a52ad9c219044202bc85255b18cf613042305421a842080c1bb51d7846e02e48eb55af952a0e6c53755ad8a4610e2ad5c05504b956a653183991501569e3478a04907b20f487255a5872a0e5c5b355a3a03a40ac2399020ab43538496241d78736075a820c22d14c540f681e87572081420681d90810eb241f2acfc6730d3956761d0838eab372e7c5c08397171956660db83a70719565e34b860cab2b260c3d85497a92e175aabdd57b1605564e537959195260d445295491a9222a4aac7c119062552ee1d094baaa4b0af4a92838ca53b4a742f0549d80aa5272ac6ca9314a60d3c53d558b90224a5aac4c41100d5561e11d85e0ab0b2e4c3478b9eab0719a488053ff8b3a4ffaa80c7ff2a024f725d5c569175556062b6856b175113e60bb84f8aaff006c01380caaafb101c035532f802a4cbaabdc351176d553633589ac9d0f3a1caa6903aaaf313b45515577875604d40fd54d58ff21ffca6a5531876e54c2abac2ad24e555ce4068c4eaae30e545fd556f87420af498f470f8e1e0b04187556d851202baab5cc63213a14daab4c56d146d559e5b18c050732313a791c4751e45559685d938caac71a3c963451b8a36164aab0c68f23ed557e78382e71ed9557637082d4aab7139c63cc4e118f1556628b8560aaaf08c411a8ac8aaab504c96b55538b7655462918592aa9f0e6c628554d83023c9aaa5d28d258955263109502aa6b17d4a9a55479f9a51e6a3c8fb2aa8b008400e801504be429c03555438d1e4802aa0d02d1e220b9c7f7553f95920e6c58852cd8ff21fc438687d4a58b4b149664bef82b2055c5f742cda8260b32a70d4f129c13f8e3198fe2aa7b2c341168b62aa471b84a91515fa2be190c21c553b8ace2e8aa9cc567184154de30e9502aa6b17dc357552b8c32515a304c7f90ffe1824376851d0055201640387f9100a1fc4a9555338cf61192a98c1ab118154be04f809d045154b600a801701c554ae3248264a92708c4a49552981124842a93c56702c226baa92c2190685548ea778536aa4305cca778346aa3f4534392551d849609345129485140553aea8489fa907b20f450241d78f1206b40eb49af835a26ba999d333086548460a28361033d47fe1ac94eaa2af17fc30286ae9273171490887911271075e0eb91ff22ad546e26d922caa331c9484855118ff21ffc1659511068d545e4688376aa2b14542b0551386c61c6c9744545848e1512a88c2190721543e201855caa1b01040a7550b857a0e32a84c249049a0d023b2d1830ec9525611685d5128a250c4389121292a062aa83d2930f160e64a82c9990f6924e649c8956a4e74b9c1cc81ab24e5540e31d8662aa03100ca6e53dd8d5a4f72a7fc7f10ffe19843bc54fd858a0e32a7dd4f10c1953e61b1870b25d1262e4c592d285030a0415d54f78fe21ffc1b1870b0ef553d628a94f38ac215740b88418a9e30f341e4855ca9df09341e686eb0c1953b63308780a9d70b0490254e985de3f3aa73c2e71ed153963c881b10b01538e3758536a9c342a42b154df9df23bf42398f068fb30aac37647698a2a453a3b2c7690fb21d92a6ec5150ab9536e28a90cea9b3038c11454d78462298a91cd211247248b2a6ac593043215928d8c23502ae46c2a69c789035a1ed4a68d1ff03ad533e45f832ea8d30d8ca345115a22a02faa66c1212925532e40a85d8a993009400f80e2a36346c42e954c78466048405c9492a98b0af487c54c382e60d1aa49c39b29253ba605c8ee88a9f05842a75189a312175aa60cf05296a3f4aa5fcfc31dfe0b9c7b254bd9a7e01d2a5dc2d906253b9677287591dd152e6090818aa96f017c26854b585ce3daaa59c219068d52c60ab9420904b) (ReplayFast.packedGroup 6 0x16845bb81190a26080400b802508be1834b5d87690dda053c15582c524e6304a84ac5c50b7e292452385c319123184526969f0c1e4bc428985370b3a00f463b8c650852371cb65847908f6384c84a8cfea5e317142df8a49148e170c6448423007e319628994dd257e157c3fb8743043242a4306845f0b2531862e285bf18c22934978851318c95b6e9ee84cf09aa1164110966d0c195b6613c877c98cb170c2df8c64a5e3170c2df92f118c95afe10c82212586164a978ca4d09b25b5cb5f87ff0ff213249788560ad7f1364b5f8a4d0442134c22885bf2baf575c62c56bf89b25b5c20783c9149a183c2df85610fee1cfc62084d308b228dc3064c418436132c2c94a4d8b8a17042e185bf09b229346208c95191a5afcb6bc55f0aba08843ff84d498833104b69c5a90b86170463d84eb156d31062e285c1187231042d48a4d0aba1704b694c41949a13643f785e10422157c2e085a918825b4e201950098831714b6c4a4d8b8629342e08c40949b5b4c26c8a4d2dae171420196d98b8230e2b6bc5c50b825b642f087ef0fe2158c11096d6adb317142e082110426158c3ff96d789aa30e2b69d6d314995b562e08c22ada716a42e0950198ae13ac54e4a4d8b8216fc63585bf0b8229342e28c8d0b8632541e6860f09b25a24a8084d504425b4c55f84eb19015b4eb36910d0ffe1cfc26784530c19159626784d10ffe08842b256d18436164ab67c9c509d6290a905c1c324155b362c9821b09a15b2e6f2846d1b8d377e2938ddea9ab535426747998f321e7430656c989d62ae2b63c0512d365b1699f83faad47186cb5156c3aa06198c31f84d4ad8317042df8c6aad7f5a2463556bd88f600dc1ec56bb8c7a1cfc306569f8d6e5a7ab52c5c50b825a92b5cd32b2d224e72b49d6932d355a7eb4f8d912d724e746bd56b992562454b5bd69b0a4635d2b5ac51318e95a7e6ad8d8b2d3e11ecb55c29b19d55a7e6c886132d3d44e601b913911ea0f62b44c5c50b82170c2df8c9508063232307c60f2d565a22b59c04301955ac6474932b1ba15abe498895ead5b38042938d38ad57189435b8d8aad5314c469b56a78b42119ab44c60f0c42360a307c60f1ab54e762e185bf27392446b4483d68c1f24446c8860f2d4e11ecb4f56a79b22183c67596a72d465a6c01980391236238c1e8846b08da32e46838d6703ea5a72b53cd91122233ac2fb860f1aea4ca46b3846d2d3f5a7c6bd56a591da23a447c88dd0892000c1ec569f8b8616fc3ab83d12d134e542b751398b8a1704b4449119b225a9489c8cb911be244446e90c70bee183c2e285bf00665a8cb4f84792d1a13bc0758ceb1aea4ca46b356a18a4e33da89cc60f197200cc4c396a322725a82b52d69f0d0e09dc31451c5a38a0f5ab4fd69f1b055a8623d846d2d415a8e1eb91c52d355a862fb96a10c3a33fc6f293291bfd5a866818de926523802b4fc61d1b155a7601d967cad371b342e085c30a155a66051802aad2f246cb4256958b8616fc0c185712d0a5a4e48a892aad2324c4477568f813a028c269568d8b8a170433484469227212c489532b8b8a170c995568b926215c2b44c09308915a1e01c83d3238a5a162e085c301fe1432b41c4a907d95a0602883faacff07d4b3ec0a3019559ee8768097050a06bc41056798c4a127c1f642b98db20ae29b0c633009e23749b090bb254159de2e992510aa159d640b85d6ac870374b21567389da13945ea5671877a1cf44045397815a4e5ab37c0692cdd42368468264acdf192c20c566d8e86158ab35cef905ce3d7ab34d1d305a5599e37386e31011599639f88090dce1592b31c62507d9598636e86db1011472e06e91caacbf1ce439b860cacbb1a9c4c755978d26565ab2dc6a509ca1b02b2cc72b0ad61d9ab2bc35f23f1595639d8778aca7100c886965184421352a57c1590ad652bab27c4030875592e40b964aac9b204c276964b128a251c4c689750ebe1f94361564b846e13b42ec56499d2e0b9c753548fa91e3d1a03dc55700ce106a03cc07b000201e21d1c3a32479498e23f9262ac8f191c4045645a84a198a924d24918512e8635286a717412f2653884e51791590e354922b2c560aa2988c5c507721aa498882a8ac83059c0cc563f84ee09d40cc563d8c7e198ab1dc273033958e620a96378836018c26956358cfe1182b19c56309f158c6389877aac5f099c1a3562d8e26336ab15c90d114d0fce1f98d84ac5308f4096c81d0bc1049e0968005024d4e8640b93a08d771104352880f0d1e1e2435d897911b224342c19627840a12ea7fac0ff01fa3fd2b12c625093e1a7296ac62509521a7276bc3c91dad30fe05686d725aa00aa5ffcb5d17fe0e6461f562380620f5a44ac61711294e4601a9390a1270434849561185125842aeec6872bb955ce40a9572874b1e5c1d2504184664102a8ac73f2a2952c61a794b0a9bb1cfca6e520d8d524832ae1c033285547fe3a091fe8ed31cfc3b454998e8e526225bc5c5096d14fe2e0853e910b091c44253a98c3a4ea2923c4eb248d22b60ab88aca2bb570c8ae515fab86457ab10c721062d576eaed85d2a82f1314a0b561f861a1f3c1894edb88fa11bc7614ed78c86183276aced71db611e423e846f1da93b26764961dac3a11e423e8ec0ac3b3b1423f90309d9340fc81a847b1d91586e40a85d4ac33))) (q (q (ReplayFast.packedGroup 6 0x1884313811908fa11dc23585051ec63d94233846528b215e42598f6b1ed23d847b38c410c6214ecb74d6e9122d50a6a148f62ade711f47b256f1806a060c7b08f6700a214ec98280ff11e65bbe437884b024a02e403956eda00650a48065019a01e10ac80c56eb8856107c8048fff285211942338051202e12cc2bc80ff0a765b1428856e98cda0fe29f1c23d02ce0d6c9f156578e7a595a41fc157107e52c2b73c22f0172487a0ecc1ab07320762926c2312cea49342c056e5968a56945ab56e38a5e14c418b56e18c3a1a72b3fc0412cfd5b7e2549316a45f172c91756dda3a60b629acc80f26b15b6e2fc869cadaf21dc5e1530f8d9a03fc98756d588ea0f4ab69c55b083903d61bf82d881df03bc0ff80f4ad9b0edc0ab884caac7139cab156cb842a088c0cd46f78dee1a343d856c984320e32b63c4410b0549de06a92771bf9160e2eb924d0b05549e40a9526a9fb1e6ca7e51d789d2475aad3c80f2b4d4d9e027861526cd5afe27691cf22755aa6251869c97eb0e5c5fa569f902e4902b4cc7150efd594e39e8780aca31a9c8d6c8172c9613b48d649d7942e284c01549d593ae2754015563384d2526215cc10505714706b1991c11f6158ce238847b1f315876a9a959eabfb19dc23355b7960a2f7c1a58bb8a95b195c32e860ca05f1fdc1c64ec3a95a08a2442c36d11093b068178ec11d8a11b4761502fab6e40c4238902eab6f11ecadb55fb8c0617ec33155d78c2a57eaa82c47b08fe3f02a80c5fd08c1535630385fb0d3953462fa841aa84317f42fb8662a81b1cf41a15389857e0cfa978d23f03f54af6044819e84b74e2412d51df8486013c0c091dea51300d40e880bea4eb0e645fe526587760ef417d82d0a49f12fc232523bab2e1f5284ac66b0d2138261228091104136c612195fc9b53172c2e684211499367e9328986993714ec9824c6189ce59d2620cef31ede42c47b34c158d9a1442609c6252631125624a96b297eb1be43c5880d055a0d345fa950497ef08f40ce4bf5917a2324a104be584624a2235ec7b30fc21af25ebc0d324752f5639d855c97531c5c384860c949b18fc20a4a4b8dbe453a0dec1bd0b8a170461c8595037a17142e085bf191a2ac42ce84eb18ed29260e08bf48fb300ecb4c45658472066a28cd2750f6906f60de87d909b2081c2b285bf2bae167428c47d98a3216742e185bf0aca31f42b285c30b7e5b22307c7c30edd15962ca8519837a17042e185bf09b2146464a820718d5146628c96d28a3f09cc21e45198b5206f42e084d9040e5402228cb0b069e2f92100c4cf1882134a0dec1bd09b2183c28c82010dbe1b6c228856508065b04b5f8560858f0a4c51a42018fb2146430781bd0b7e136410086270c3e1144163924f0b3a3162228c4d90fb2146430785bf0b0a1144b6b84032bad080626c85190fb2147c30785bd0b7e080428996d7080628da28fc3cd07960f24a6a4201a7ba0804b6d87990c1a116426982270a3e20223ecc5190c1e06f42e085bf09b21494b6b840318d51dbe311869c8a33183c2e185bf0b82146464a460f8c1e1654b69460f89b2178410882130fb61654b6a460983861e841c6451f8fee155462042c7837a188c31382c71bd211b46e442c788de11e46de42078fe21fbcb2942018bfe180c20796da837b06f42ca8a4c837b06f45248c61149a183c6c885c30b7e1364163851f0792100c203840514961e6429b8c410b3e16742d08119193a31f45bd860908b2116c264860d04021bb4b2f8c9b0df22f5c0a692bc840316fc2e18a4b254e2cbc08c87e30b7a081c10087dd0556042c939802b182a00f40a6804107760b2c4d98bd717ee1be41cd834b281a53443b7961c8c13170c2df8a4b0402482c2698c150ffe4f743ec92728a3f0b1c52684d9149216fc2e196d70a331674b648c7c858f2924526860f0b8616fc26c83cd058e144c525851927ba161426742c7879a29246308a4d0c1e170c2df84d908062ea428f859f0b3a168464e8c7d255e2dea0dec52318c25a7c6c885c50b862f546098421037a33646fd96c71ba106f62e185bf18c25a7c6c88bd5182610842e281bd122e5a6c6698dcf00a20fec47789310ae2060c2988d2a837b170c2df84d914923184307969f149a36445ea8c1308425b5c1ed8c7d0cda24b42b785710e961d6c0de86ad0c7a135411084eb2c6506f62e185bf149610841e387992d9a0f8c2e185bf149610841e385c508b2116c30681bd00920fec13a8da8837b170c2df8a4b078e00ac0de859f0a62327437c8bd7058e1824b28811697ab170c2df8423085e38246ea8dff2d36245c336892d221615bc6cf875b04da36c228fc5c30b7e271455c84030a3e5b6a524cbd5212a17142df8a49148e170c6448c61149a5a7c307851307c631942108c139c12337c6ff96952d512fd60de802a97ab42542e185bf0b8a32246308a4d0c1e364426c843d086a18fc20585bf0b8a291c52487990b86322410092690a2614dc2d08bf50b3e04645bb8c9125e2482c2c9851b182607040159273029a0ab45ea52f18b8a16fc2cf8c91148e29243cc85c3191216845bb81190b3a49a45fa8513040220cc2c692f108ca1814b658019029a2f5416a83912aea304ab65c5c50b7e292452385c3191242a4015856102721cec5ea86f9191d4bc62df85c5148e29243cc85c31912) (ReplayFast.packedGroup 6 0x22a507d01320de41ac2388ed893e73bac4f9906b08ee3b62503c5bb24160ec24fec4b30a0127ce239847f1dbd27c615e8341067e1fdcb6449e38fa214da4e6c61928dd26f6a2a8076935f1fdc3f6877c8a9318e4ad545438ef614fe3fb87d4878f0f1c29f8a2a878f26f44f89233137a0f1c51985b50b72285c05c89e28a7f0f1c2d58a328a7b034c1e4c23701e10f1e1e483c713c616dc3478a16879b08dc95485d687930f2451589f10d4e26f41e5c23709da47421e4c3c70b5a278a1e3d717078e16a451543c78a7a0f1c517880d13fa27c41dc83cb079a16fc11883c90baa25044a489552526281a29ec6a713e10f262b3856d14465c2c4e643c7ae2e5c744f883b92e3228ac2df8811046253c4511971b144e06b43c485490a7e283c4bc83c7143e1aa44aa853d0a8627cc2c043c7878e0f241e584f10866133c4de864f0d3e13b43614549835a53c451182310b7e27c41dc85d5135e250449b85810a921a9c4a8571d93e2034c4de571b8b3a5c5ab8cc5a92e2f285c4f892af13795c5685589470bad5c4e11b91d09103055c1db8881253d5c4627b84b0ae1f06b4b6654f18e7653c24fec3c9079a1cb439589fd2592288ab86c2bd061d5c2e1e483cd2e1305a42af4a0587322812503ca070f12482c513570786be494aa44c4e70d1e47420eec1dd062d513611c92b6a8975134a445449a8965122b82c019002e079c0e25703ae063c241728ef2ae070b8c1778f6eae031f243df8808adff125c26956fd8e321dfa8d0c3a723415bee263952cadf3191c3a39326aadb06fcab65189846246226f3c47f08ea379a8fbc23123ed58c640c96308be712242f9566bacd63e92339c6730cea2022a6cd52f29b15bde20495218e8e5482b7ac6990d2a1832b79d6f31f4611b47db56f388f211bc7cc4cab8bee32aab78c13507560c52b77c115219d5bb62399036add72074ac356e982da401261fc6d7074230faaacc73b2ab15b163ff87f10f01404606f9010abeb57d47d186111f415a2e7e587591f9d21de2768876a9972c441cb8af8a9870e6c604545982da1582a14c6470e7610720f9c1f32a194e662c285baa70f16ec9bbc5850a6d146e28d85baa6773c141718f6aa65b0f2420494db0c19493e61885671859469e11e85e0a0ef00e41ec501b9d5211ec7bc50198c320f4280bcf7f0eae3e0a809d01308da11d47715013a0ee11ec76f41cb839603ec09548af86da22bc142501188ba134a807c497263140363e6876ea017427487c500981722d12803c169200b1cec2b05003835a493235dc4dd0d75400611b94ca9fff13ac9794ffda34e049a7fdc74729853fe69fb94309fcf4ddc9844e678516398e3cf83909cc30e5c156929125b64a0272fc189232d3976027932c8a1301441e288e9104214249824e5b8c96099c87c82649cb317742814e55a1de1952697d68b11dd334605384c308c5310669f9196927b162cb1a457988fe3d7c29885791de5004629d863107821d5c366893d002200341ff88ef0cda25b444486890dfd17ce99d84bf07da005400b8cd1083115e623e847708d615e400b85f3188234bc1f686211ffe4044a2c90089a5f34bc80884211ff134be215841f1ffd3106235847708fa15e400b85f31882141469796f3085a107c72c96f11ff934be235847708fa15e400b85f307da3d8c7b094591ec9310662083ed0a463fec8069459200931062918ffb083e403249ec6cd0c2e14ec3ab850f122a25f49cc45f3927a185c29183c10af211dc2358f671ed23d8c07f86cd0a7617c4056850f1c763d1c48d9317048a19ac2f986311ed524f62978f6e8af3148cb798f671ed224f42bc85f70bfa11dc2358c411caa0fb400a85f11a5e106425f852f201517c60c180ff078a00d42f84e55830603fc1e28035083e34bc2f8c0510a7639542f885ed07fe23cc437884b0026049405980729a5f14bc8004c41927a03fc2bc803508ee11ac3668d2f188139560c180ff006a014429d850f2dde247a620cf631ec21a0c7a3824501223102697c5f70bfa107c1f68f63002a12fc20c4c41878a014429d8013123e143a49ec5790bee199423e847708d614bc291893d1cba400c807900d20264c5c98a84230d060f1407f86170d9a40447fc8fe7188124f623585790bee148c297866508ee4eec72f8e5b1cce39841e280ff00ae1a0c30b86cd07da24f472a842b1cb209147318c418a7618c4697457988fa11dc2358c410af25bb49dd90070a46397a803c5790a464054235847708fa5bb48028465097e119c2ca96f1202e3fde2158502982b014429d94288af303fc620847d08ee11ac297924f1fee15e49dd842b083e399c7308e5b1cc6396436684650c6214ec25996e90a1d15e672e9003201e404c98b842308ce11948088ff90af212cc318853b2dd230527fbc52f01fe00d423e847708d63fdc801900f270e404a7fbd24f0a5e03fc23e847708d63fdc028901b0d9a5b14803901908ce1194318857909660ff499f8c14ad8b03fc29d96eb0a1e4cfc9824ff7a49e107c29780ff006a11dc2358ff720023ff49c3c467030615e460a891f10de212c9c3524f88fa3d94297846b18820fb402b96c508ee3d8c9278f60ad8b03fc23b846b00a23d8cb628f68a0370144805901b2d8b119c232853b0af212cca14d6c50a19310623b846b188250a47b34c4187c2)) (q (ReplayFast.packedGroup 6 0x8dc8dc57678aba4a3439f82d4aecb00040068128a6cb4d941fe57638c06190431f806b005547be35291eea1af1e244a8894121ad51b6a368548916700c445956478c86591abb0d0f301b130fe28e86e1022d0f1e1e38c3eadeb0f1cb7a5597878e565aa56c3c729592ea61e38ba88fb30f1c3ec523b878e48ea3ccc3c70f3131961e38c64ad770f1cb5d4a49878e2922978c3c725e148fe1e3923eacbf0f1cb2f520f878e483a87ac3c721e956ce1e395b2a74b0f1c9d25245878e4912aa2c3c72a8955561e39554a7bb0f1c9ee5419878e506296bc3c725ad04be1e3812ea54f0f1c9535257878e495a8cfc3c7233d2b5e1e38ad6a26b0f1c89a5069878e41a2853c3c7214d42961e390a4a1530f1c854402b878e00aa306c3c70c195d7e352868f101e1e248f789a30f615d765748bc2ac93125c55d46e7ac923af22c3c6e70b0e1482badc3c711d61a045d45473849a0924a395723849a0924b9189faaeaf0a645095753849a09241ac9184adab0f6c2dd56d3806e0f4aabec0231a8608a2515c21d1455548e2fc9522a48f203c9235577806e5b5272dc0691cb544e623a9138859b182c16654f58e6e53d23b1c1bb0ec54e2632396d281eb044407a449581461252609c16b2711124e2498c12a0231aac80845f3883e17ca932c10b24c934960de8d249b7f06f46df4ccf837a333a6cdc1bd1b3535be0de8d6e9beb06f46fa4ddb837a376a6f6c1bd1bd937c60de8df0a8f70edca3d5497846e525aa91c5ff2a4522b612388ac859b1d0416654f58bfe53d2a66c22d2999531e27494c691830edc46041b3836655daa7cc0e12af951fe39b94f8a8670d44a3f49c581122712509ca130b7250caba8c363061d56f62b694772a330d3c0c58944a867284c2d58a292b7a092c514943313da5d44a8c829eaea327b4353868723a154660589518ae4746144e455bd89da26eaa8cd233137550ce11889e096ff280c0d589e0942728c4a19824d0bf6181c12589bb2a322dfc0d28389140606ac0d889e1144a284c14f85a50d392dfea199519101e27b435389bb01a654741dc824d04922dfc4fd8ffb2e7e0d6c5108a2d1392170c395815922952dfea199519101e27b435389bb01a6547413a8273077256f44fb836106c6272451681570e5a51ec5bf85bf0b86286c5148a212eb2282aadec9bb2a3a56f44f0975107365d4c2d48a28ab7b5cf450183972ead54664dd9723046627844e4973d06b60d841b38a0313f627dc5fa8a2ca86727b41dc824d049250ccade8a31137627dc51080d30d4e203ca8c85c3144e27ec39a81612eb654748a59723046e27842d68a28aa3b1e143c4878b2a395d6e126824b034a0e2450181ab03622784ba0c5a1144956f6a198a31137627dca8c873b2b7a2784b9e85ad140628a41cb878b2ea556f612682491ff627ec4fb839b2b7a05a44e4834b1ee156f61269091296714942b0543393da0ee4126824b061a0c3ca198a311376280c06986a7101e4b641c5838929665cf4512852d0fee1e140d2821913f627842e0972324f61584510432d865a0832a19ca3106d6093418695bd029650ca509c80f13da02c40649247142556f6407878b049a0c3c377830d0232092cba089e12e4606acade8687053e02c428c55bd901e56f213fc37704fe0de2bacc4f52c9d5d5e12682ad1eb95d061269740aa33182c12685fb05b65462b9fc24d04925cfabaaca29046a2722a59c24d0492092c1c583890fee52caba9c9ed049646f491986870c6f02c414f427f84fe18daba8c5fb0c0e092c34e957f053d4b7e389877ea393205c35291c925bd5d3e78382df1ed95d364ba90ab04921a9487086c300da5c96327827a938b0924b92432786e60c9c194914a9387270c4e24a4789da1394523574b87b610caba4cf651ef20b7c77f49c389c2270a9acd2310b3226ec4f080b9045e286c35280d526b228c2918c9bb13c202e41178a1b0d4a03540788a2524622162ba3c4dd09d6270aba2c4eb26b15d0e3958938a30f093412583a9230d5d060a5830cae7f0d74513573d849a092c1d38a1eae4b0d9c330827aa5b752c496d92e6a5b3070cb92476385920e420c5c72d02ae21c445f898d031652c43b1811925b131e663c8c829243596449094aeae77028c9015739adf247e206dc03901b55cde3ff87f10ef15cd639c864cae67032c901803b18015cc61c6972f85220e42b96c6391b615cae01989acae530e645e25727846208bc5485725849a092c3d08390ae4708bc4dd5721846213a405c9496ae3f13ac26e8a58ae3b13b490f571b89ae1402b85c6a72e15571e40c95c6ae33198466a57178e7a544aa76c81d29d95c2e12782a8adcf1a9c15456c98e7a0d12b63c83510ea074ab13c033137924e61da881312712dfe2e28b7e904b209403b49398d4a24e226dc4db247156ae26d81b12d8d22c6458938aab2b245497c5463846a518a8dbc237236d53c61d082bd061947be48688d909ba1104b1391eea3170e648c5546f841e0e3a5bfc6a916fd5156aca8942a89f135c27f4a238db2288a9cac23903f64aa610c819ca41714cc3bf50b78aee41ae9ca83d2a0af0d9c95e501389c21a94a274eeb88ea415a76fc4eb2dcd3b6605c923294671c6c0a28365062d28be40794d29457087c4044a278e7a0d02511c10506da0aec85b9144943f06dc1c44a17832e) (ReplayFast.packedGroup 6 0x57415c8f30865302649bd883c855b1e2c40789ed0d4e0ee445388d112aa263c9738727065227ec1ab94ea80531674010c1bd00520084013801b13ae0ab44f692af13c10ab650983ab13ed082e126824906b646120dec1bd102e203c51485ab146106f60de8a1313da1a9c44486fb13760e4c0148021004e006c4fd820b13ae13ac15683af146225c4ba042ad86d627b40698a1307262dfc4f0822f0172471a105c2ad06d6284c19683af16fe27842d1822f144a1e44105432d855a0dac16d8a13076228c43c58583041606c42d28a24841727b40698a1307260ee41bb88cd11a2233c46988bf114a263c196820b0fce0cba196c32d12b1160e11b85b1145106f650981bd0752280a0deca31037a280a15ac80f0d1e3ffa0dec88925b25cf44fd81bd144a06b44f041bd93da5cf496c880f0d4e26dc15a89bb01a606f450983930772547451289e10b8208bc93d88811442272439d8367200e4ba428285830de526de15a8a2c92cb213c9854889856a5cfc51646fb856a093412483490df6289c51646fb8df60d2c4fd46fb856a28b44e489c51415160e2768583138a293a379d24d1451181e39d877c856b0ad41a4834d06a25c8a15ac9ed137606f41958a130c0e09cc13a8299052e1bcc3538813136a222415a908512ca514437d42b58ca6194415a48899d2a222474949659dda03ac36146fb90261bec3b086530ca20ad474a88898d6e27b40698e8b141613d48dc8a28856b222402782b4911309247a242b5849a09041258f6f1d7a3f547ac802f012219ac15a938d055e0ac48ad42b5912242f441882b511111bee3a88fd28de7284c3038297053209d413989bb06561bec37986f909660904124824b12ca39347e88f411eaa3ae402780eb0cd6434c7df8fb5097e3eac1e0863926c9259625987571d6e3f3479f8f531c96434c319866b009e03ac7d98fbd097e3ea4305c3c126c9181e30586fb0df206f430389bb065612cc509824d04920a6414b8f331eb63e0475482e721a63bd47bb89b712ca43b485d9309055a15247ba84bf1ef203ac71e82771373405c7be49b78cd61a4423f85311ee5182e0de8f828c0f092c7a445fb835a4a7a0deca1305b617ec3059403037a282a279c8170d8506f64e2866109e65cfc50981bd06561f44297860709e228a44dd823713da00a4010802700361a9c4eb94891461181e4f6843d00da09cc7bc8607069626e48c389fe8c0f27b44db918713b513ce5098299065620742799465138113ce1958021004e181c30189c3047a58a41b384f30b2a14942998467200e067c0ce841b04ee0884b6284d69387284c14c89c18dde284c1c980290042009c303801b0fa216b42d485950a5e55fc233944b138227944ea8a45148208bc0908a2e837b286c3898a1314360a6416d829709b20cac2e6802900425cfc4e185a90b0619844e283db086616dcbaa84b1080608fc4fd83b1099605d41dd89bb045206940de8a13072627b406984ed13b622044f449c389b20cac509824d004e181c12589c3103a16b41d885e125b2083c109846725860e4250dc2db1426182c2fd940293875b3c27684e7138126fe40e84d30f1b084c2f04583937e13b451b444d845e075a195c32b13865d1c22685a91381113627285a914790cae19589bb089a142611b8817120e49fa226c5831376286c195823713da1a9c8ed8dfd089a546c8e889ed1b62110c22283c301a6090489d91b9246632bc4a0802f00a2184431889370d2244044b2878d2cf614242c04db1846e291e40b913d11ab4904453444d9376160c50d91db065627b440b86a711aa229c4bc913d25e61b0c308844d08ee48ca46ac2372d3d1bf6289855e889b113486388d48b0726ec195881713da1a9c509839301a608dca4485830d8246bcb8e92c712f225bc430890d224e03cc01789ed148e286a2c1ca1b13da034c37e91b90d4e50dc4a091270552013c4648237102e252434685bf14260e4c1dc9297078254744aa8583035609fa37eca1b13da034c353823729121bf445382a9227a1a2434688170b7e472c487886301e603c402789b51b61472e4f680d30d4e08dca4486fd114e0aa489e86890d1a205c2df91db1bfa0f0c02a91cb1b6248ca8e5c9ed230f034c8dc4db191a2284c1c989ed077209040178fe726161e2c42789552cf609fa37ec23712924872195ca29065616b44f0432b865626ea31ac56b0e560d44a3e425d92ba097418c8655260e01da195c32b038e00a40108027003628a42d7935913ad0cae31a81c714260ec45018a3114362dfc2e2880f0f1608bc4f680d30d4e0ee437e89c906c25d34b9188cf10fe1fac19592e68dfb17144f680d30d4e0ee437e89fb28f6055c516887f06c65d3237ec5c513da034c1dc824d04923fec1ab8a212e9a056443f46f582ae0564a364635a5b2071c91880290042009c00d8a290b52275a2c1c2370b7e27b40698a1307260ee44da8a1b14061aa496c91870742289451889f7035a50dc408951d258e562c8dd89410b06462433489510dfa1bd4a3984450246047431a8db0948f48ac90692252396113447f88f7109619b48cb85692215270e52389c2aedf42940cd541580ce5052bb6c81723c9446e05c911aaa17070c3d083a12a1545de11c917703f55dae7ca82e71eb95da6070802aa4a70d649294583835a08c42c151b989da))))) (q (q (q (ReplayFast.packedGroup 6 0x364c6b18d090eee28943158d8505021d5c72a855083e725c451e88af0b060b6c08c81f7148a352c6b181f314b525c66be89ab00a6364c48e8d770a7629846ae897111de246c28780ff27f925c66be83f3197626ac6bb89d712e129866be83f3197626ac6bb80531b2625c4ae188dd11d2275e4dd8c9b13ae350a51ecd7d07e626ac0298225042e05dc0cd8531147a364c6bb8d5d1976186c01983d711ba239c47188e9122a212c49889bb020128f6112821707e6066c298817700a6364c6ae8cbb27c200ccae1804f1479296e6768a2502bd275669f89ba87e709cc4b84053915e25c416d85250fa24f9c2978a5b00a636141f98d771afa357401c861507ae237447388e9109626ec6b185511d02109c6b886b713a9154665d85511165296e2c18d4a915f22bc52d8a611b0a0fcc4d585cb0b9217346ab8d7727ce35f42978d5d007218541eb88dd11ce23a442b89bb1ac628fc2138d7116fe3634b248d6908da0a6c14a8ced26ea351a5bfc8af14b635f453083f3135635dc6c2852f1aba18549f3803907ae237447489bb1ac617342e58a3f084e4fe2530cd7d16fe22bc4b882db14c2502402987cd0a5e173452d945b135635dc6b18d8d1aba26ec30c803926c52dfe633897094c34f9c4574a5b997635f452d8d85115e1544299852f1a1222cc42588e7132e3572457cd93115e355a52dc27512e122be52d86cd12e2160c16d82ef1a9634240858a611aba186c4578d8502be33b40fa950d1afa065c3ab8cbb215e570c6c688e30f5e4eba457ca611aba0bbc684897116fe237447488af18cd2dfe30d85831a9625c416d95c3197600f40cb93ed03ea33b458ec03707ad22be6be8a5b0b9a2dfc457945b16392dfe00a8a25163b26ec6b148af9976296c5308d5d05de34242c18d4b135625c445782db1afa570c46e88e711d2212c58e93ed0b7207d42db8b7f18cf09bc6a14b7f99da32ec01985c713762c646b189c5084a35c4075847b25962aa49e48aac963b32ecae188e31262239c42588dd122a23a4019822502ee446408089bb1632358c6768a25265e11ac24c84af052636342decf4f02071ebc4d6410199521b342de93e113da01448b1850f07f615c403987550202040c06a84e3046e45d42eb4b19809e26ec0398d6301d627142128d7094c30bbc9fe4a5b9aee26ae28285250a4e26aa4b8c8af1aa1160e2c182e505c64f9c6c94583855625c4a0488af0b06354251ecb1d11cd160e4b881190556091c13a8d850b0614941f98d7d1aee1b644fb8a3d1976013c459884b11ce265c527c52f1ab928f62928d77078a44c49f28d5d007218541eb88dd110e23fc4ea4a0394be296c2b38a6092e3355c68488af1aa214cc4b88d9303ee149c16d8d771afa0a5c6768a3d0a62357430d8037148a28945018d62948b005493e4a3d99da149c6bb8177032e32ec01785311aba570c46e88e7122a212c36893e11ac6013c4e2842500e603ac6b84a03a38a1b424f6cd770a764f82457c8af147a364c1758d5703ee27b49f085271aee280c1a482db044a1fcc2e58217100235f43be853b0eb6319c51781a1197606245984a2f807a02249f64a039406352a457c5331a1227b41f985331a8609c41a48a2f0fa2085c112819d0c3e149416d85cb05be35f46bb93e11a9622bc29d940b0cc22c5a4f6c34910020894127834513da28bc51e87d10a4a0b6c6be8d771a12061416f8d4b0dc20b5400f8a450c3e2894a058d630e962902522c9ed06922004112824f068a085c0ce87f30f02427a51ecd9305da34224f6c349100214cc3f98d7d0efa0d244008225049e0d144f68a3c948326ecb48916293db0d24112821713da427a51ec53314060b6c6c2875d0232057c2938349100208941278345042e35dc6768d4b008207d408593ed05aa05dc0d093a30bfe35749e382551ac65abc8b14a3785ce4662518ca31007200cc65a4a319a3600c46644a2f9aa234241748d56945335dc9b98d08944b172c2e689fe9443061450dc039277d282e0c2918094070b846c949ff8c7e10724fbc53b13764cfc97c49ed84ee06824f4c71b0ef927961a58be693c300f40a749dbae5e0ec24ebc26f1b09275614c8d8c938b172c2e68a4c92e3057c4b849c38c2a496a4e0c0391ff926ee29d910a936f350c6c68d631aba33b46bb8d7d133614ec69949b581d6367a4d5c5c90b96160c73a8d7692e30a5c676491d8d9a1b3c4678d7691ff19a43358d692762351a467d3ab1a9522d62b48c68915f060c0c28cc291134d84a184553924e154a41ec04d10491f9e6198b0506a22ee237dc225042e1dd40ce46f382b2518a2c1cd091632364a2a8c04f00a24f822a7c05106550a063098d9281b31cd4940832f0aa21b6414080d886ef2474564432f8e6a153a196c7190e161832195c53b030603fc2b8892b11d224549a143298d9e185c3d7866b0e0a25f487688ab115d0ae606f80e1254d07ce08581f2855b0b6416a83011469090616c82d505f228d20ded76702da157a029c61f0eea502a014c8e311be25b44ae89aa8043008401481bd13ed00a650983ad146100864dd8a13037a27dc1d08a0314260cac0de802113ee0e841d5846b096600a440789ed01a6284c1c983b9049a090412489b513c22dfc512822f0b820ab443d88d9041a07648c590fd238603e405980b7065223fc45a801300a6) (q (ReplayFast.packedGroup 6 0x150446f895d044a358c06b861b11ba0efc04d891d0b8e363447f82711a86090c08045c791d2085c04d85c90b9a59246b493eb0aa309c46a1454191be257406b809b1b0a44c48b28759097309cc6a8422581ae186c04d93c700be28943158d850caa1d5c6be42179afa026c3f988010eaa12e429d85410ff6154429296d90a4e026c21882250b8e172c10b89aa8aa31dd404d843101ae33e401b86fb1a5a035c04d80530fe620042998e05115e1d2c3be9125032e1b3c51e8550915f014c2e385cb258a051445746fb813610c411285c70b96085c08c88cf0df626ae85c92c48df71c6c37d8550919f035c1e781190a6d1fee3aa84b90a7637bc25c80d700a6149429393ab1bf2368c69386cf0b0615acaef4775813610c469e45418eea50143fd85271a121fcc40085250ef2035c6c286150eaa12e41f783cf0b8e15023fdc755097214ec6bb47758eaa12e429d87751a12057c2938cf88eeb035c3aa84b90a761fec6c280531b261d5c3ba47fb8a4a35da2a0c4331d3e15023aac09b1ac63a042138d70897312e43aa87fb0b962c242e588678ada31123fdc5c70b96310a3aac5cb1842022404d44b98972014c2e58bbc8973026c3f988010e361d52143d10507a1035e04d87f30b9620042e485cd149e35749e087fb01ae592425496df0a4636143bc82871bf237346ee8df31bde1d5c29d8c7f192e11046454287850e1fcc52788011aba026c06b96df0ef2361425485c70b9a4b2c4d58d5d0136148c9e08a4f119e3762143c2870536035a143cd5d0136035c9e08dd30b9a1724b248de3096a12a467e82871855035e6be809b04ee273c06b88671aba293c3f985c7100217346c287790eae0f6c25c49cf939e035c6ae88670922026c9e08a4f0b9617346ec8e171bd614ec25a8c5f085e1adc6c249cf9aba148c6bb40d79aba219c3fd8a4f1bf237dc6f9861701ae148c6f740d7949e35743fd8df90d9a12ac67a809b2782373429d85311a4e03fc01a80d70a1d219e6ae87fb01364f0452787f30b96200498b8d850ef2219c4e78df91b9a37dc4ec8def13bf1d5c309853b002231fa4ecc5231ab9273e4338d5d01364c5c3f98a4f10021de46c285c70b9a1adc70b89ab8eae31e4aad9600919f14ec70248679aba026c98b8d850ff6383c35b8df28ff7026c2e385cd093a4f2a3aac77d04f21de22a8c0531355040631c88868137040468485330202342465d8d7d0136014c6c9891d0eb6296a080ccbb1afa046408085510a4a4eac5308d928aa332ec04d8d7d031204043aa8d851aba00c408c80531aee28a407f91a50aa221942f389ed139d040665d80311afa026c0c480530a4635dc97b886510ce23a448a8843125a39740808bae8eeb2474aef475580a6357430a91a51aee14949d58d930b06352a2a0c053234a37bc29293ab1bf2160c6d1444591ba431c04c82931a8d026e04d8d7c86cb09d421d42878b92173423e84711c1e59246f1421f893a13fa04dc09b1975035e07f86cd00a6171c2e4891f122a21bc4be812921b61c0caf481c721861e94b6a409b86ca35443ba82870eaa276456887750eaa233c2e5809b1662060c684409b8eea1d5446780530ff6171c10f85c90b9a2ebc5188d931a1235742928721060e0bf40c18541077e35dc4f68a29167a355c1c68d4b16562cdc59c89df2302013c43288671022306457f836d0c2a186441088e901ae210c0d88d850f62111458c809b134927661438baf1aa20a1c1b287750eaa2cbc2b58ad10b8e233c2b389d90b922cd42e68b2913ba1cac02987fb043e28c46c98d091aba1494390830705fa15046bb89ed14522cec6ab838d1a964604027886510ce203457e836d0c2a208447480d7108606c46c28761088a2c6404d8992965f1dd43aa88cf0b8e172c5bf8b2f03062b446844b7f8ada2dfc5d7c52f1b252dfe3ba875500a62b445188d930a4a0bf46bb8a291a9656544324ad18612364a467c225042e579a3aac053044a171c2e5821717862ba40cd85331b250a1e1438d5106ca172c0298bbd0b8e014c3ba8bc30ace2f0215dc1ad23110a1e14381451aa20a1c17d83050232247402985c70a62052c4e28d4b1aba355c08280332b86449430d88dd11c61d5c3aa88ab122a25b415d86d125f23504490856715a10a1e467891d0dde14dc0298d091aee00c40c180ff145221944368915130a143c143853b1ac636a46c24a6194c2352a467c5270a46233c530cd091aba060c2c1477586c61dd251ec52705f636924e2cd770a4e34223bac74b138a1dd40298d93123a28f46848a5babe22eba51ec91d00a608942e382170b9a04640c195df03362b9c5758d5d09c210ac6b849c58fe620043bc93e7030614946c280530a5e35746bb93e70c2a46924d5c9c515c50d966a889ab00a6171c1b2836317990d9602985cb176e0d9451bcc210ad22c0a4ebc4ab2845271602985c70b962f2c2b48bcc9357014c11285c70b96085c962819b028a25c65e588af979a159c5e14777895622322c1c61b146d154602985c90b9a062472e92ed1082211c42588e910d6239c4dd92f707ae347c30c89c5084a34ec693964908da348a1f9c6cd1a1d0a060288e0883e70f0cac140539356014c1f98d7d12e207cc2a880491b26358c65d8d090062060c2c18d8522620a043ab916c8b0736a429b455183e625c46be83f300a6) (ReplayFast.packedGroup 6 0x470494f8eaca0a711c482952bb862a4aec16c52d18876552a965c01d083949f662a927d18b5233e467966d0c194b1e01c8e96a5871b3c06b52b78e8619328b4c16d22d139ee3a18e7aa53f4704b09527f8c4a4c5293ec56718b149ee1dd8216a4b7019c0b4841c821f08a40878536a4af0c04a05525587b6044a926c40b005549067de923183063bfa917d0a5005608a40ce522987825cb2909cfc11d6611dc7d84edb9db6555a572cbc315ca15b45e951d38c4e0fb28e5c1730e8e0af41a351c78c7a1d22647d36f1605306e39d8174975b32846478c1b24722eb28d8cb0d2b9631326fccb0517e737e45f951ab94060d0a70cca032409385e70c8e16a2eb19d43d1516d94060d1a0ccc215044606628b4c5170abd2b6e56d958117591d9e4098766a2b7186caee8fd48f7b187c3de8838a2830e443cd8e2ca26b187c3fd8724a2632d945a2834d16a9300e0d68c02a2331ffc3f8877ca2031e6c3cf94aca1ff5bbc87c50fd8c7e59b287bc8030446158a875c6852d75438e09c802aa1b71e6c1c850b38fee42ca861d65f0ef142e640182232ba235e2859c685140542be0868cb4a11b1e84a4250858ce61e8a832c73904c9418e3fd92a29bd700746f5506180a61072814c45509a5403e5e086f91899402e6148bb70df2309a7fed1911e9f402c8674f2d80a6106a792c5410fe539c60c18e709e47280c1124f198fee0e041a14f119f063d6c1738ef49dcb4a9c0cd4ec3a21e06f2750c11700553a7e5e089e593ca2c32740ce81189d3a7633a879b0c193a6e91787430c193a661029720945b28b46264e958e5a0d341fa4e939e06539c7e74e9188ea3ed2740cb110ad2311a5f5cbeb18a139ee204864c9aef2f9c6bb8c4c9cf32f7461392d11605395611a8a529c6b1bb4087851502e938b63cf860c9c4f14e49c04d7d9afa38d40c28e909c333a6470c81851c4d385e74c8e1e9c1f3c8c7924e059d363a842398e9c9bf30d3c5ef441993b210626fbd1b117b9280e3a287410c1913e627c8a0295eb1cb457a467f8cfe08926f9c52f0efd37be3b68773044937ae01281749bc73e943ab8fa0918306b44604ddd8b9a428251bca371849376637487a29ba72f741a68c269aef0d3c5864d719aee06246b84c7f80ce31fa6e6c0a501c5368e6d18dcd20ca1d6c8304dcd8eb21d748314db1847207ea6d4d65f0ef536967728ec49b4740b48148757204d364e4198ed49b1b35743fb95c697d72fac1a78b109b0b0bac5e14d7d831206047964d779c5a061473c4d7183023c626b4ce691e22409a6b1c24f0046173419d86730c19357638a88190fa9355e3fb87ed0ef535460f781e5042d352e0c1962301b6239c006884b1165351e2398f889a13342477f4d43858600aa6a0c625093e4c52167c2cf0c1912d6b2f84b49a7f0b1418740298eae00a4ae1488d8942223269ed157283116061768f948a9b48fc10b454b821600aa101c9451282248c49b854b0a9a1f7c10185808a3306b43c485189a770164a5b4d3398c60b4c0b58cfc9a5b429487f4d278a52157a516c34d17cd27ee51689c9069e27ea691c0af0055347e14586849a370bb47e74d0f821a05d2684c2ed1f8533f6b6483450c7a198a67cd0a90abd33d6498856e99db200c3fa877c99932ea40af4cc38156029c3aa4cbb86fe0e0c14f4cb58b9a0b52654c53b01fe1b349a089ba994f06fc64bc1bb0055322e3be873705a931fe2ad9254965701040c7819310122cac06581df0aa131e6055846698cf18748074c5f8426484a622c3bd02ce085a60cc0250382438c2c94bcb81be14025d7ce7b01d6417a5bfd76b1ded2cdeb5d94e0965f11643ce96d109ad2cae0108809008204bc0654b1982d2067257fc4bf232101960328061042d2bf62708a5e936b00cc23d89b495af184c8594ad18c3646aa530c2e7194d24fe49f91412855296e0548216949f0d9c0cf4a3d86ae5552512c73b0f0127b64f68a2514630624514c1831de9289671e81851c5527b6af08e4a80a7014ca0a49d980a6591a4e7c0532eb527160299668936f014ca6c467380a619ca4d5c05328992476029970091ff014c76148eb80a65b72467c0532cc922be029940e9073014cb22480980a654ba400c0532ccd1fee02996608fe7014c846477580a659c23aac05321d51bee02994248c93014c9d445cd80a6474a2e5c053256d043e029810e8b93014c92b45c780a648a22a8c05322d1150602986488973014c56b44b580a644d2225c05311d5111602990f684b3014c41c422980a60962112c0531011085e029822882bf597c3be412b9ed20c6c79f410180a6077ca2f40d78c264f7c381409b81f6072409540538b9a026c06b83cf0202014c058815f28b6085c3438d090a4e12e210bcd8d0b9a026c080805302be516c06b821708f600dc2e496491ac635f44e28d6907a614ec04984b511ba23a486383f90bd6112a029cced0202035c02986190c3634240fa8d8d279e364a029c0d7088a3614080822507a2238c4b689c51a12014c6be85331b261b3499144458b9a026ca2d93b9042e035c1128d631ad20f4425a8444897309c44db41018202035c01c83d3044b085c06b846d08f217242e68d8d2c9235a2080c101044a237c4ae80d70136361489886151afa12b425c422591ba23a46c985251aee35f42e6809b28b6358c4dd85508203))) (q (ReplayFast.packedGroup 6 0x92c4e75779842a088c0d051bf842646fabbbc63f1e595dd60a195b2aee71bec306541b94060d1220ad499082a506c3238344aee31cec20d576ba4421832589cb1318b132266448112aecf08944ec8748a0db007400f906d00a5019600e81c500c95d6e5018340a0d741ac2ba4a1b81fa286abaac67d0d02112a67ad3c705b13296471875719e91c1e652856b19391c0638385e70e014fee9fd8126a0e341c46fe50e3829a438aba6c3e30055470e90e91b91282081449b91c2ae8f464421c57418d4e46bab9fc111071d5cf67c782eb1f9d5cbe9e382d6a22f28d488b51b185aa443cb744e299c5246c2539cbd3237229cab96c4eb09ce29e2b94d3dd099d5c8e47582d90bf2567a60ecebb03a23c1a60bcea303a23bba580cb01183a15a460b572188f64132b8ecb65180e0e64628570398520e6c5ac501581fa03fc80a570184360e3ab3dd67b083531be84682910c1122d645a8c6eadef30141cb8c4ea8db14eca3656ef85f20a7a644cc8909f15bb654496df89ca30aa648c6732dc12b16ab384ed2b5113862708ac509ca3242270c4e109da2ad291ccc3d173a312c91c8c06adbb30b4582856b1865414e327974a9d9f414c7675505aa0a2ee2b6dca57155215a455356d9866a0dfc10b56d78d6e3e82b6ac2fb28a95b467d282e51ebd4d0e3499342ad9f3d7c7ce96bb9e9a288c7cc4b7fae062dfaa82cc3507362d6a0dcc1b903f5521ea439504ad5f1adc7c556919ed64be47e3567ba27e2762b39c76f103e19cab38c7230c1959a6388860caccf2c242b38b0ea8b71014229860c83e30864a2d41e783e2079c10b566589da2bf2b29c8030fea1de2859c7ff21655746aca9254a34717d48d151a9807246a2a47c02b278f04349e34b539cf641a25a7c81d2ca52d2e39e877896932d3c5a98b4b0d762d2278ed48f1eb1383eae88ba89c0b3814707847708fe3c72b30ca7914a215a453b56478ce657a2b22c67b08c1584eaae86e124f70444086927b05a5580633d8466abe340343e68caaab4b4104ad255059f365414759477b90321deaaf4c7130edd19fe8ab87fa8cf719ec33f555b954a556aaf3ccab0edd29d6b398a7509c229e2af0c2e51ec957765838569186d570608595c095fb2bf452c55d18d0219f46f755cba7ca571e27684e11515569609094d2ab430ef439e8672a95329cc2768bd2a6bb17d49ae48cf8ee652a2362c6c5119d565627584f89b531a5c6d4558b884e513aa99d0f71d353c8e1de8f22a6871a5c9a1479d89ea118a232d53308ca118c3ce8deeab07204c76f557f9cea14da9b6c38326da0b62a71d4e327fd55a601a8eaca58f00dc963555b9552139463b55598fee1fb43bc5557a72e182436b4ee39e4e3b8c0e89058aaab1ffc3fc86ed27b9553e88293cca68720649a1552f842a07eaa93c4d32665548e9ee84d4aa3b1fdc3fc864caa37280c90754eba14e0cfaa73c6052db5536652b8aab0ad62a9aa61c5370b2a1482a5bcf5f1df20b8c7c254a98eda19cc5d454858a6e0c5408a82410a4151f67bb8ea908ea3dcaa39c47f1f99517e15e838aa8b708440fd46f38ad21bca194c2e50651472627091c8a5e3284c97850af844642ba49fc039127d026e01a809a8a1313b428442ad8dc20ab2931c03724c551563029522858b1e6c1624b2f8d562cba2a3c6e10a8d513624c967ea3b713948ed4d41885a35020b6c16d2ab14e260339388a84b021c0409423804200aa2a0c24f0a8122061168880a3bf00c48ef425b8486096a6cfc0331b3d50564e895a0907f0edc41f40118c260042a08c2452cf5503eb7b928c8def204c37b52d7876e549a922c24d24894ae6a8492d69913137c27492b9165215ac6444d9388d6364a81cd03908f25bb281cd03908da40fa167c1bb059d26c636789b0a81328d473a524fa49e30ca1acc35923f150166848f7888d312c42ce846881eb0c4c07a8316a7cb4f946275373a6e60e6ca9c8c50a8070d0ca8490a6a7fb284c0978db0a7f32fec1cc8c28a35746ac124833ea1cb120487285d6a7d72c0c0908b58a7cf553c5b2501ba0363dca9f2cbc107362d8a2c4c5bb0b1214da807d00f189d4f862938592a7bf0cfc1a2824d1405483ea84920e89b72c2c57c8b0d15aa136c58353cf97022ed45df8bc109b62eea9e5c3a9213a278a51ccbb918660d345ef49d1947255a44e8502ba056408c23c901c859f284c167838ea78f044410b42c5858a0e2a9e0cc330df230d2686c025037e34329dfc13103394ee65b18bc1072a30129d8cbc718b6302c62e8bf517d94ebe0dd8388a7570b0c1c4458f8b1e28aa9d4d4111f1d4e8e75b84771f650b3e14582cf0719163e2c785baa7035ca45da5375ab4a530a9b9cb6b0ace2dc29b7c6d729fa45e2742d0a90ac138a6a548b029c473a1471184731c513a1623f84751d0930366388b712dae30329b2cbfd16b60e6461a5361902251542eb4e9b9d3608929acd65f2c593ec67b28fbb1f623d445118f8aa687597c86187b9044942160558462837306e48425341826a051c0155085843a28ac0db90849d9b4174766847f209543ae3fb90ea82830504098802a9d9711e423e8eca8a83008c2a0533f8bfe4c1c2c7802b037644fa991c219015e429a988c38f037632d41c55307838206fc3d14347877a429c015821702220d1a96cc52f08654a7e06e9310a383) (q (ReplayFast.packedGroup 6 0x16ec51a97ab30262c04be08a2296035d74aff8b012dc9070650981c1008e452429b8db120e6348a0e0c407026604fc95381431a4607042dd44dba47215b426d41b383664aeabb4c0df2ed1575e7c88f851f2a38fc3ab8ff8aa4319cc65f822484b309d414c8a130d261a5c9ac82588a3f2ee45ad839517f909663e685ab0d36147caec82589bef284c1dd82c52f9a5e2a12cc51f04b20d841ab95d70d360a6414d83490b722d647c58eb303a238a46fb451f84ea575c28f52d192e23e2a93ed3b920df13b45444971aa7a602212cc27504ce575c349869b0d2e09cc14c82950536321c2cf85b90f7e1f2483783692bb20964b2491c1183d09667de8d6d142609643b4980084b3284c4b897c50266050c15c82591a52470493e506f8f921efc5098687077a280c12b8f232a42489cbfb964925a241bc60f5521aa7a284c9ee95212a225764c049058aa434b14aa5840f2a415b3ebdd93db2bc1575e349869b04e60a6450995d704ea16acb679530afaf4f7427e56cfafae140aaebc5ab301e1a6c139829914260a5414d87c904ea140c27f84392fae131425f84032b2e575ca2a92650b99575e36387a530266044aeb8d5910025b3ac09cbb9249e5f02c08d7c12bfe5b44be582e51ed600a471d580f8b560b6c34d87a504e60a645098295053609d41b0850309fe10e4beb8403097e565c36396d5062a6044293980eb0230b6c18a85272bae5b3eb6795feabaf575cbe58705130a239458e95c31c35603e0898a22a813502484e580da78e23aac05cb932e8230c2ab2d56511b960269dc91af0d4e2e045c6839516814b5ea9e92d716aa30cc6188acd102656f45ef4b55aa7a60242e98945128e22fc85583c901722d945aa94b115916026a9e980901e202e45b1580990ba22fc5f38c4d29622c3296bca9114f62a4c5468a8f25ae298ac03c7f10c99288e5118f8eb00b56cc0cd580383a23c1295bc40f256d60069ee8e9aafff1504acb55899a525622bfed7bf0ac129c653884ed1799080e40b85d5177a080c5df57fbafba38fabf3d7e72e4e2d12bf3d3b92fce46ba775ceeb1da55786af08f8a83db07b40f18216afc35f8462e57f994e213ac5e357f78f7e24744ec86ae990f09d421e4c118c7a24725bacc1116ea0e6464353679c7e5f7479a8f9126ce3e12bfac0af21515fce9ae93192ed55fc68f4802a9bef309458195d91bed5fbe27f8d23880e131c25f8d22af975f2c75e57ed81d632dabf5c81f2fa55fa6374923cafcb1a9c5c941b1989230145868be7189a2e6c2e081b10f225f921c3c217070e5cbabf3c6a717015f9606986a728f55f8e05c95a8afc313ac55157df812226d25a9c7f916a55f7675580eb1f155bdeb7b8bc0afb705a42b0971b8fde5f62246c48d2e355f5e21e97d708715f663fb87ff1d355f5e20284feafab428416a816303355f4e34a840929461734b7a4bd79ca20b9471d4bcf87722f5a5c1c0b901dd2d1e5a38a71179e4abc5c157d19e0a0bbc7e94a239f8a3d4c7d98a231ed12c76aeb8b1caf9f1d5c75c4f4b8946140a04ccf8901323d2a7d7cf45279a3eba879d0f30a915f364ec9596af9711d47dc4589a0e6162401580df042d4cfe509838b07124cfc74e4feba61602fc0498feaaf934b1ca5b4b0187360e5458057c78eda591abe2c537221e2dfabe1c0371d655786af08fc2af833e3c7e782e51ed15efe3fb87ff10063a6a63cc67718f149ee93d82d4af7b3adc7cf84751f6552a6b9694a8af773e2c7e182ef1dfd5ee60568385051d517e3cf945eaf632e045ce835115a945de09f9173a2e645dabb5c7990b2526f6019804f1379412623c846f2091514e11b8a629fe728b45e04f1b902a514c40a875e9e1b3c6c17682e11e193c6e78d82df1fe5171e2e396372ed55eb6bd897acaf6f41a43ea57b580a6085c052802aaf5b0eacbd657b3a14a01aabd8c13d22e55ebe50191f8aec74c7c1c4821b2ec55eb609e917698bf0ae462f5173818a030485291729ba7374c5db4a5b814a296abb5c5c72ed55eae08588aeaf530d3c5ed57a786fe0cfabd2c41b1e5a00740e252cba0224b2abb8c7392ee15e8e5db97a196060d2c5ee55898986085a82ec4d32e52038420d5051891e5cea340c3850d01412e24585ba82e305c4ac44e6da0964144239905c9cd739ac2398e6cab130384ac45761aec24f32ad7d5af14c55e7eb818bb6af3b2d54564834f16c955eeabd8c26af3708849915799814e085abcbcbc12f2b2c341a88c4caf2704dc0ef805300555e460198e3caf1f2ccc59d856716795e366198c310ada2c126a1d6111a860e2abc5d61107160b0c1c7802b0432086c0355789a68e5432a98c70d0e3a1832a2cc2d926365162590c0c50182483a57dc80901952bce764912b20612ab6ad48aac959b2bec5908af32a622b329b9c97126e64f92bc3cf5f05c23e92bc2ce5105c238eabc1c28b2b3958de145860c90e70c3c4398316ac3304d425c536fa11a16ea81cc22120092936b1b8a4ca06b0a449b75031a07240d4b0c9030af0318644da5037aace0ddc2b6971c86ef0ddc5884f138a62067a289c5130aaa5912737c477206d295e73781831e251e8e52b84e5163d1a0634087a2882b59bc20a577fa78e0b52525c1691d361b143ff8a4b1dad5cf6b9e8f7caefb496c21c50f5808a43d263fcc7f09ad5dee31f84d6939f) (ReplayFast.packedGroup 6 0x13862708a74ab8f571c54856e5a9ce471c64855bd85a21ba41c753fb80c6038a264c4c90d5d3ec6264843497a31ee43e188389003173440095e11f612ad6bd9802a870f0e1c5e84a85a7f601da49cca7f156a2a1449c8ac0a50f1f848e84235846a56f2642cac316a1303e7b58f9105ca3f4a5c3c1152de12e166078bf519092b665a98e9a95875d045c24a8390261b0253ec5670ada2b62536ca6d157e29f455c8a8315861e4440986a7250d2d465e18b8716a22f4cac18a78a09f03aca414ee5847a3b92775ceeb209d591e27b843c9e3f176c33996a88383070421e4f0f9e1e4be478f56198eae5d7aaebc033007238aa5a3cb471b5d55e616d9248aab7011c9224241848216eaaa7c0c1018a00aaa42c0c1018a5212a90c24f00465862a42c239025e5dbaa37c0412a1a4fb4084838896030fdc8678dae954b556c5528b00a8a75c9ca2953f986ae36ba4b8c97124fb4ee4273927ca7ef30c4bf291d0a2db32ac8b68368a6eb086c10981faa11f10f426384389d1756e4740d10f0a6d2d363b496f48edb1db421e4b1d8572101c25f956d254d29de3ab8e8a8edb548421c4481a28e4a8a1c3cb4d017229da0dcc2750371096619a8337070e28ac10b41b98eda06e412c8273052a0a64240843d0b5a5e7c9688b1d05fa209c2d4900c963b06e424085ad04e610f43b6825925a20a5414c85a9163a04b4aac946e963b09643b68273090210f40dc85ad2f3e0a5414c829b183e2c7474084eb150d3a0621e8c271d663a0433b8d2907120bec77f8b8f83a22d6258ecc1f163a2d6475997e318512c76bf084eb2b5112063b681b904b2120440e85ad163a1c6c5a497c709ee5e7a5a4c3bb23212c760dc84810eda096414c829506c620743bc873d2e6e5564b2985ad26224642240c1b90b5209cc2408299052a09640dc876d163a0bf42d686870ede209c26c971d1026423c36086a726ce13d46149375171d2c7695194e7228e13dc9244481837216a40dc868704e609645a4829b0b5a1654133835706c21204b248b1d18664e066288b9d15264abc5b24b1d89b23a04482c8131856171435286c117262d6c5448b05185e2f7c4bd80d3045e5c3a240c4d90d0e12cc27a8c1f184e3a0421f84bf27021afc4bc89050902121458e8f412a9e3eaa9c0d38111d223749fb8f9f0eae3e929fbcb1d132e386a9c0cfaf0eae392c9c98fa8a6eb0e645ac49398e5a24e29b3c6a517fd423e4bc890d211e4b469fc8b58a11f13d421c8bff2b6a3a461f78dfc969306e42d4876d0372096414d8e9117862edc27a85ad0b2a5414ad796492f7a2b143ab8eb901722d22748c2590eda06e414d85ad0b2a5e7ca8284f52c924f9c740ce811d723a447d04e81af7a1d5c562d7cb1f491db613a81b91d02207414c8ac50eda354c2d496469d0309d40dc85a904b209cc14c94e7158a4a8c18482db1f2214947c78f851c7e3bdc7c6861503064692562c29905363e441338eab1e6a3e14101863327ee2c72467cf9104073e3c3ab8f94838313d4ba341b984e6070413a81b9087a0d741b18259052a0a64101979f24920eec50f923d0fda1fe433a8cb50b6e4034ae0420384e6070413a81b9087a0a641338f8b244e0a6c7558d5306c60d745db874b14260a54101846b1d02125c31588cf2ab25cdcbe292d109a65c0494742038406423a0dccf4b03820d8c12c829905362b143b9876d0e124d9c10a88070776354c8c8853303714d9e0e08ac50ee6128cbe34e819f223e147fc8e3e958b09d4139843903820d9c1ae836304ce096414c8295053655649b384a31589035e31980d6872f0e5c7404ac589b21a1ca7384ff08062b14be28bc114de2ef45708b81046e15a4ba04ac5880e284c8508ac5071646429b3c4a326cd4b4696897c0a6cf10e4a7384ff080612fc9b38bc11f1e57fcb075367af8a4284be095ff25a33e4479a86332bad4aee1718efea56f53e4bf85191a3224dd4b725191a7025b925a3d32d23212b160a48137247e348a0e0c25904e60a6414a829b038252145a3827525a216dc13383612a7a1a64509868726ce309440b92bb244e2b1416296f527ba4adc96285d517222834504885f150d2b166128ac52af15f7e9768e3ea5a30a645a381c104ea16dca42825904e60a6c133979f26cd2d1e5a381c10d0e576495dcb91184a38a495d4b4786c20964a4281c1052a0a6414d8687168e0da496885a1077a539c9518e29176e307caec97c12f76470419a81ed014e57f2968c5bb146a49a496295d925a12d1e12c94e7254652140e0829505320a6c5a3813f1b6208e410d821d036e5cbcbe6cb7f176d2d1e2dd8a35183e5764b678b46aec75da426b55cb881e4a32a42c4a30a0607060e08c8784e6321a991c4e518754aee35385d095fb2bf42728b28a0e70e2410c9762960313ac26e8ab08b1f1a9c4aa45898c365f7a270c4e1256a572c37c8f94840711ec7c241c18946096413a8273052a0a6414d84ff03820d5ca73935d103e284c21c84030e92080c02394850a4a0bf4b39821d0446045c6914203898a04e40a6814b0b1e348a0e0c25929ce09d4139829505320a6c95184ff142610e41f784c7097e101c20181c106d20ef458080470a6e4c8c28285890b424bc473a822b16fe5d747e78203201d162611f85889603100c25f84c51426149c58081e3029204dc6914b01903e)))) (q (q (ReplayFast.packedGroup 6 0x2a0654084eb18652a0625e82031d9d230682088c115262a0453192db14f52b365298bad09d62b32541c3772e3a41045da84eb097929de45f94b0897b2f7c5ad8c3525b62ff2195c36103720f6c1b18357065609cc0d884c904ea5d640dc8021052a14c41f186250d3a19d414c8267097a350c205978a897b0f8c3128687097a2b647c5841f22d112f601083772e3a4d9c8208a832b6a2ffc4bc80d510c2243407884bd09760fbc6328905017211045b0432b83720f8c31284c90d3a19d40d88295053200841958d4306c629da5d6c22f159129de34e882724420864a73945f214228d41dd935d0d0e09d413382730e9253e478f890527022eb453b8ad515924abc5884bad94ee294a195c36305322eb418a84c904ea099c139835729ce4d740d885cf053206e4312931b05b21d24012801f021a04442ca8baf1f16107c27a85dd1e3e038cabe8d791a2e36e46628db700aa0caa5d7d35d29ce1d2434383772e3a29dc27a8f1f175e35e253bcc471f7a060c53b8e88988f3c9c79587571e512ed6ad488c0975f0ddcb8e89052fc215ac6238b5f255e2e5a56cc31529ce0d5c16c47a3ae3e1e8a515cab3186513262d581b1837206c451584c89583089c40384d2899306e40d88ac1175a0a64bdd84c9176d29b613a9358899306e40d884c9145712a4aec44c986c606e40d88ac11f7a0d8471441b1852a0a6414d81b90c4a13242498a6d03620f6cacf869d0cea28ac91e8bad26ea16842698aa52f762b625d6c53103712b669e78bb8945706e426483db07c606c453682950532189434e867529ce124cc0b85bb146a09068c88f8a836306c40dc84c909260a6414d8625093e10ac20f8a2b2b3e556426b8531048129b61b181b09457127c27f4971880a1ab426744db836a02ba1d1c6750776209c515931083674644b6781b2836313240dc849305320a6c31284a90a624b54acf867504825f8c2698aa50361090610d93752aa506c626481b9095209d496a867529ce1894acf853109260a5414c829b03620f8c1209375247a1684bf197bb09a62f0c409905b2dee2f145dc8a6f176a2efc5dd82370f1656aa120c81f0b76090482f8c6f16fe46440d9d05b178506c626481b909524b5433a94e70c4a567c298881f09260a5414c829b0d0e0c544b8824126ea0e8cbf184d3145606cc2d0822b04724fdc26d8bad1522204c0d84a2b877a0cdc33942418b760904aa88337145525c6298831525aa19d425494e70c4a567c2498d790ce60cdc12093752fc63ef2120c51b04811a7e5a285d197023b6453744c984ea1a4c01081b90c4a1f2486187bf0f9206e4298827504e61a4c34d829505320a6c01086250d0e0d242e8843b0d3e2b6445094a9154a2dfc201840529de18344b896cb06b645242e691671b62132493e976b1f1e37dc5368baf0eae3e425d7cbaf1da537de450856709ce13b4553497184ce00841b48f232a2257447c785b912e12b6613997bb1786204c56c91491b622ee45c08b451dbe29ba56cc26706d2503c56c469f84e609d42e8843b037214c413386930d360a5414c80210c4a1a1c1ab8361062a1a7c76b94a3058a2b642dc8b551142204ca9e859f03622a425aac4e720dd2b667de85b92c191a7e3e486930d3600840dc862515b2490c34f891d114235e4aca8b2495b32b64111931d2ff91a7e3439243123a16e4b068d788ba31efc3e481b90a6209cc349869b052a0a6414d80210c4a1a1c1a484d909fe107c2e88b552d960d6c8a491fb22ce36c46fb87ff0d3e130494583e30b3e6014115981530223e3c92791d1173629b4626958316c537de26c8021079e54cc4e297e316fe604c21f90e516a12d5627f84d904ce00841b497e51e464f74a8885b92c1a25c47c745d18372107c34d84ff09b214c413382730d260a5414c86250d0e0d5c1b08315055637dc3ff869f0d5a53bc2ae85b92a7a5834c0585d117362a440698b549bef0aac0dc841f09b21efc3e486930d3600843128687069254cc1f185b90b3e37dc11f960d1af2603406692d6ac1b54f453e86a72c19607626984d10d5a106a8f6c6eb022a603a560c49f0a052af627a89be94ff2d145dd91ed177d29a65318a8f23da2a2a460ca6914fe2b044608abcb03734ec045581996de2dac2b48acab02f008428d980f1549417e28d9762a0b7416482d875720bd5f8ebf18502a1cb205c8725453847a4f1a872d45321c960568e893b8b02347445a8580faed260269ee84d2b003133c268806110092ace27584dd15652abe27584dd155d0d1e9108827041e086c0df833700d60d1abfbc55d0abe0df63f7837c80cb007c12780230b2a177403257f1847a066abf2c41f25195d8e010841f2ec613fabf1c41f289d5f86529856b1519538eae094e2afb3206c8d357cb9f225f247c297b31f0d5f1e0f581e10aa1285e01e8a16af831d5c56b57b38c624972bc9c33707020892ba3d76909a924164828c32ae1f0eec168570194925daaa0bc05f084e505a814c02b2ed240a20d9c3ab0365490e3239242ade33a9c97c8eb4ab035654089546f85120b0ca1252318fde5f6432388da9e2f5da43ec84d09ce751bc8c8479b871e1e6c16a4c9389ca324a5d5cf17030639ca489d2311c8d13be03c891309dd2b760f4979295b72d246a94a7d95b62eac53e8adc97572b6cac08baa94f32f0c53c856d14a1) (q (ReplayFast.packedGroup 6 0x17841079221232206cc6d18ab30fce3dc259fcbd925325092562c5952afd19e62d582030b120c5c0df8065052a4d7413d825f0cf22dfc87c8bc3120a368c96a8827232119e603281bf040609ec12f86870b5608a42c4831705360ef4010833b0cf2189424992d51e3e19cc5628c470592425cba64ac58fce564c5579405167e507417497dc8cf34d74343843d120a13d49348abb0cf23dc4a3e95048cf31f9cac98ac51b463aac05c8b64837f09dc2d596e10cf2319c03282030b120c5c1148021053609ac0df8341067e1fbc108979b0bc210ac02341bfa9325b8433c865f004236941648a35244255fc10d81bf07c61084aa2802a9b4b319c01094e72832464416b909d02225fccabf842b08423e2c26789ed0f4501961018589062e08a42d5915500ca09dc14a8da516fe2f645e194251b464ebc8c84da5a9ce0b5416981bb1d16488496a406584060c5ca73935d1b4a09ec14a8daf04ca10ec21c801f2c4a0b5441380649b4b080c18b94e726ba197cb7086750cf20b3c4138c47a3223dc2167c2d5059e0b4a482c439087a13d420e4589920a162410182290b5628bc4f08109052a09dc1c48c46920b14c42c48081010e01b408c8203045216ac3438021061e042c87185270b2a09dc14d8905057a433c1958da31b6d345e5498da516c90caeada971d06ee0cac9b284eb1f7a3acc2b58a0f81722d7a195c4f506564d92482c2290406165418785ab29ce1a1c16c9611120a24f427a8a0f1bf23df480b8c32941f406c228d58d09d61142482d097004255b410997690bc21364482947d08a35634bce8b5701de08bc42d912103aa06b42288c4a8b1308a45078a45040616aca73935d0a62149c2c48439087a13d420e90cf28c2396c13d45898452283c2938531148a5e2410185ab29ce4d7401096e12832319c33a86791a2e1fbc2ed84350b12433c20e84d304d649aa2c4d46122aa0e2c8c890231fd240b4734901d0b123afa68bc5ab18ce08a450785270a625e2410186871b72433c71387e71a2d389ea3e95932bfe2b1655782eb158937debcd833e9b735b8433c867518ce149c29894e728c245541c591911b4e3fbc812902d2042407475f96e50d9e0414713957696af563405c979c941f2d5c3f78203045216aca73935d0d0e00842ed8531087a10d4b708c670cf2283ca098c93083a40448714c9384d65262507c7f10fde21cc84b8a352442480c2938219043615842698c93161e30cc7608a0f156606247234cc59f1e4704b6e4c93992624e649c890499273b04507958d2f3a1d6c2758ee896af080c2988b5704f610e40e0911d1b5d2d5e2988203061e042c15585ab29ce4d6c08c822926ba1a1c010865f2dc23244a0c8c670cea3314115820f042617742e384d32e461d1c9f0829b16ae5c745b28c071f163e3c8e09273192653625abcb571d82345eb6e8f7c998b16ac633802129ce5064101935b1922197c298830f04524d7434385e109ea1094293814d0b2a331418c82bd1ac61d1c19e8afb1a2e2d5cb8e8db796ca2a4c7558f8f1b4b02e4b6e4d179ef63ccc7be946d1ee92d5e5ab936518cb5b747c74b5798ca0caeada936710262ffc5ab80d506553316b70867529ce4d6c43996e52c2233e2632cf8f0eb63baa5dac23d087a13d45da4bd9a1224c7c5ec4c47a1222f668c88da317852ed6bbe81a084534f8c044823d0b56539c101819f237e5de48a182292a520b545da87ed071a464404491bf2ef2067c11494e705aa068401090911786368c32f96e1263219e414d9774976b539c9f1935d011250d43a4823d03425de433994652dca4b54bbe4b5796ae2d845ae974316bd2ebe823902705de3c525d6c26106892cfe77e84711d2d2b6632c8acd84c209ea557cbc310262d1476f97b0955b204c275827b1b4a093c05c83b3167d10de21b8daf04f52a0e9e382d094ff3e3ca748f0294db528c2ae4a6988121572101c1b10b5a080a515c4a903710d1e16282c3301d080e0dc84a90372080c31283ed003244440d88299068e2074515869d29ce56841b182d52f9928ae0dc862500421a4c53644c9a7ce2f0a1d1d62f06d10d1e0d882030b561a1c60f8c27185220345438b591dbe2e42101c1b907b6080a195c22f09d602e4899420385360a5410180210372132424983e32b6606c413985312fe1080e26494e70372189434e959f09260cac0d882950532080c40e95a1157a0e8c8c882d30a622dfc5e28bb90b2a29fa101c1b906560da41018523219d080e14a832b06d20a6c01081b90992124c14c81b104ce0f8cbcd827304ea14c42ca8347145629a4b6e8f8b1d9e5fec1018a9294d356bca8284eb2f762f0c5348a81968a4abc5c04a6997b215ac5764a2b9f1e56bca8288c189d63ef21a3c531077a189434e8021083e13d478f8347066e46445bf8bc514fe2ee2195c36103720f6c19584d90372132424981b1052a0a6414d80210c4a567c34e867511824884b08820f043604b42f084d30fde0f8c2918e85127324e427596de9273294c5448ab3155e15ac7d984711d6d23061b18357099209d419584d904e610ec0dc849303620a6414d8349118216542989759062a0aac51587a315022a245598a69127128ae5158a8309ca2ffa541caad2b5224e2460c62529ce4d74acf84d9092614c42ca831505560b6400f841d09a603345418acd1182) (ReplayFast.packedGroup 6 0xd1e03285a904062b6c18b82db052a019434c86950d3612bc25484a3092e00842db882b010e09dc13485270eda0d1c74e8c911b7240dc7b84347861e00844f88347192236e480b92b49057080c18780650d3612bc25484a3004210f4718865919225bd416290371f2a3aac71f8f711f1603ac4154c919f7a36e47be4adb80ca16a4101829500ca1a6434a869b095e12a425184970d0e008440f8c9115b6021c13b8269086616dc74590371ee2455474ed79b28353a2e04380810d321a5434d84a907764cfc51797d329c52b6e34380650952080c64882950d3612bc251843d086a19642db8adb1d1640dc7b88eab1f16564c0758e3e9d170084032869904061a1c64896f50d36207c2518e9d07165f4c165975d09f2455420684ed201e3e0a648cc911ef93a2674e923c9cd3101cba34e3195b20b04b7a4e2784320884bfa4db99aee13b4ac64db7802e4fc26d2c149026e00aa662c2d52e7e0b4a648d7972b265ec411b86a709da46ba642c23b25e131e6063804697b3128c0324b51ad962d421a1d79b06852ebe2ad8216971306140c48e3096a3452421c8c0120c12cfe0368ae5849e09ea562cc792f3257f2559c35b2c81019610180648edb06f47e18f9b1d663eec01b95ee8b175e6c9d240658eda162c0a580648edb0c5c2c5c2030b1512e612780230971162e0328ab300ca16b42c5868729522f045c08ac514dd162e2c594e70eda42449ed935d0042019414a923d1d3a18940db92212dc20a6ca3085ad2122042c29390cf02925cf459f84f914fa01b44dcc0d3237257523b6c0650b5a2aec5e1858b0d0e1db430e8ae513712ba65c0974117812aee55d858195d2160477b4ae985d60ba47844abb9ee23e0c1778ef48edb019414d93750b161a1c98c959f15765f8c2698aa50eda2b947bc4ac58d4e5c4a55dc065052a162c34e8675247a567c98c829b26ea4d740e38687103e2aec5e194a915ca3de4ac58ac495cb52a45e197972b2608dcb5f97130eb21f84353936117112b16a5480211ef213fc1c384d704f6100c6d78d6315d23fc478a9047127e40ca55dd4e72122570416b4ab380420a6c09f823922e645fc83d8aaf810a01fc0154aad8fde5efa53cd7972b2613a43f34a49806e4f52339c08923a9193611b8a6e8b1716e4032440d9ef23f0c1758f8a870f13fc19ec42509ad06f6840903d0eb61d7484141b1940618349ee865904c2101432640658b160e1c03281b1081a0cf434390912e7a29243b6961514fa044c27c86a709d60a54a04953d0ce606f2524c40d00ca06c419e8387212228bc56c858b2e7a2924a7393db052a2aca524c6870042565ca6d8ac48ce74744bcb45c7846e535a2c5c40d011242241c3806503624244085829b052a450c2c5865f0c4a050c59f458b881a0224844838700ca06c4848810b15b20a6c14a914300420cf42c586932f5e09ac524458ba9ce207cacf85c727b50e1e03281b1081a0cf4343829b070e162ca9e94a90ce63214763900914dd19ce5e18ae52eba29e4b0a949909fe09a41358aac870f01940d88089033e103403281b10d0e0cf45a88bc3070e19cc7be46bf9d3a0e3a339c5670ce6405a1c3c40d00ca1a1c19e8b511786059c04481b1034208ac40994a9052a0a6c1c385d9128e25d48a186bf026629260a18531167d1afe343864f0d7d0e1e04491430eb61d742b3813302860e1c339c26b0ce50e1ea548b3f21063bb4bf283868ce752645de458b8fce2abcac9440d867a01940d88687052a0a6c2069091221e19cc8aa858b0eda06f65d78ac5080606f22c5d0910ce6455434392b127da162ca308a35002e011410c821b0dca57f452484d9154a479c76081131ef929267bc84ff221a58347be46738112067c8a1858a881b0cf40328687178652a45a8840d2a7a2b845c0856d2e811036343833d00ca2d44a548bc3052a06c40108089033e450c2c58389081a29242b38bbd0ce6311a524d7e7204d103619e80650d0e10323b6c4ff154a5012339d17d0ed2565a2c5d461251e459ca73440d96a2524451c91311db22e0219ec06503620c5c2988065081a207c14d82950362539c9ad8317061e042c0108abb2a5208fc0a68673010209a4a1285bb0a4e2924bf9858b0fee0cf4bcc85928b170d14bcd858b08b654d41124673861e0af4a94814d29ce4d6c40f935d0ce6526413d865f2dc2324498c8675067a00842dd852727c25c0410d806b29f210945528cc5206e3ef2339c14d29ce042c010826b23260cec59f90e30ce64c1c3b64b3f804210e4bf7843c9577019420682950362539c18b830f02160b64559ca350b7529b6135919304c9103603281b1062e14c434b869300ca06c418b8021052a0a6c0a6840d077a1c3c50193a52b2e5e6c2cf891d0d5a2aea206c06503620c5c0a6829b052a54a434b8693061e042c08c86870042463c5598a6d263653bc8b38d430432086c040840d04c601aa536c23f0d0e00843e48f7d158a5ff4bdf82190442088c536916730192b16ac0960c956700846bb8df92b1a5e745ab84e9102e5afc6898eb31352193c03684ff034a348c21c467982ce162650193a4845302e45a041bf97863c34aa041b3877a10f448287471e3d01961018589062e08a42d594e7004201940df8295053619e4043826929322cfc5628625085a124c96a84232b3e5e6c26783450fde))) (q (q (ReplayFast.packedGroup 6 0x3fc67fd92e308393fae7688bb69c4757cc7cd4bb59c462ed23e5c7cb103d1d9e8c187669fd30b6c1d84da98f9a36a2765c66b1d953cae4b390949e53557c7ea41a3a2b6068a791d34d216101a6124806900553c56a7b946927b91afe50986be9d834f1c7604bd797ae38fa768d57116b10e0e1c18a829c43209c7104ecb8c2e1a4487d90e69d8751ac7274ec1aefe455c53a4e998e3652ea744d33b1f2116362c690849d0b1fbc3fb93b29cff4ddc290482f8c3620ba73ed0a5254e067251fca3f28821d0c8a74e699cd23f4430b8fd29cd3184c3088fd49cab00bc99b4e21858a1832703d5bd2fa934f610c83b10722092c14490a49a2f3d9495d8f8a996b4c7c8c84c978d62527a620cc4104662a42648c221022e5da2632d113066e1822194c3291ea5310653e8b0c95eb1cac57a4bd99d962f622c8c59108c52f66b908ed0976b39fc73e84771c41145e01285171d092dd69468ec2968f18ac20e44ef81d613ba58ed5c114e92af6b688f8495534bb47a24aa7af9e3af2542d5c709da4c8a53ec2371ca929d6b878cb494db07840a74a498b6a0192507c09d01c526e63e98bd892734dbc1d8491398824e4a427c29901311dbe74c91d68cdf01fcbb7464d9552159c553458b8eba4972270c7ef300d136e3268bc0897b00ac292811689730e2498f8c96896b06540208191027a2bea228c1bd081a2f0a09bc13709710e1e4ff843486575af423d8a4883671a4c25a4099813204d60dc852f0405026604c83db013204d4211842d04ee06cc66a92d900c906ce0d995f100c906ce04c8135084609dc21692d91e4d04d604c81352e3214bc0324135804204d403295e70d2654c4791865904f504d604c852f1e4d026609a86950cde0264270862305360a5401084a3092e54a438885250b5239a43068a69109e01b4043858b192213e44dc8a7c826b19bc2708721026a09dc13584e10ede19d433780992a52188c98c935d05360a5434380210a660c3402381b3065637e47be8f71070e28d46a18e892f16019ca7c840b12710e1e15584508657193ca4c89f1151231949b296bf0b5a30c20d9c29b026a09dc27080990a66011c337830d0a4a09ac3b786752a52188c98c959f29ce4d7414a868700420cac0d98e892f161094760958d16ae13ac75941b385b20434bde947d0c9e563427596bf1aee16b40d98b570abe1094759432b85b652644f88c132f7a0cac0d9c1b32bfd0cae02390870042071c2d6937509b613e41c3802b09d63bfc4898049150a391a0d9d71d06ee56d42b58a0f1c2d04d6270876f0cea19bc04c86232632567ca73935d05360a543438021036609a404080871a86021c0409529004214cc292830d2e020aac09a832b1bf23df47b88451af1a16b45ba84bd06ed0caea4c8c13284a136c2dd832b18c904d618680872a525ef453682d928fa01b409a85ad16ae3aac228818506ed04d6ac6806d0042146c6bb93752d7e46e4ac5875d026a4a0a536d7bd2932304ca1284db0b760cac7558f911a2e1d747b844dba6ea136a0d9d35d04f629b421c8e0723264d74311853303660c3419d96728cdf026427080210cde29d455e8ac38a66067a55ec02109c2188c04c866f0d36502c34a8a75109e09acbad829522aa3dc42db8f1494eb1a6c311940b0d2a0a54134975b0b6e02248aa8f151ee1213e13d843d087213c45a3466f89c257c404cc4e10e360264043808104d2198498080212d8a4d0c8a9874b09c2188c14d82950cde11ac34a965f29da1c245d4862b2e6a109c20284971d3a331429985b7267e46447c58a752f923e4492e94b68cdf0264043808104d2198498080212d8a4d0c8a9874b09c2188c14d829526ba1dbca73931910020b3c413866f0b5a289455e9191083a14ccaff97cb177119beb62866e90035e6cb64466f8c464c649ae80210a4a14ccb8085bb26ea07c4ac590052a4d0266270871b0cc209ec21c864b09c2008404c86951751026633091532d8a09ec21c8daf0eea202c5a7864b2326093c21e930100424d0c270829b052a13fc04c918d20ae2c749eb4099887a13fc21c84030966136431193190d0e00842928533210e011cb8085bb038e3a24978822b0cde2b0c4008bb51d563fac42790c701312b0e5618bb51f1d2b0e5618bd28cdf14ccbde8d3d10010e5e1cb866e9a7b57fc5dac9ed29952006b3083b317011386793834700ca022434d921105363c9c1a380892286019434c86952ef2067c14a8021176a09ec73496a9028616dc2d48133092e207c03280212b664adc69e84e110013c9e330877e976b0084127826b04d2008c8c9877f087a10e41a380650c9636bc5da86950d3248c48ae97eb24093c8e38687b90f865ffa78ac481232136a634987c91b512f865f08c3c820308740804f0d955a53ea776d2b115753bae054936c94d31d0c5344ee98d065ee2512c81d14493b5e3cf97828a9709342a54e35844238d206cc16101b109fe3ef827e864f0ed41934d338dc234ca0c5c34f031539e66478e789da7170486b43c784960f1a767c3ad27951f1e3ff90ea8f7b1f1c3de4d63849a358a080c20f02013b1e509923a9d7f495496242cd859a0984b7a4adb89e22b6a745c27b1b5e10ea734c61d1c6319643064adb9cd240a2035c42500d5162e501858a826b603c269813526e920ae55d93ed21211db655d94612121) (ReplayFast.packedGroup 6 0x3e6a50bc6ad099e104c4b884d301be084c10d8299142d29ce35684d301be088410984cf082625c41398a7315824f4a539c6ad099e104c269821304e6088406f8a731583067430192a694e725c42fa86ad099e104c269821301be09cc56093151daa192c31f85fd0442180ca0d85c900da03342ff929b26aa04b4aec8cd505aa5d24539503b901e30d2771c36727a52b063018ac10961285e9fe929b03f517262e486ad09a6037c11082130436133c207841312e209cc50b864b05360a642fe85f50c06506c8cf929b258a07ec7be8db91dc65e7250bc603142e4f4c301919e942f285c560c03f233e022a50bc4b11daa307a0a0c141062d17262d485c88283050494d45c98d5a133c3238ac10b9224749ae45c98bea25c435684cf08264cdc26980df0442084c10d864b1582180c2ff85fd20764cec76a933f207e285c94d85c928362f1c097810b0eda1784bec87ed13b540fe35684d3042640ec4b884cf0c9618fc99d85f5266e3b542fe85ff0442180c139941b178e40fc16a963b26a94cfe2ff85f5267b16ac392503fae92374c81f533b8d5a133c209897109a6037c56093d300761e0c59582730c0634b281dc6ad099e18fc209840f09a6037c4b88ac10c0640ec9e9803b0f060d845958d2ca07717d499b8ed50442084c301827320764cecb6e503b8bfa09cc2fa82210c06162499b8ed5267a37e481d533d84e608843018213267705040ce53378b524c52991d1532d8a1a12983c4bf28814bc6b619226a5c724c44234c6998aa1a3c634413b8042128401f805f206649ac2638169047a04ec91f8afa85670acc00940998532026493f4c118c3a54dc3318c1126b94b6ea658ae0a5b303aca4052d7a7a64cc402c805b1aa1358e87c8d6329314096a6283f706813f76123934a91133f744449024a04f540cbbd8662a03f05bc19f425d91ba239c46f90bb10960972001c00315ad3fbe30c96269c07409c7f78fd7204a27dc80f4db59ede008c1878db50636380a933c0b10a6217a2001c95b12c243b44248285000601da256c5ed0bce12b2004c00927191e3e3c78bc5075e2d123c7c3ad07562d9a15bc78f056e499a95dc60d04c25eba5e8c62317a14ade0109484a0f708e40108db120f62abc8a451a1847204fc1b3819d191708e401083a7234245fc06290a4975f04fc2b2816504720084a4291a094db426c6454311975e0892084c10914d906fe18881bea08b186c3824aa7954e3ada60bc6b71d71173660b8f3484b3173412c50439efe1adc7bc503ba076410c35b90449a6b093469a80ad291d4ad618b927595762f0a81fcf811db71adc7bf4ecd861a14d41874d8d9db63632737cca722cd363681f8e6f1d89357617f83409aaf4cf45014bd997b23b323c9c7ff0fee1fbc00a80191835147e3f7833714e90dee28f8793160a0d841bd479386f6147c1ab879286f70dec3c8c84f183d0dee28f9275186a1c841c99275186a2d6c28f830f05562ff454481ab0f222e4c6ab92b706f51e465fe9275186a1e4495a4d57816248cc2d58c308f2b48446c64793a4ea30d42d58bdf0f2630cc409817716b608b45fe839517720e4c618978d2a32586a3c9cb5b17fa0e545dc9275186a0e4c509879518621e4c6ae86870d2e1a4cb2f95e50c9e5afc5444795a4ea16ac61a4793a4ea30d43c9879516b62ff41ca8bb90e2a0e4c5098363295a355a95bc27d053d4ad62cf8c2ea4eb49d45ad52b1ae36157294ec21304420672945d79b21660d12941c47f2a5549f672d83f694430b7c07e8a20a4d7017c211808aa4ab0a64848524dadf20d023bdc73d0ef5490e254927e8203291402c8015020207a42a8523b812242d44298967261202fc1cc9094a3ef1e2c1cc91f6a4630a4c3425225887212fc21e51dda3ba44f2908ca131032195c32e97b6867b0cf42694765a8ee15b43b2520581e20f2462051e7a9c2145c9264b5596aa30c229fc7ef0a7d476610e952ea3831f143dd87fb2ee545ce7bb84731f0131ee2e185c118f531fe1108c7ea2b75da4875920e974f1a943538ba6a02f405c3ae875b1fa5455e1de965306d144ce0e1908d2126085a875c7ff2df2135a0a3c147008d096612c927a87e70f141f94207a1d6081a60dc775183528fe51f9708a1f711048ed50f5928e08248ec478d901e1a3cb2d420789ea100c103878d09a943ae27a84030fe21ffc94e4387870e10f2872c425274d379e335828499e30c4c4ed4671806e19c25d9cde7176633c286bd0ad01dd42c60cf823d21e9420e11283371389420603e9142a0eb0b9ca1f4c53952e13946294fe380b2038a50bc05f142d2fbe5f78fe320e9324610d8c90a0df0edc5ee5061881e3c3211ac81504692da6022967883ab08bc05c81d481bb2da406e8b4296e357145b8505f87c6011a82dd20d2c564892823c9150a1940f60278f3a8c1345c430485baa06753441f64fe59f720bbc77e4ee79c9a060c78246438c863b9a732c06702e92dae5b88b6b0ad62b2a5dac1831e0d043e29b810f0b42354485485208d031734340822493e727cc5da81831c092fbe31886391fc92c5e5f78b1702c22bc270ece1d0af23992816d7370ef229d400f94288dc7155432386e30e91408e146829ea0431fc43fc87d4a03b058c9df47df8fbe1d8280dcfcb0d6e3f32807c79710361f527f5d79f22e23faa804c9d90835)) (q (ReplayFast.packedGroup 6 0x351423f9283012250c47fc96270ce2239c3a581770026046c1b483051a09040e0818a6103723532530c96b1b02269e4b5935f1ab217a401180371af209569f4825484b7034412d499392d618de5728022820725ac6c0863712d6008c127827b1ab2040c31b85e901620eec14f86d71766185401183bd1326269c184836902ee26f465b49a7996e50c44738d531a0a359442b80932511264e6ac9371004618cc3a5925c8c6f09cc4b58d811ab217a405883bb053e1b5c5d98037004618cc6bc858b1a99040e2f483bb0c6e1b5c6c48d5901622ecc01b8d651aa6363c334810292d709d46ac8023077a353413b8cb712d6264c6bc97791656210464788e9217610946af854913760c6c9b44993804609dc65b804f0bd235646b689572bd62a1c4278d8892d725ac3308277196e09d46a68d7903122c0a4b5c27704ea5de24abd7ed1ad924fe37d8780919b2dd4a0448cba44e0f6c55248abaed21342316c04f11661d5c3164821823a497a316d0ef15ad160e30d8e1486f311dc4b5404b8c2e1b3c018882f15a2577c3d687a711ba239c437804a821f159cb0d409583de028c2c2932919a21814087404b927e160c11688ab20ea06ac53086cf01fa091c01c83bf134e232c1bc866b110e012c4c9862d28f5012e02580951041232e39683b7119a232c4c689570d62529a4b5c6690126440c4b59288802702cc03780129dd703fc7914993ad9a264ca5346d18da214ec48b892d0ae133b60dd9072905f20bca1547058c2e1c148cd899a947f03ac017884b10ae01cc005910692fb0bdc17a834924dd1f7e1d6829e8faf1f5c3ef41998d261a6c509819912fa304450986930c3a09d4b2f92ea92fb1a6c30e911124fe200c11185ab0a461584b658d79258a080c67641998c3a444493f95e92a6225f413a863f033216ac85c497dabd22f4244ad111062d21961b1877e837f1d640df41c9812218644da83bf0cd6073c0e4802f135a261c6cf880f11ba0394876942f0d4e1b0c4bc820d01f20134704446f8602318a09dc5cf030a15da092cfb508e63e847da846f1f7e3ed423b846b1d72049429185310a5e3c147268fd31b023f2c7e393bb085a03fc36685f502764c9c7d5853b0a1e24544be8895218904ee21692d70a465c2451f94170276131cbf141258a623ed4782806d08ee3ae4297846b1fba17e47e98d811f963b9c7758fab0a463f1c07f8125296a269c4329033122a14e4b4841258a5e3f4c2918fc70d9a03fc7e58d81006240cc29c90cf0a1e247c43789a7024a0b6c0e3934705a940ce20f80432066019c0318d51265d3ffeb7490cf05a93bae77585231f8d3bae01880ff00da3f2c773853b1dd53f76018806d08ee3ae44468523083e3f2c7e38fab1dce14ec07f8eeba7a221048cb4e6f82d22024b994d438f5e1c02080d29b2662052c08047958742350a38ac7150f2937769328ddc98ff284c7374c41878a3f72080d26702012cae0198e5c8cf35d4c33c45178032145a4a7d2671655111693384448f231a6c3c8451f8ffe147a49bc427260d20ee01f926a8d171ffc63f41bb83764eaa2c8ca7d188102ae055859080c301846e6411182223baa2bed13b1282449c89e9233128e25d440b8fff10764c2485a868b0d4e139c3618611131e090c3198897217a034c8dc938d077216fc4a489550e62241c9169159126e15f41e2894e9c6b502c8b64331844638d206cc0d906610dc61cd95a4864f0dc41934e73872639ca87ac2db2f8941769ee905ca1e713b48e14d338c3e34ca1a1d50906853c5e01d8f1695bb010456e506589165622771c24b2f69350e5098d429da70eec98846c5a1ee1b12718c8111da5093612691ec949b18fc5264c71a1e64f32634c1c30f4256723cac363075a1e525b5c81d0f022d3c8324a73840a475a515c35729e125de058949689771e2454e4441876e203439687ea83ab03540d6844103aa21d4483893709761f844bb418da1ea06324cac3670efd260632f8e3092e3204c4078c70916b08b41178a528cb746fc26b45c98b565762279c0f3225a13ca209c7170cb61dfa07dc0fb1302026a207c12f0d5a134c1108213099e103c4b8819b0b9204b42098a371f79104e35684d3042617240968413025e133c20786470c7e25c42598a2b20360d8c53882130442066c2ea95d908d658b445a85b7303204841cd8ef71dfa0a441d8836b132a3bc2515c6ad12e2134c20985c9042604b451595d88bab2c6c2768a548b9325c435684cf07de103c2698213025e08840cd85c9184229cc5438ba3184a08dc2ea925116d52e8e4098c2696d7309ca578b02953713b46124a738d5a134c10989710bc2206c2d48a870bfa17d434e8c29183e1a3c275907e8b934b142f085ab0b5a202c2d48b6b0b922e8c62a8a9b18d23b7a2e4cc270ad62c0a209c12f0d5a133c31f864b04f504be35684d301be088410984cf082625c4301812f007e00ac045827322f504be2e48a730d5a133c31f81b9025e1dfa50bc299062d04be2e486ad09a6084c0968a730b9217d42fe86ad099e134c09781b9142e25c4325863f0442180ca0d821300da086c06685ff0e3614cc0ce915326aa0b5414c838d1dc640febd18f709dc756d48dc9566942f1ab426786470c7e58c2097c6ad099e104c4b88a730b92134c06f8603142e4f4c01d8ee3025e34b2560cfbf0c2a) (ReplayFast.packedGroup 6 0x43562e285c32d014316239968c9d1f139caed4e8d8b2a30ba741c5c1185e16fc2ca8c3085630ac43c392849cef213c145829e9c67386c720847f1c9d38967b9847f1f010de67418e8f1d1a38cc71283791ced42e6b798e228cdf005400e866ea10708e4010917f2edd41d66d881b520f51596010808300fa153209ec13d0aca05948a4823907564adc0fd5073a8ca10942138b50a0db188cb545065901e4802831d39300a252f2819c273210d40268aa8f109ff309a412b808a9fbb05ec0c096c69f6b3c1401c8fa09cdf3ae4c018f908027004c737493f802624fa04ac013012933d60098cf48623004c1884bd180262f42796c01325ad30460098c109987004c6614f2580265f1a52dc01314b53c8e00991c09e3f004c9584ee3802644ca760c01321053a76009900884b3004c12c4e9b80265b6225ac01309690e0e00983829d33004c760468180261a02707c0131c1d2a0e0098a829c5b004cbc941b3802606ca562c01315892bee0098afa95bb004c56e4e1580263c7a0f6c01303d937be00997da9b77004cc064db5802641926d3c0132685363e00997a49aa3004c6a84d8980263b8a6c0c0132cf5292e0098a4a9af3004cbb345138026144a6b9c0132e5d35b600997229acb004cbbb4d5f802641b24e7c013139d356600997549aa7004cb004d4d80264f1a0f3c01303cd19ee009867a9a93004cb22467f802619fa232c01308c935160098e9a9a0b004c91747bd80261ef2678c0131e5933a6009913499c3004c83144198026106266ec0131e49335e0098dee80a7004c02949d9802627624e2c013138926de00989b6923b004c48e48ff802623fa475c01311d522be00988ae9073004c41c4809802620223fdc0130ff51fce00987f28eab004c3aa46fb80261bea324c0130c91154600985508897004c22542258026089210bc013042d32de427829e846308c4a1b912303b1322602896269907004c52d828e97e304f49ca4bd38032053474c4b8997123a1a5c2cc8317e22e145e94c67845e2a225d9c7810cba33225a4c5ad09fd153600982390a992b96009819f010648ba530c23d233d269ea02930d2e91264e21c85230ab925ae70489648f8706b461742c980320b24a01470b86c60e8438546038836180c01542498c46092437095b90c1a1ee43e1854081b703dc06d495781aa2ffa435d5b509d60dea401d45b3011036e0e380da8ffb004c3f787f70ffe0e3cbd544af80261f3430f84af0ffa4032257c26b04ee14bc3e681b92eae319c30f8533094612bc2d480470d2a213c14a8e9d1006211e38494ac9007067c30f8663081e489c6478f788ffb213cacf935d0cea112c9be47f58eae3c223ebd305232e15ac9c547198e365732385ca130e7a27c4b86952504c21c643858e2c8f6701149f645e985ba0ba4779458f8fae1eca217c2192f4d0ef61d4900e87770ee42c742278026514c9aa4223a02e5a2c7be40098c660022092c1251fa10876009804309422bea10ac07d0106329a035c43100d506fe88b829e82074a34a6293f92395008e87f80688027089c2178023049e09ec4c9842f044e040c009822307761fd410a83bd10061e04291852f0ac235e40ce92c50bd216a42d593bb26aa17e416c8993108e10bc11387fd077608741898cf123222aec6da8dbb037e369a423c0130a6210bc1139301085e040c0098223042a200c29185ad0ac235e40ce92c49053024c3349270885f21ac2174807964e049a217c2731b1e32dc1138d810046004c2988d050c5a35e2113c42f0206004c1118215077a200c113880719d235b46c4849f16d20a642818d050b5a58fc13a8d53033207445a48d4d2a265e72403c4d9044e09dc217810300260eec6748d8912ae0a646a981992b6a14c48ec4227844e09dc21780130c42040c011824307760ef42f482751a9a33a465b90d5009e16a41f6911109fa006468284b326d61ddc6b286d70be635146af80910782477c16d82df26691dde1e180931051089e13b82270206004c6b68637893a140a113c227100e13644d384d3085e13640098223042a200c674895708fa14c429184911af2066c2b096da885f004c31087770207040c13a88471ada36045728bb282072984933896b108e004c1118807044e1fd410a88030206108c21787811af2067426a856307b632246b6410394c2499c00980230c6e10846bc89ed196e357c0278cd700ee210447490bb137615246b9931d02052f865f08b0695cb0a6c530cce9109e298413a8ae51b022ece35b8d8894c32984036884712d6004c11188031766108433085631af25de44ab84f897672984036863694c32984572c8471ad929860098a610842108c66e884f0d6e3382530c227100e211c26a896b134f232c009496b908e17a21f9c63307e5211e427884690d714bc0094847934e004c20f842b085a008c127827b1af2008c1de8d811b1232dc6af8611009e25ac6828cd7030622cc9b5916f108e1d2c43593c306d125ae6c080230c6635e400992650a6a35248ab8d8f12d60b6c96149a7802610b410a82230336264e298801292d71d5c6c748b5916a410456445e98fea08542f0431b80fa020c01541038046352418d8d4c802725ac6c0810304e6004c65b4103934e3532009c5e91ab225ac9af81031b0201b44c980230c66013c01983bf04860ef414882991b12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34e423f859508b11f766b780b50f6212fc245893d0bb617742c6805308322764427893716f215ccb43969508fe338a27dc0950a4a23ec2b98b79006e34746e887dd1b9e13ec6ea47dd96f223ec68e87b11ade122c05a8573153e13d4218884f1996375cb4a847f18e6373a3d8c0b50b2a15cc5bc845908ea11fc6f480b5109e16b45b6445988b202d46b785730b8a170463a85ad09ea2db222cc5a9016b11646b780b50f6215cc2458abe88b317042df80b518d617042df85c5016a305464640b58b3a025405a84590a4a170c2df8c7d0b8a31dc20192c9165e290c04a859f29ba2f546a786fd0e4651146378b8488b3140c6b740b58ae602d405c8b7908fe1ec447d8d6f012a170c2df80210fba2ae4281884f08062df469c8dd708b20fac709861f1a9d02d63d885bf14ce15cc5bc85bf0f622dcc23f85c516ee279c2e18b7b11f635bc01b83bf016a140c5be884f0806161469c8e011bae20b41f580511c2610c467147dd8b8a16fc5588b768f6316dc3d8884f0fb91ec63d887dd8b425b023d8c8fb16f215cc2e085bf0b423204b44847f1a72375c2dc96890b7e17042e18c95012a1bbc3f187dd194614948678bd52e121ec41f58bf91942262c59a4c159ade13c46408b7d96f215cc23a847f109e37a255fc5c10b7e32045be80b9157d2de622d8d5a956331dc05c8ab0953f2de42b98a9f16db17042d4859516da315c05c8a9c953f2de42b985c10b7e2dbc635859d18b202e454f4b798b8216fc2d685a118d523f647e9324964743541ea88ef2d2e37ea567c5291bd92ade86f90d51b2e09c46634a5d8a6a02524e8c52d012915ce2b98ce711f714cc04a48f58db204149bf457388b633bc01c80950a4a33dcb42891b11c615ec67f84af1a0618641eb44fb8c2a4714b42445b8a5e02521f5cca5287109be33a844a812b0fac67580950a4609ba1eac5c30b7e060c69790d484df02546b790dd1b0635ec6c8939d12562454b4d8d748373032c0c88195101102566ad84fb08b635bc6c8809504de336401981b91a6223d4b518ad11bf623742c288e92256435425f8dd08373336401981b91c1a0f54a268de08ab300cc01c8cb284df025427d845b13a21564666944d1966364401c857319be35bc2e185bf15a25a8c46e88e319a623a449885850ade44ac3ad84bf1982332c86f826f197915666b78d910066570c2ac88dd2d4623a486a88fb14ba348497e8d2a94bb51346ef49d19b2206e465c80330ab20f54b5196ac91f7372ca268d1c91eb06e47068d311bc200e41ea40959af635bc27d845b1b2202540fa894f266210c42138d612d72360a04ac8fb037234e404a8d21218a23d49e240959ade13ec010803b08b65a7404a853691f736446b784fb004200ec22d81b90b8616fc08c803915a25a8c2b988e3126215c40bb8f2d0862384c6ff83d51bca0254b4e45598b8616fcae1818327350f5686288f507a913ee1f58cea88b735bc1f581b91b2211ac252848b1a0633bc67990c511f6431c48d88dd21ce339cb4d96a087d70fac6b744258a4e34921f5cd911b660fac30b847f2272359c2458e8287d70fac2918d5a87d743fc6b38d5b1b6610946c885c30b7e12242f98c9d14ba165427d845b07d631f42e185bf0b3e15621f5c4fb165e2f54b848ab7182a14c469889d11e3e0fac67c4ab797aa373c86f8d9d156e37fc31086410cc52adeb5c8dfa94bb12242e085c314ba31ec55b868f017232642dc8b7894bb12242f98dab0b8212242f996c12e122c8c52e85ad01722b3a6d5cdab0a62341c60ac5c50b8203fc6bd8d61182a5ae465c93171b0536ae6e7853121be34ac6fd8d9d03060614669826d1b55327687788ee8ab31a3c64e40ab815635242ac8216a1ff36446d98d5b0b8a4dec47d90ef92365ada86fc5c50b8652726d9c1b91b1509e613c8db2884b06e421290df1b9200dc8818dd71c1a06e46c885732856384c46e843111d2441a86fc1b91b22107c2158dd71c265ae470644259b22109420f842b085a35ec29185c50b8643bc47790ff21be375287fc5c30b7e1d5c995856f2d26373a877c5c30b7e246c498969b0ade1d5c6ff44259ab6445c2128d910c2e17042df90ff08fe44e487791231b9543be01b90ef11ba23a46c88617227211fc87f9117086217142e183fb07f2435400585eb199a19c44d681c70f4a441463984f52731445e6c886170b8216fc88b8dc721fe11fc89c8de5224716142458c7309ea320288bcd911ab600dc88190ef0ae65ac446e5107a1aa338a882c5c50b8216fc27b84f10b3a3232639c5c50b82170cb5a8c72a20743fc6c8861b227206e42e285c1084a441470991031bc944166c8861b227200dc0dc85c50b8215cc7068de1220711fc25f8585091631d287fcd91006e5a8c0dc8e0121de237447490ff1b9e10946ff85731bf543fe99590d51bfe10c466950df87f6014466f4eeb8b8a170c47b90c70cda2374a0383fa8ae7170c2df85729aab186ca15912511be17b486f4d4f955a4afa652d105265515ce652942a83735aac6c8884f21fe3bac14c85c30b7e35540dc8d7b1a9e0bac3ad85731a0e15bc49589152d36149c6ba45738b8616fc0e881850ae647ac0934eeb85321704312931507da4444291802d1aaa32e46838d7b1aea0bbc0c18eeaa1ff128c6b750f7903a181a416d68501fe20b2877c6192689) (q (ReplayFast.packedGroup 6 0x2ade1778f0695630a5cbdd4a9f848649c2548c2ff28c1276637d89d90871299e0449142923324646034a5da9fa48844c04a4da1660d02521c4cf09a629340b69768943f1884aa491f50cc527a65488a530ada2a4a4f3c3b7076a2f6a4e8c68f15d926e657a8af70e6a2cc2279c23709e51fa606980f3239a48aa008c0111d5209dc21684a10fd21dfc11182972569004629180b104ee35044dc846b2776189c7c18f7b1f023dfc4d085f31eea00447be49b98a5e127413b877f085a088c62d49a19f023ddc23b8ea893171b242ac470d8b56140a137c26f0e1a539a0ccc299033125664279242916322c464d4955806e00cc70d49538d9e0b9caef49519c7a50747154937a93209846b1491b86a230f248cd7a915f123ee3dd87c5044923e612f901e91ef4c845ce422d845a0d44a5c48f5a202454a35ec3672c5213f404494ed20ae198479391950a6a4e2421c458f901e1af44c6858f0ec226843f295c88d7b203c4b9899f0d7923be10792a891db16ac4dc8f4a911b122426b48818fe21ffc4f4487f82ca058caa74867a1ae4002426c7f70e763a7241fc05909ad158e26a82210ac520de24e8536906b15ac62a482d9d2e3c1c23b8efc8fd70efc1e090668fc7433ca2c47dda2e63dca3dcc1851ce106e602081b92f1104064a781008f630314023460fa47e26da2f3c04104be05cc87c88090a95179611e8c448bc71f4400b801d004a296c63f8c628b8b565475f45c3a15a592a2e0d5d52cce0ac62b488668003000415845bf80023f721ddc0010775110600084408097000402541c9800207222b9c001192d15be0008bce864f000419345598002452a2a3c001246d143600088808a17000441f44fb800243c2253c0012d99126e000950688b7000494944598002254a224c00110fd0836000820c888f000441a44258002213220cc0010fd51006000895887f300044aa43eb800225421ecd53918490cce2a5940284bb013c319825c84e313fc6c9405b80b64a6a05ad249143e5e7a04ac36306ba29d2000cd7b16f2025401c80010b8616fc0c185711262238c1eb8619016a0a6c6c54001997235bc13b80b500020f640bb8d83012a2de401c85c30b7e4e6c2bd40018002358204ac001016a025413883331a4a346468e8627083e2232199c27114ba356a138c2710a4a0252138c001016a17042e185bf11f634946958d1d06660f640bb82710ae20014823892a866723ec695855919660ccc69b8271031209d468a433391f632cc2ac8d2b04e20ccc0c48d1487b3109c02f93d2866702542e085c3132e237485d89150a1a23d407b8d110a8e0c6419984fa87ab187c31f938e84f3008495342718b8616fc2b885c10b8624ac498891511c610642854001880235d400080950a5a341a000c27100020fac6c1427188b2356a000c45904f21094000845b11ee19b42b74001816a09e4212848f07aa11ac00088e911ba09c447688f90b8a1704b5285e5088d09c680c8de8800302d413c8425091e11ac2e285c10b86435486f83fb07f2002c00085e307b223748638449199a09c46cc442584f20f5423584591b7e37d430c842507a2237447490df04e2366a1eac46b08b202d42e285c10b86129c24d8dbf1bb60f542f285e3088e43a41fc43d58b8a17042e196a51dd60fec005844884f302542f385730dbe09e46fa829d909e09be13787cf053a284ca0c426fa9aa4d74137429d97a21ee42254279812a15cc36f80b50f6209e414e8a13283209bc2fe863d26ba183c3dc822484df506430f937d04de183213cc5e71c1a15cc2e185bf07aa338c1388da121be23bc49889d11a7215c40c2827887ab179c70683d50ae51ec62b985e70862213c7068ce307ab27441ea8d388ae7179c20085728bcf09dc22c8401012a179c6e08dc5198e14b41ea8d188bcf1864200809511f615641eb88dd11d243542928cd2884b11642008dbf1bda333c30c90d511d22374b1184248ae702d414d8e0088b702d423584a7091e3724b468dbc88b3100422c80950c4e02d44468ace88b302542008459085a2b3a22cc095080214d42948d2b1bf60f546694401816a0254282840108b2189c6f88535094234c49dd8b2319b1116622c8d5a8803116405a85c30b7e100448b866d125a437c2b9845b1b7e34646cb83d5198e15c4995803b00ba05dc6e38431011515ce48b866d08b2025429a856fa6562adc6e3440188b217142e085c32d0a23d4286850b001a03dc2f686c7080223cc4778837126202d404a85c30b7e15bc47d8d191a4a344431390dd094234dc9dd875d196634542a382fd26a20c6427dd38d1a1511662e285c10b861164286850b000a1ec222cc5c50b86245c48d866d11c60fe41fd85e3280d10662f383d6816b106405a84fb0ae62de401b85c50b82170c22c850d0a161ec600685e726c60fea22ccb79016a13ec2b980370b8a170c48b891b0cda238c48c83f8883302d427d80951ade149447d8b791a5637ec1ea83eb19a637fc2188a9e816b02546b787b1016a1774292848b0bb623ec5bc83cf0ae6171425f858d127a014c4ec8419126e41cc42784591a5637ec6698e01030611fc58f44599ade02d43d884bf091624f42ed85dd0b1a014c20c884f11f62de42b984591a62383423f968688b335bc05a87b1097e122c49e85db0bba16340298419109e23ec5bc85730fba) (ReplayFast.packedGroup 6 0x238c0028128830316b416781810726077413684270042102c2d582d906d246440b487692faa4c7c77242d983020e4c0ee840b040e09b421384d9004214bc20485a90b56165442787230e220bf4184860d180222d416c80b1268e120c00b8293104e56d41bd81c5136e05441e9448381620e4c57d80cb02a24c7cada837b07a74d9c4ab9745173e19245b342d9872639dc14f837706f64e5c4f9418183020b3e29290ce830316b429985250726077413684270816081c01084090b5216ac2ca884f0bb606043fb87ff0e7e0b3c10d908505b2329c82f83d305263b4a1e9c723061a1834b0b868485b30e4c6dd82d8859f07740c0855b0ffe1fdc13685db040e16ac10b94c907260b3c47582d9861a4642167c217071e54b46c4418184da176c1c981dd084e447c10380210a5e10242d485ab0b2a35242b08517059e086416c87f90dba1e7c306872314ea0604149838885b308941c6838f0dc2557433e9670859f464438887e3061909b62978c870a4a17843f7914f219e16b429785a90b561654103884f04da37e4b768f7884db1e4c57941818a4a433c29985ad109e06048aa860083bb149401081dd0e463c7c5ea848304324a34a6e91690b5609b492b925905b109b6292802103ba1c8c78f855d0ffe1fdc299852f0b5a120c94685a90b2a081c427826d059e2d6c2ae87f72fee176c10c884f0a720f4c66e87de87a70b6c96383d311ba23a448a96f10f063c047b38fc503a228847c683071ef51e0e97c8f6d1ec23bcc7b48619221603fc5058f3104ce3d6a136c1dd0a4a14cc29785a90b2a081c42787832256208413688799f3e51cc75b48219df23a5c23f8f0684db14bc136803500723ab2136c5390b9e213cbfb852f0a660b6c410818510f210e4afa826d07ae237448a890325f23db423f8ea692073f2423f8eb484db3dcc13687de90f320840c184311c6520862b88935126221bc42588e32eca21e4afa8431210e01dc4104879800a4604ab48128800b00141eb8ff49043421c9a98e1c8f07149401081dd0e463c7c2ae87ff0fee14cc29797f7090645a442786850f0610c42ae87f7109e1ffc3428021051a42a4149905e8fbf20847cf478388720a34a1241dd8a4a15743fb852f0b5a2f542418169251a53742d485ab0b2a081c0ee8cab08c21f7c8aa884f0f0520867ce8f971ebe27dc79b478386d21804a0087831a1a46441d88f708fbf14cc2d6848302d216a40c04793ab1a5e7427dcbeb255e23da241c5250abd0b3e8959230850308f460041dd8a4a14bca6e8bd5236610e20ccc5ad0303149453490cf0b562d6c58281811772048409587170e1240147ff80210c1a08647334181aa0a2d6c1d88ef702422ee2095d15506d23bd207ac239027e300205dd13f0df5015e05d8ff7103a10ac310827507da006c32b8cc90c0a03d4135805681eb10ac31083ed00365f5a02bc42b0176195c0cc84fd01763fdc40e842b0c420fb400a82750efa213498a9111033e1e4c4d787750036332430285ad0032005c26c83cf0bba165402b84d7042e10fc8bc81a5038a03d47698a7507265e8c7888a6f17722d1450080b910f2240c2414057885618847fb911107da006c05d8275103a332430285ab0a4616b498a819f21ba00543be884d135e1dd409584c30d0a0a441458bd315760b3c8c880571dee380c0c08ae0833310ac31080bb0cae3fdc2d6812b07da006c86e8713139e112c38d910107620a7a05dc42b0a06066405d827508561884a1083ed002e4444147852f03b9066621584fd017609d431086630c7e18f49c183ed003244440cc95cb0aba14a4a5d419984ea10ac31086630c8202ec09590dd053e1f7c1f6801b002e29842d6863d2706508426c864f03321e141404199874222d498a83ed00360064888882106025d6c4f38379183e066435384fb02b227445af44fb93722c4440784fa93a3385c0ac80b915192086a5d93a502a2066645a8379183e0ee445a86a710422a4c5468813033120865ac864981724abc2b781ab18110de65ce8a6b173e2e4c5a08b8d102602e4aa141998e5613ea05dc42b0a0616ac215862107da006c13a801721ba444498a812b0cc618fc32083790a0629840cc802d2b2616b477a8a6f12a23dd4afc8ea91f020f0455d829107620dac7a480bb048a02444108de686f310ac31093830e1a1c92140c5db1071066621585030c424e0c99e827508561884331864122220fb400b85030036298431e9503284200640cc82812eb64022140cabb0a06176c55c419984ea10ac31093150cc6190486e911107da005c28184fd0b5a006c53088b50c7a540c9c194210256006426c8b45177202e40cc82d505ae0d141de8221204e119c889880b1c2e2b4c4e8921e83335d6c8aa8ea880af0de402b8e1a825709d42158199025610ac31091111dea09bc78483ed0036275400c8017262a5894a10850314c24ba439e8bd305aa3bcc4f682e115c504ae215862107da27541378015262a444486e8aed2c4a192497a942102564bec39d92e90a0504ae0cf89ed0032140c2e785ad25d21cf45e982d5050209ac095428180322f4c16a819f13da1d2c01689d315c615dc565948d0dce254478e892b023a0a02095ce931efa04ac56f4aed885606624eac42b0e1a539a02ac05513aa22ca567c47d1d712afe16897e905a92ae61128381115d))) (q (ReplayFast.packedGroup 6 0x273a3cfc79f1a3d17ee1cd85fa979f1f34836453d89da14f249fc739127d075626f81d48417082c5e749f3a58e27ca569c79f15a530063e8925685930094164438384360e0a33fc67f0c190cc6bb1850281f70844198408f811e03ea5a5cb4b205911463bf845086e3071c1b84bf9983608925f9c3931fd52f6e16d8cb48ae71ad42b94bd3846e43ca5e8ca131aad2f3e1ad92ba97570af48124b898c3e3c8a5c2ca131c4112e650984b883671a5c0d9476d85b61db21c1c20f07052df61258e0e957329d419d8ab885c30b841768ef285bf3c247b782df1e212dee30286e11c312de68218f8095bf3aa456f8ebc96ef0ad4923896f0162449c90c829e955718c46d648358b5a2d6a2b8c83518b5103e9ee840f0ae124de2978316909b24dc6d74779909a1de2326c64d1555080e312884f053244442978203062e2aec5e34b738d1e41925b8c2972b452db61768f0684ab185412a4b6389da3fca5afc0d3166b5944b25864f1282449cb85827a96631a9c42c8861224e25e4b7386c3049e5c92584c3b909d61a9c597823315f22c445878b090f162034347872b0a8d2cbe35384eb01a6491c078886112f21b0c4098c5096470a7c65b937c963f2e2c5c0834d17392bdeac688f71bf25e7476c8d7695eb129c4a6477d8cc210f200dc143029a2bdc58f801b06925e8c39e853325d21dfcaec826b1f7a526451b401b963e2bdc0a68143069200f400d8019002a13f4281881d15ea09ac32b865d19921aacbd1873d0eea289c3be879f18c52c7e57b814d028655ea57ed4210b565b8257bcafd008a010442794870082011457e884f002e2bdc27a859508c6512a57bc143029a0104022803d06922bf44278af72b265ec48aa979709fe5854a2592250b82193cb284afd829a050c1a487e7183e2bde330920a95eb2dac13d4af38036005c00a8da495db44fc4ec4adf85c23a9a138c46b04e12b4e145838a951b0d8c66a4a69af863e6a1cfc8d7073d295e366853b0a1d06460c88195042d25564aa8e41005e3ab2524d179053d290e7d282eb1f09016e0c7805a9447213c2814a21a10e09dc81992c71be627ca50fd7370d561ab45d44787804214043c385029403108c99349f39d5a00d477c49e78e7a483a225c70927ba112a011d499004653824ead2c51ef90b9e1f5894083d707ac443404b85ce012a4e9c3c30db927469c191b2939f20cc3418db4922309cc2988277120714bc3ef44cf899e22ac085955491db2d5c5f948af95760c5c538488d80fa0d1a41fc73f2b66134cc0e951527b920a601f883b288e5052413d0b306852086b9484d10dbe1b8464847df862e1f7a3f1ca5b053d1f7e6d1877f24e91f26b6297348cf319e4ae147bf9dee3dc416f8f5c8f73017c41f47938a02140c22a84d68f0f5da444647838d4e034c8519215054d1dee0cf8a13272a00ec696473f85724a7236ec02f0c2220a233ec77f1b0919e6473884b16551926ab289968b93112445282a68ae3134c81c905c8ab73a1c5c48a568a2f123426a434799864a9a032c6970d26102403287d314261f243e6815f191d019603285b50fa61f243df87cd0a2e0d1c608855b0ae209ec38785411d8d15c62ad80650fa61f3428b834714261f243df944702821c3ca0987451d8d156e03287d30f9a145c1a3957b0811145e3e487bf0f9a44643ba40658f9a01943bd826b2cad019634b80650d2619e2032c5b50d2e019460881670fa6284c3e686932f5e09a428b855b0b9210322adc55b1785145e8ca8f4a80cb16d43e987cd00ca19843bd44098ae2145c2dc884f0f2210243e98a131b521a6c3e6829b0b563df4aec8b71037a3b1405c8aa08ae310243e98a131b521f34476451788121f4c5098da90f9a23b428b455bafb257640de45178fa6213c2048a131b521a6c3e697d92bb2517422844838b8e5c9c5b144098812120c3e987cd1491120e33084098f921efc37d861d0cc61f4c50987cd223206ca1c3c85f2c950c463f787f70ffe48f445742d99486287a136c5331de9015e24f805683f7127402b41eb8e521e1c378880d07d650ea0f0d66515f9077627f8386833307840f58216830319845a7412ba25208ec2cd912b03f500162d58207109e173c29c81dd0816102429780050e9616b438d87170e121cec09680210a4a14cc3068561084e43947ff8219144a383c73195f5076246447c78ef707a624447c240058a4a0664002818103ba14bc427826d084e16a4867853318023bdc09583071dea37e414b8e04833309b40ee85a90b2a081c0cc400584da07742d48595040e00140ccd635210a3b8466885db062100160ee826d084e14bc4278199000a551c16c8183030a39ac3dc42d983ba14bc136842707a6213c205820721ca57d42e785390ae224ac498891511c6257c1eb8525000a06640ee852f04da213c205820721ca14e43ee81251f3a12b4a4d4005890606640ee826d084e0464600852f030200141678368800b109c1e98119109e102c10390e52bea173c29c82db060e0bf42928f8f0526001416c8baa833307741368427023230040c085a90331120e0ee826d084e046460081810a5e213c2d4944b0333066424183071f1e38fc0c18b04890704644f68b0487a700e4a3342d99446060c7614005800a3c0c2b8892b1262245447183d71e1d001600285711445001649a893110de) (q (ReplayFast.packedGroup 6 0x286257861f0cb2292203ac0a107b614d403a40a1895e092c13a85a9103e14cc03a830d0962009c1258cab19d209dc7d8846880eb092c13a830d13a1009e03a82770ae2092c3b585ab13a216b403a8025004e005c30f95032e8e12bc1359421014234b413a8c8f2eb60af4600852f0b521654968846d183d1dae125876b103e092c3b589d1004e187c135866328420284696827510a24b14647975b057a300405d8f8f0b424b42428c0a11a5a01d4125928d191d1dae01280270c3e092c9c1826b2842028469682750e421dac41c879705ae34523b5cd2d01421c8412587bd0c3e09aca10802704ea4554bad90971a65028613b8075014215c62978434814334b413b80a104df28a458140a18a5a1dac2d480750ed65fdc13a8d2d04ee3df4125852f086a09bc050857116091dae13a8f7d00ea009c1258d2d0ed611ac4288ebf07b6187ca1085291e3d2146696827700ea009c125861f086a5084423d2c50f47149478f476b80ea09d413b852f086a57647bc4075849634b413a861f0c7e33bc33184af00ea100c3b58f7d01421e8c42181128f4709d41258cef0c7e12bc3b580a104ee38f4013861f00ea404430686631a5a1e8c421c0c318b11e8e7be8025002e2c142d687110306053c77a476b8496187c31f80751a5a09d4013901104d61834370975b0ed5028681880a31d9101d6125863f003a27fc197826b095e187c3318cef04ee0fbc69682750c9e1dc471e8f79150a3de47be80751dea060c2d487a280eb211c7bc808d213602844aa8ea901d602f4428884300ea013c7ec97811fb502860138025002e028404f81f52282053c18585ab0b5221ac7b848479986028c818477197c23274ac686a501aa37f44ce890f120e35dc431896f169a4324361880b2b0e2fac58788b50b5e23b4078476b8e224552125c5330e36198413b8d37145234b442397a30ee21dac33d86050042092c26c865704d6198413a861f065e33f482e821125c2489a423c021108d092e38d824a88970eac14f424b849634dc13b84af04ea34e4299855b094a112c14f4a2984ea28a2225c7130042198413a861f0b6e16a41d8850111ea112a69ccd3704ee14cc38980210cc209d430f855b09fa140c22585ad22020ec48c88c8a97672b4c8c8424b8cae1dac3b88275049635645d94d378cc234b458144f38d4e034c27684f28d571aac19e4a299c7a28a47be4d31a5a23e2a697c30b13b534b613b8275158534ae181940a900713c44014d25902a1d848c185d69a433e4c7c284791f15347e5948b4d167134761cc8bea96c72d8ca484d199c9e3eb47a18f070a924ef49ab4d15aeb645525a6c6a516993446352907923e50f4e1e98ef8961356345ab8b0911ed2f6626e84eb151511b6236912b17b1342e39087e69a0f1a9c5a6c8130d85004e11e80128cbb1974b7e4821827e41d21b2c27306c9106e01f862324fe14d40108d3b025e338c4108b4d0835340e7de8e471dfe3f0c7df862d1e7533fe653838e99ef18cc92e4cf389d6314a677c621084258f22a1c8192422150a675c4e521c1045e0b1811699cf4e0c5fa972899c700fcc0d4cdfa64e450c6784cdda7ba1234a914cd9a5662a82595cef51c563bbc5958f0299a704fc527477b827e08e48bf877a999f5e8c666c0b51ee122161d089da85bb0f1416e86d9020a2212266c053099a10723e3c7c72166471a665c7d12c2634f2663c84f18210d1e1a393869987213c7644cc183861bf43d0859d146a4824201883295cb008409e813f075608e403e929d22fe2b9265ec22f01722cba65cc3a11a7d32d600e845d08ae0772376c7370dd905ee0bd80f2889303cc8558448996758cc6fc4ca589d6564a147c60505960a3a651c195047d328623d92d8993b56342728be0993706ac3c5855899334d5494d8f2513c1324e83b88e710ae0744944800f23511ee604587b90a01322e6b88d68989321cc1694c05871e547435f4bf58c7e4df25c1c63d26f907160e280528cfb1bbc3ad867c85cb1b3c17287af2089200e40195228fab5c545c1432f84ea324a06cd281065e041406c440988121f5246cc39b11b10b86a3a8f7885bf3c4417082de95673a5c1768ebc94e708bc05c8b7288db39b4824905508da41322f2d143237e17924d5c98f24c20a9a46cc81114e64aaa0dac1b50b5a022461241b5827e47ec01081b506c25eb20dac13f036a322c4d541b58b5a06d411c813f15662f045f38c4d180a2fd42dc8c4e8c1f0084307487f827e415a0dac367036a04fc11c802110fe06720dac5b90b5a326c64e85ad036a326c1d58bc1189e1684624839319320d242d68bf51cc24a446268c4311a2401c46c850529c932761ad8be6993706d41c985ad027e08e42dc85a10b6e313c6248c31033a059c5f383ab1782326c8d08c05252223244cc95a699372f045f38c4f189a2fd464cc3a7180906d62d6813f1b6206d483d8c2492ef03344bb9374992f0e8415e8a2b2ade23e40208ca7205e4ae264ac5fd2595324627f8501094210e2646c4ff2c2a140a640c291062d043e2b392c12306043a337c0210cdd31f63708cf498f704fc11c819b210603140f84c77a52a47e263ac7f321020992639c23715252c7e7be94911fe6594458f4c6b8c0a471c33d4c5988aa13c42584c558d4e47c260dc3671e4d30563de89d096f717e45bd49cf8916) (ReplayFast.packedGroup 6 0x164403a8d2d04ee092c1369797161a0c2c6be868f075a313a136c24b0c3e300401384d904d609d4377864f04da576c3538b9c84db3c6c393872b0e5a0d045f141ff80ea009c26c824b1a5a1bbc32785c103fe13c42c88c312bb61f9478d8c3283ff193c696824b004e01d42e084d90dde16440ff897312f226344a485d31886313439588130ebd07fe2c881ff0d4a2d34aed8c4c83ff30ec61e964d1515066603a824b1a5a09d42e08f7c80eb14cc03a40a18496305203ac075004e02842ee80048143008430f824b00ea009c1ea94210f4501d6297802100ea092c05086df0fa246ca050c24b004e278c65585db13a2009c30f84f50cb219fa03ac5cf0496187c6008d2d004e09dc1ea826b04ea0b6c0108299052e011c03a84f701420c6419f90a70a4a02344f68b05033207867128ea88333066474b8ef908fe34620ccce3303321fac80a91df1e7d06664aa81992bf23464459857908fe21046208f9c83333a9c75a86d11d5d02860138021075a0e841d5807509ee092c696864f01422c246fc40a1804e008403a84f509ee0a5c14c8d2d04ee092c13a861f1efa38f477a8183160a18042ed893d18d61becb3440758496187c6008d2d04ee09ac13a94212eb6323c1374067a25e397a031c0212a61009e01385b504ee34b413a80631efa38f4033826d1609019e01082770c3e009c3dd824b0f8a20e403182750a5e3df42578d2d2062330c2d5859f2256114c2e040638a5e34b4013861f0f76092c3e2883904ee10d41f7806300ce16ac2e040679a5a092c0138d0b00ce2304ac940678e42009a031c02104ee092c1358d2d04ea193ca4c84530ee1009e13b8021004d00ae10688a72dcd009e03a80670056092c30f8c01004e09ac696827508da0c2c14b905f29d6092c30f802b00ea09d4696826b08da0e8414b80670e2226040508659109e018c3278749161237e42d491fd103e19ea050c24b0c3e00ac03a806700c602841858d2d049609d430f826b293227ec60080270c9e0a5c0ff8219043606643ed83ef0ee101d612580630c3e01d401580a10616019c1bc820f000a086410d87db04ea3df471e8ef5030634b40f08f7886f334b4125806304ea187c03a8f7d1c7a00ac050830b1dea060c4e480671802009c14b81ffa0be42a48f381990816155475041999a4e10d2050cc010e4a0a441d895150432436a03ac2751c7a3df4136824b1a5a2c3c01582751efa092c1c98d2d0dde193c2e08b110b52163c34796dc80cf00ac12589d10616187c13a95fb04d63004a10975b1a5a323c696826e80c700ac125806307562742031c2770a5e00ac14b8021086a213c015824b0c3e300401385b700c6019c023807480cf06640338da480eb00842d6802b004e092c696827503ce168485490a700ea37e476a8467103e31aa03acf7d1d92044a031c21b0442018c6d28047097900ae297802b04ee01d45098027049609d430f80a103fe0de4a10866327062744b61863f2e52052c93c96a686f3284c21a8add13d907fe01585ad1a5a07fc59d8a5f095e34b42db8b0509d61a3c7e041ff942614bc0508453005616b41258d2d03fe13e47de84e706f107fe509852f08a600ac1258d2d0c9e07fc59e85b7018e2c12229c24b0c3e114c21a94212a062ab42b144538c7e100c33141ff8dde59342b385ad166616dc59280c78d1e5afa050c02b0b5a14bc03a80b1049634b43278277095e02840f080c7086a0fbc0ff8b2914be41c468f41ff88a62964352899d03fe4e7a229d1c9165a3f0434783798b6e2c12063cd2d0c9e2c5458d91c914a9028601582770b5a092c13a80a113a2489c0a5855a814314bc01582770b5a01d4509802704ea10d456e855b0b6e2a92015c0a10a5e01d45098027049634b413a861f095e09ac236871100562604647951b192e031c9688d21183d00ae69680750a5e15c445a861f04ea092c50980a104d611b43888277095e02c4013864f284210d41f7845328be304c23495b52e3a204c1bc837b018e00ac907840721662ffc4ab843f09ca34421bcc46b165e0de2234c435004e3e2c7c78d21142634b471f8189160a031c015840708d1114e45a8a132f3a1dc4ac688f727ba2cbc6fc84530f3e16a448c8db91a3a3e2a2b8c29300e911b6a058cab1a29028603a8293049614bc050807504ee10d44e8861f0cc634b413a8f7125a22c0c51480411a5633b2050c2750496187c31f8663085238f47be8d2d014214cc77a8f79030613ac52940a180ea0a4c125863f0c3e198c2148a131a5a09d47b88f790142451c8d98b8514ba34ac10d89ed160a200c234c5a903c102867be837b0b5240da03ac52f095e11a4050807504ee34b413a8b0508da3df471e826d830609b2236cd2d00ea2c1413b824b04ea1f9c6fc826b13e216b4299837b191511a614f80a100ea3b542ca93968143028403a8a13049634b413a861f0c9e11a4331884f04d60a7c236940b19565d6caab9155163e3634089446d88da3b5481a86831a5111b60898b551f7911a613b824b1a5a18fc21a92c52bb23ef2050c24b00ea09dc50980270c3e02842fe863f2346581c59b40a184ee092c69682750c3e193c331843508060cbc1f78aa50ee23de203ac52f04ee12bc30f824b00ea502c69586e11426009c02385a90962167440f80a12842198ca81883908d2376431f82c32e8d)))) (q (q (ReplayFast.packedGroup 6 0x22ac384851d099e22ba16cc6250926213c1ea832b07d2103c166802108ea0cac249813504f612bc88c82d888eb04d43258daf07ee49f4b7a82c105963d3a166c29909b2489c1958021026a339c13d881f059a0fdc93e884d244e00849ee8daf05821b844158a70859b509c1669800881f0cac34a92270042136409a8c5f09a613443f886ad27ba41841fb8cc9270609ea1eac84f095216b4aec432b909e576216cc02109b20f6c1f482d9119506ce29883d5036604d4297831306564b7c1118bc283670f5409a852f0042103c4d79119103224fc0d9440f909e0f54a9b8b8312390f5609a852f06260cac31286870926213c01084a92486148ca73819f08ea128c53883d50ab6193c6088a5115d6103c11b901315cd128e23a884f026a12a496a852f065616b414c831315a64644bfc8f8a88eb04d442784a925aa14bc18980570a0616b414c8bb30fbd0cae195813505c60a643df432b8a6a0caa238c7bf05c717a477a82e31eb50cae09a92548127213c0498471026a0caa049c09300aa3daa238c0931ed601540498f6b08e2008430e81350d36213c34985031036057c66344719eca04d423887d3061e4244b96879088e3024c7b58135109e16bc663962900c9024e238869b026a024c427832b852a0a647ae830f0169024e48d80930a663bca049c471092e024c0e882991eb9024e7b1809308ea3d942518f5f0c2a0caa251c4a908e111d62518471909e307c23a8f6508d604d47ad829b1d4e11ec2388f5f1ec614c4249961f0f9e213cbfc44759236213c235864f026a3d6c14c8f5d127a3d7c23a8f630cee3da48068f6f061e19f249ec1351a822da40cf89ed061a17a4571491b85363a9a476c84f02011f3e09a82df0bd21f3c7ae48c187360aea459c021004a007c73e489386ce14c40cf82771be520c64eb8df287cf0f9c786415382a605544184851984a2f7461382351605211e86888928eb33f0c7df8f791f4e1d64bd945bd9f363f047c58fc31c4616f241cc03727dd200ea4c96ef1ff51fae94393608f7b32ec10b4015802a04223d1cb8115aa04845a0478586ba2eb23b8c3352c251daeabd89d48ecb4fac5db475f9ffa36ba2c1c2e30b050b3609a82cc8b9702d4bcf92492126172a3a4c99b130e387a3a1c135142d1c9632b877e8e0f32c47ea46fbabba30ea36fd78f193e1c1a368cb0502422d6a341cb010aba433c2af874304321fca33fcb4f0e7a0154974467b927a163423195b119a2085c00e802517f1198e02f854a8c7b18447e0461f8a623e6a300c53b22c624ac49a88e910de5d941ff45bf837a4c4c5e1428f851e58dc16b457989325a722abc09124be50ba0c3c1870b7d142628491da89bf137c92544c7909e2bf2045c5a90af2109c02f8601098e16d42ce808b0a4a155cb7c8bab219e207c6c045579efa01b430f408b8b3a16dc213805f01164a6c1898317106e538c2ab823f042e0dfcb82461f9aee56348c388f68c03109c28045798b52109c714457192362eea2b1cc0d18d9155623b8fb8897b5d3c7c042c385861e5cb08831a88d356342758df888a7008400a801d003e01f48df8ab486f316d41bc43d58efe06f41708bc286f3065c13b877f0b56140caec81bd184d0d464278f4a84db07d4a86424b9c560bbc72841ff968a0286564835116c90156299805480eb512c582405584ea009c13b80551c7a3bd401881ff014210ac427824b07aa09ac7b98f331f023dd430c83d711ba23a4033c9bb0a4a3dea02ac1ff004e0284215884f00ea09dc12583d504d609d4033826d1c823be47cb8f3700aa14947ce426d93da09b47158e4f05d218648d2826f8a4a3922136d5d704da239c1eb86191e0e3d0c7d680550a4a3f22136d5d710de212c72e8b2b05d24bdc2928f3c80cf3e147c38f931c7e00cc30c806707ad07fe01380a10856213c03a827704ea3df47c78f9f1f9a186429989ed1e060ba48d281998a4a3f1205dc6a72ec1028629982750142092c30f9503284201d4509802704d62e244e880bb19fa27c47c792d10b5a4de40f840bb8c3e092ca818075142650845c4827501423df4696864f2b1a23dcb288d770b5a16a4bce8cbd1bf1028605d824b1a5a323c05085ad0496187c331863d00ea34b413b826b04ea0d042d589d11a5627c49688c8b160502ee696827704de34b41258b03184e009c12583d5284201d4509861f0ad630842968f1e8143092c30f942100ea284c696802707aa211a03ac24b004e0f5430f826b1a5a09d43778c0100ea0664afd94210cc6540c3de80a12eb618f440f82250f0a07fc9628d4f074202ea0ffc3931efa35dc5f58be507565e720ccc075004e092c1358d2d04ea193c0cc949903fe3df41bc846b04d90de6125827504d60664a4c8d2d03fe3df403a8d77004e13643278df90fa2573c3478bea83ff09d4125826b03325264013807509b234b4377864f03fe0de4bc684f118762c346268be710262d34a2892d286f3193c696824b004e01d413a826b033252640ff826d09b21bbcbc689e909e232bc5838765187909b66bb958d1bf213c46578be083ff01d4696859104ea092c13581992932193c4f481ff1aee455439080c717d507fe03a824b1a5a09d413581992932009c13b84d90dde193c71e85331dea060c5868b0f15de1cb4692419980ea092c69685c103fe066442780751a5a) (q (ReplayFast.packedGroup 6 0x164c15688ef082a552a4f4c055026a5b1442789e922a61c6c14c85032bb20a5420784d3a4923e2a208d63908225104b3784ae8823134c808841115a64dd24d4c9a9040a0f32595cfa505da3be2594c23f2c2e085a2b1ccd90ac52c9626c92f0963f29bc53dca53069629ea58dc1350532103258ac0571f092abe02a827a954b0f7c63c4a9ba9fa3b5c3064831912610e22dfc27304ee1bbc08c9405106216fa54cca9b150d09b6af097bb021609b24e4c3b901a6109238ec16923f61f6a270c40509c119f678282551ddd1376482805308710f4eaeb83d288cb33cc62984dd1531004e3908012859f1364aec964f1549004e009829708ca16e49a386e1059e0b52232c7970cf9004e2dc846500264d1c63182671ff63402232c7130e3a16e49a38c6303720a5c09a87bb0f8a167c29290cf06d20a4c8a789c92e121ffc342912b080612fcaec8d17176d028e051846519563b72461c8c3080100860108aae8837008420d428f80420a3a236c02108d90c6e010831a8f8f00843e34b09804233721a3c021068d2bf60108b7a95cf008464b48278042209a011c02100452236010888c907f008441f4a1f8042287a571c0211e291cfe010873e91eb008447a415f8042057a526c021149929760108a5c95bb0084aa74adb804245da2a6c0210a992b4e010934094c300845304215804208524c0c02113012ae60108ca6828300840a04ab58042456a556c02125152a8e0108f1e94bf00848584a598042369252bc0211c4d20060108800836300840d84a4b80422b6a524c0212eb528fe0108df68b1300842c44a3d80425d1a514c0211e2d285e010902894270084bb44a03804238d2500c0211bdd27fe010980493f700845a949f780422ab24f4c0211b4d278e01090e293af008469149d3804245024e8c0212f5d27260108a4a937f008467c499d804235124c3c0212165255e0108d04927b008470c491f8042280a48ec0212185246e0108b36865b008419642b980420ae248bc0212659240e01096f491db0084acb48ab804252b2444c02117511f6601087d88f3300843cc484d804248fa40dc0212cbd1fa601094e08fbf008451e47d380424f723e7c021233d1efe01090688f230084853470980424292375c02121511836010860c8d8b0f6c58246ad8306386a33ec29307150b1e1c982c725a119b61838caa87d30fa463c4615852e40aa263c4c721ed045601081150dd65da466e45e9807209522e4c49b1359153e134851d9f2224447c98f851e6a04d43198f7104aa1d7401b89c31d5611ac47640739f2238fc4888ef70a3a01cc7b8451d826a3e4a039cf850072095403941eb9336237423f8615077e0914765865103d514469ff94c309fd143e1df91b489c73ba4aab44ad9c7e05dc0cf899b11be2574471893111ce215c46e8915006e11fc30894832c4e03ac074800b001a013c2718fd71b2a3f7c256875d0b1617ac31786b5244626b428781191fc2534c29685111111143e2bb857312825db2271c177006e266c473884b232e3dc4308847f2c4e01244638f8f1f0e1d74325826509bf0c641aa44d19f5a3d0c7e489f71ed906360c69476899f1adc7c944c780aa289225dc13500c9037634380dd2e4e2e848d78c2481bb04d45328b4301ba2cd45b744af826a09ea0f5c6b103d50fee12189d283d71a240f541fba8864e32039c2691e69015e0398f93095e01cc7c981350c4a015c24f884f2222240a039c52f00e614c40fd83fa80e701cc7c789111c7e131c7c889d70a6212ecbee8ef719de060c4498a54898f14c432783fa80e701cc297853107f73e547c88f8f122238fc77b87df0c5a099c79a40739f1e244471f842108563e1c7c580510a6214bc2918ef71f2a3e3401881830a9e1b3407f853b0a1e247c48b884b0cda01cc27183fa89773e2c7c38f8f122238fc75585230a623e3477b80ff00aa060c7ca8a3f123e295a257c0271f150726048847f0c320724338412b89ea04aa251c1891fdd124e0c18ef688eb008401d829319fd10fe59081f08837020c11e807d1a09103e51a923d0b75102621f87e9167e590a1f3c5351f350f563138c00877b206c20443218172137a161c3b90b9109365c88c8f0d4e09340da82c30b72308c5438237184e2f74396906f185238c43ae91f085872a1c11b86a70b4e30a4a4485a5183d09363538c2710262f743968a09141a323c5438dd320de09345ac832117f60e841618c29255e307c1de8c230b2e309454d885f286d0ef63c481ad05b10c868378c8f150e2f74613872d10261a9c1268b5903560b643c58c291ba60d24b0542d981a610042ac88a90642263a161cc270042374c4098a8706920b0c8bb8b5917220ef439082d8877b1a1c76f879085b32e445048a0d077a0b62161c021042a0b0c8b842d9a4363092166c021258a511c85486c4849b08bc5ac41ff89762a8a0d9c0b903fd04be0858ab8804f009c2d5884f0d365762013c84f0c4a04d40d9804507d21a7414c80271be604bc2978742825f32ac55d97f8804f0a6431281b307d2567c4278045025e124c26c8135004e131c18b8abb137e2f220d9c625109e5a0a097c32b0d2a0fa442792270926008426c8625026a0b3420d8ce31a7604bc0d983e7049a2804c0e84cf25390b363128493109e0f54195840f07d2489c01084d9026a0a6416682d92e52) (ReplayFast.packedGroup 6 0x74530903e80cb04d4032805929ce579c14e8b4e80cb009c09a90f90c46213c34a8a49235624f448f83f7043208441108065028216a40b64201909e009c09a8295053233320b6c84f026a1daa0a0c84f0c4604d40a080550532080cb628517091a489c2694141903a0502032c623004e04d434a82011491009e09a8065004e0b54168955d0dca084c0b6884f25d2090414a82030532086c10782692286172c8aa8f70848305b41098065004e0b542ff8135049208f463a416d909e0194013955d026a0b54109826b0efe01cc168824102da450c101c5f90bfe080a120c21300ca36bc5ba421380ca084c42797a3026a019401382d50bfe17e4120829505a20a64109884f221e1b9435f82190ac228dc7be42418426019401382d50dca1ba4aae813525d245542d482408493019401382d52aba1ba409a86e525d245542da8241826a539c14c83bc8427019401382d50dca17e430285ff2aba0b4488781351402084c42792e9047a4df466f827b042a17e414a82991809084e032802705aa0b4442785f90bfe04d4039914304070a6414a86be82db45544ea4027826a01940b68203003e09949a788050bfe190414a869b053233143f688f519c2009c58e420382da09ac02c816d003e019409a8b6b109e0064b31801f24da0924ae0416d8032213c101846b2cc605b2101c2130952080a109c84f02db042c09a810d02da2abcae0416d826a01cc5fb93548263346c7814065909e04d409882d70bca084c120816d169e09841a8806529cd0d4614c88ed026a55ec1a2cf710b5a5e7a16bc26904270904098813502da52641a8837929ce084c1d987ef068a47e40b7810d04f64a6c93f94c2842709041bc94e7026a04c40b6820f0422084c1a287f704f6089c16b829505320e3a1d9c135026205b413d813504820de4a738351293204c493f83b3021a016ca6143b3848249fc09885e109fa04d41a89499068a16b42ca95c12afe2b144f082b921d50de62d5813086a304c409a816d169e1b843e692a2848316a4098420184c2240a0b6c1350cfe16a466341419c2a1782098c13100b204d434a8699123e05041358cfd293247e410c8211044235940b691190a2e12349138b1b176d05b602c8699026a1a1c4ea92c5164a5e5cbd885912e81050602c869b0d321a5414c8131026a1dfc0a08261120653bc16590cf0ed61dec9248da30ac5009e09a8027093e11420a0c13500e609ea098c07300b204d402a86e1159a240a039c059026a050402a820100e65b1403e8083026213649138a17026604c491384d90282015409a80732d8a08041bc805882633d2c10081350532020c03e826904820164039814100aa5b143bd869b052a1a1c1a8831b02da0ecc84d8131097246442a790588767016409a8379a53a5bfa0b6c709026a3f8c4ab820f032630fc48187c902da105a1a8c29b040201640a082950a6604d494e88ef092e02ba120c073040209a4b2b4073826a080402c86990d2a01cc13489d080e704d4039824d1ef901ce039922709b20804041807d026a016434c829b052a125c41f4073840209a409a82990ef6050402a80590d3601b4343824106a24dcc28e807286a304d4100814511de4a740a087110106090403e829900b21a6c40f869905360a541a88b0923d23a74301859d037645d21a8c1350a020cae1268f788483080402c81410d321a542928a00840309041008e29059b04d46478f7c8403080414c80590d3604d412085b704d252644f892c525a23e3a120c141026a080402a8cd4840309a40a0805500b21a6c34c8695026a080494d805f055a207c12042ad8f922222100c0590b6e05049aa8059052a0a6434c869b04d20ab402a813522a60b34631806d0d0e46440398200859b1a6434a881b228e0e2c1c7890305aa08643c242ad826a120423685b7188d090602d803d25364f7c02f9155059a3df20a0c299026a0504a2e8059092e0d4434c829b052a09dc03e808308a220fc913414180b2125c1a884a905360a64235813504ee511c0a09227115e34ec94d4141826a3e6c53484510eb2017c0a042018b2204d4343847114e22ba20afc4ed236e592a04cc69b00b304d4100815f109e0cac14a82990a06103402c89af0efe193c13b809904822b6c2c88bcd102e1a1c8e785d68483103c120409982be080409a80590efe187498c826b053226bc14a94e705361d0cba8814d1002103c624405982be0cac14d8099109e140c5348299052a4d741008135164611440de874306f20ab43fc8058855b057c100832b109e140c14c813526ba0a6c14a8b2308a21d0c0de8379007a016c134881f061e042c15687ff2c3a0d146b68c692c221e546a98d3a86f304d43438378855b057c09a884f0656140c9ae829b05320a54591820108a21d0c04c8a6900b301640a2929a80b304d40de8f9b00b2017c03e875909aa16446148c6d174e52220afca23040204d43498697055a20640af42ad998e213caec8201026a1a1c0de82ad06f309ec1278aa117460ecc5d242ad909e576409a82010532114418b837900c902665118625004e080409a8687109e026414c8b1b112a44440cf855b08a22bac528864f2d7d08063e689e9109e140caec8623052a015409a829b26ba567c34e93192bce0a6433a85250a663ef4186820117e210440f8855f258908062dd851b0402))) (q (q (ReplayFast.packedGroup 6 0x35440b929707de142422181ad004e27d4b848bbd07e2141c29d84b71c1633ec6e1868d0a1d0a162d483f683f3023c25985b70b420b52047ca6f011e13b45e084eb08a1023e5dd808f03f210542d481f994de2f0426d8b810d4e0a145dc8ed9291207e2142cbb709e219843a585b7168a1044ba541f9978a1e3c1d9408f976e023c5e18813177627d4537841715c208cc1a7846d1782081c5de872b17020ee406986a7091a4bcc68386530ca21204079806f050a07e445188a51246106496e94af0cce1b54305428581a60ee40ac872b046631c49c694af111e24944948923216a22944e48459054e025c33383750509120642e848110b112364b9896f0903248c893848088db2f0c0478bbb082e2b841a79155069251dc4a289411246449c2368bbd090352bc63881f983f229ba236ca6f2932093c0fc44178692105c5de84032e12149c95e4417978629bc5c0849f1782159c240965083f359745c0408f97762edc5e181f915c211b45e08b8128ee251c8558941224e25144918a6f04660634037894d1776105c40989f513f2034c353853d131e12342538157011e518a246cbbb176231c4a579615177911b65dd8bc3176e07e4570846d082f15b42b58bc1040e2ef20fccbb7178629bc0fc8b45045e123424f8bc10ace2ef420181692e121bf42828bbf20061f8420b939f09e2414a24fc5a9082b165420a448d94de07e45a2822f176e2f0c2468497178213d47be827520f9125e8d685d30fca1d9a246c46d09032f04044864f03f22d142e88bb909e2485a236c4f51f7911462d48bb883f316b40fc44178d3e2ee220ac5ab177229bc5e28a8117722efc5e2878914de10542be8b80882b16b45e042d5977229bc5df8bbb21f6241c4b782d50f1a2f1216aca6f177e2ee45dd90fb120e250489d8bc1121e218c2d982d516890fde05883f683f316e420a8bb7027e08e43378bc1082e29bc5e2881103f204fc56e80c5256e058c2a6806d12ed10565e08bb709b620841c985b9178a168420a441789da29ba20ac5b71772558c5df441194de0fdc05c8bb907de2f0440b84ed09b610445dd80d50d4a4a5a208c5b501622f0453784ed176e100c5de8bc3102e27d44fc8bc5286e25144a38923215625d420b84110ad210545704411976e100c5de840707de2f0453784ed09b659dc903820902b22ec40798ae106be01b4208819e882f1f94399872f0d821b0c30886891b5910562039057082301644498c5904f10fde5e08a6f24662e021dec4ed0ace1cacb3b820901b9076689d8943130644844a088c9129a13b440883b5140a4b9c0d581d90f16432c05987b50d9e22b44e483bd088d0fa695e87e687933ae475e8e971c3618b475143bd81a2155a1d9c3b30e2604d429f921119b50ece389854300b2213c2d790f709761af411e80272d324464392947f115609dc66f86770cb50de630893f486a32c1c5298b0503aa2c2a1a2cb0d14a62b544e389cb15f2205c195c85f0bad0c863ba82251da60a2c40d424982ce31da087c815021d012e124804a85af0e8454d42d5845e0c82166c01911650b160628146853b086c266418186ba060214ac36115c909c609a829e84c70d5c57342498072160a0dcc1f50371024e0498f6c8483009ca25421384861b72000c7310001080e0858a6c84030b6c4d3416d85b620aa047c035011d050602c8270822b139cab040e1af0a38f206fc5e7293102661c98bda80471d1c011407397961e4a032c5ad159216a458280650b562c42032ca53255e2b52015c3b906460c940154059804e026402c82950536213c34a869900e627dc07080df12061454a8a806529e5037e42780730536009c06f84af00b2038404c86950d3227dc14a864b2cda4afc52b80652c91037e02c8027109e01cc07086990d2a0a6414d8295013204d402a826b0282526406f85ff0c7618fc87e8c491546246c08a821904420e3c3c99227135e0caa06fc84f12062c8ca8a806529e9026604c802681bb13b42e183c881330a6409a809900aa0c5c0a0810b00b21a54427829502da16dca2e823f01ba2fd431f8d8f058a22aa06ec299026a026402a83170282042c02c884f00e603842db80dd14261a64584851711024e0a06ec84f04d601540398135244e140430f8f791c8e3f0c79d867901b90266427807300b2026409a827b07ee16dc07080df0952213c280829b244e3acc14c82db00b211ac7cd8ac11f1634c464982011dfd03860a683e881bf04d4427807304f6016434c869505320a5404c816d0406088406f80e1142616244f181bb04ca0c5c1868dd90e36207c2a04203909e04d4039827b07ee016434c82991612145c38894f70282517496282c10599080609a884f00e609ec14c829500b20b14481864504c60a6414a81bb109e01cc14d895500b211ac09a84b9142e0c0c91387591f3505b62ce8058828304d414c830f004d019610c91e90dd5009e032884f004e04d414c9091176d005613280150fe502d64ec806280cb1f3405a884f00ca093410040b580aa04d4b62814100ca009c14a816d109e0a640398aaf1b5e02d424691bf199d02d601380b515323e2a0b6c1352d8a454c0a0881d127e1fec481414180b216b4311869d0cea009c97a82990716464409a94e7053a2894427931926ba567c0328141155e4c9c1a297a30d7a1cfc26b414184ca) (ReplayFast.packedGroup 6 0x386c23b8e4488232c1c9068ad4836b2b540da8b4087ef18cc71b43f18ae22c1a0d9c1b32b250ede24191d50b21029e05393fa86f312fc57f90cf0916144c2ed84fe806f00dc754437585b629121b2c2db13c10d3e16d950c865b096c7b942d593ee1fa212dc0111ef238f412d82771db50ae61ed88a0850b0b6caae425b9c7a25647c040119c7a14c400842038f163d5a0ebc12302ca062c298884f2895062e25a81b882cb16ac0a285ad015206e40918135150e05940c0c68f1851059675d80b916b105862d5979e815305140548119047a16b40d091430bca05945ad85ab02c2060440e8203178e2fb462e8a97045e55d46058055135e5cc20c0d383288a2f1c9d88c6f030105862d585ad02ca2d6c0a2920b023205820c0cc5d152e316c2268c5682cb08f4054818b034205940c084fd0a6609e4974877f0e6e1a2c22e88aa831714c42d580a9028a009c2f285ad049a5e7c0f0944d16e106060a280a9023216b4b1485e5004e5f64298824d2f3e060430a8ec883032d6c0b0cc5d18b62f1c633859503ae315a054c1450a6208f40548755032e09dc4a782b90a664b8444684fd08ca06f41208c5a8153065c10d841b015208544a785ad028a009c14f85ab0761056666f863f0c8e1e02091c0710b5604760388835183e319c0e3815d186630d440680d5185a1cac0388a15151205640479505278206049f18bdf14720edc0b08595185e06b43c481d70a32062c3db811d024602cc2c7899f1346269432888bf041a272412d92ce831720343c487b5133e26644c683eb0d621d820c0cc67160a1f9c3694159986a057461980d52a522c14b6e8b9301aa30b40ac8c67101a1cac54483b901a61a9c64d8bfd074206042ac8459035a062c617950b17bd060603887891d1905760388c1f103a19840ae85f50bfa2474389815b06c616b45ad8367160a30d404786ef20760a120aec0710b5a2a240388c1f02ba1af45828b9301a606043308a8d16b62f7c038808f0b560b520aec0710b5601c460f84f52dd62d6c40e9465160a2e4c3538a8901a60354616818117be1cd43308c3520760574432808f05ab541428685950f85057603884f5025a083cb758b5b103a519458286ef09362ff40ae808f050b0dc4746415d9dae0cb20adc6570e721e0206acc1f01aa01c48678505251a0fbc1038c2b069e2d6c54485950b5630bc61a95bb1276242c6fe40d580e216b403880d5050a5bb206ac0d50b5601c206acb5b01aa0d945ad8c2f035a1cec038881d15122e4c0698bdf2a26023ca82850d160a0d9c80385250c0d03560388c331d1a2f7c396903b186a2e4c35383b700e21e2422084012156035416a8c1e81ab2a2406a83b71422285463381ad19d603c421284a7005e02cc0ae815a86cb1654038434f8b5a01c216ac20718550a161038c1e835f1984418407197262d545448c31046e284450a83b901a60b545828071050a218c0d780f302fa1092142cc311512253489d41af98620b545828a89142a28445aa8071183e583cbc6873b0d4e034c40b82371152218c89e898f240a03cc048804f005e1984b168c35050a25044b7943725e63f9c0d79114850b30c416a8b05151228545088b5500e2307cb078285120e37f4615840306f101c635380d3077208dc2e9815f2e82594406e8941129a01bc0389127227a263c335809102a650440d3896482a7129c223938d02a622420d3c0d3034d0b560bb86a71512034c618881716aa08dc5088a1505aa175c1e691f106ea0f2a16aca89230e30c2142c3ef06ca0fc41a784ff050a0b521f8ca89142a28446188b5506ca05dc1f883ef082213cc3278c1f011203d41fb4411827e0fbc036819f01ea307c13a83f79062493a1f8c0d3046e174c0af97412ca203744a080510c2218c489388c9056e44f21b2c3ef0d4e2a2406983b918622d5411b8a15160a0d941bc85d302be5d0406e894100de01c4893913d131e3f9c4b586f5035e111a1bcca8918625e34b07873b17aa307c95f8505185e1984b168c3517a601b44c94365960a0fbc54480d31862205c5aa8237142228541b2978d2c1e1cec94692bf17be30bc8f281ad15e90d9635380d3077208dc2e9815f2e8203744a080710166449c89e898f0cd61bd422381a78356069c4d5434f89662a240698c3102ee0d3c0af965101ba00bc489434f850a0b540bb8b5518622a241a7874b0d4e034c40b91b9079a47c41bc83ca869f05dc5ad8a8901a60ee4618881716aa08dc5088a15249e05a464686fd17be30bc8f281ad23720f344a08447005e0144059815b82b6209216acb9316aa30c454483f1069e307c61582d5249e0fdc1f78365086a5c2429592bc87ef1a9c0698817046e4a5a1f8cb930d4e2a240698177046e284450a85d302be5d04b2880dd06eb25043089127119244f44c78633009e0ade3358091005e01dc4128841108a43b4443923b056e379a1a7c285183e0b5492781690e3a0ae43ed42d591261df2142c089183d07e63898f26811f2edc53781f9168a023c25984e501aa0a145dc82d5017216545e0881707990a1653781f9168a08bc04786a509ca03542d485b50b3a2f045e28bbf102e175c94b8789035a25341f790030a0a0a1457084a717624b245de815913922e02142c3db050a16a45e081f9168a29bc04784e50b3a2efc2da8bc50f12400c28286a5045e)) (q (ReplayFast.packedGroup 6 0x3cac685ad116a213c21e94a5086601b4043808107de2ae416b8405193a49dc5f0400f8b5a5e74ac685ab07b613ec6fc400d80ce213c00680bd006a003426c843307de213c111877f00ce04ec007803b0d6e3c1a01dc00f1cd200ec03fc6b71fa900ee01c83d711c624c44b693f30e061b24365901b0d6e1acc35c8a0b030a361c1fc80f90aa615d2007ce691f963e847e88f051fa63ed423c8a0b2bbe061483590b701ee1b1c29c85cf27fe2282006c0350446213c7348067001e3f2c7d08f051fa63efc04d8ad11416577c21388dd001a03dc2f686c71f5623a41fe83ff096614e4288400f806a213c3bf8067001e2cac2c0846d007611fc14b8ab28077019c684842705b60b7c5ba94e307d1003e01a8223109e39a4033800f084e3e6c77f8fc11f7a35ac01d8fc300724674aef86b10d6a0614a2487a70d92270485b82e72ed9003e01a82230efe2f0c18b831300ce5154ae0829700fe003ca71928d297501fe4f98ef91e0609a433e400f806a088c3bf8bc3062e0a5c4278e6900ce003c7e78fa51d7a061403f89c0801f00d4111877f17860c5c14b89f3109e39a403380851d763ab475b8eaf15a2282c8ce82552bbe2374007800d0f5a1e9c36490ed11d2252c148929f285a3a92042c03504461dfc5e18317052e27cc0338085030a35547cf4085806a088c3bf8bc3062e0a5c4f9884f1cd201fc4e081271f4621a44368853130a1c04347829126163d3203fc3132b82515418b81c7164e021403f88ef253a008414883ad031e02bc11e8346806b088c4278e690efe019c216842307a200d477f8d091f4e3efc01d818527163acc044896110da0f6c403403580ce213c01a80bd88da1adc04dcf0505da3f4a01ac3d10446213c734877f00ce2f0c18b83e71fa23c146bf8fd3030a0ae42e78291262615dc7aa8eb9159e24ac49a892f125a19ac048803521da21bc42b896712fe1a441418129024e026c05e87030f5a1e9c35380d301f2073c4c543e78846019c42786b71f5a3c1c31881850c02148c7e443d1885a213c1e3cfcd1f961adc7de42cd8a463f1214dc2771efd019e036832d05363bd401c8f7d109e3e0430c83d711ba237c474895d04d209dc7998f7f0c661adc8b28f79202e109c0338f748407259c30c80390cd6208c931923b26921adc34886b5039e1234101429b80da0cb414d86191efa213c166842708623dd47bf863105ba0f444e188dd202e23a42968f7b137609a479942dd879e0784a2687dc859b213c13b8b788537213c7c04287ad92491408693db2ad507a630681df88ba115c27f9332837b03f4505418fa53a23bc29b895716320b3473f80ae82775b5c7d1410194f2304c6dc40db89c60f1a02fc5a902c9017613d802d9f7a00b413b8eff1f7e036c3ae81e8805b00ec1f3802d079e01746438f7880bb00b44278fbd00ba017c7df875d0275017e02a803a80bb00ec02e80551f7d01761e7802d109e193c0c78432805b00ec02e827300aa09a47bc8fbf1e7618cc0de810108d63ef42c5805f005906f61348f3b007601547df82731ef201749ec82551f79017602e8f9a805b0f3c01693d90066391c7d38f3b0c7200ec222810101920a4c14b8055053609cc7a88f8b15823f047bc866b037a4d54296814f1f760c0c16e8f64837b00cc72393d903261f3a0c7d3d9031e00cc723805f80be06f42228279253506f67de84291f7e09cc7bc875d050d04ee0ef813a831f0f3c284413b8c7a15fa06dc11900ba3e6c9ec857b11c6237c498895d0276036c97f8fa6827704d402c813b1ef1036e06d818503d1036e02f805d1f36193c56080db21720a1a06dc57901b61f6202ec52f007700ec13b8fbf1f8601747cd8fbd0eae0a6c7e08613031e108c7d385072715063e02e8f9b00763f0c2df8efe80bb017413b82730379017601d8eff1f862b44471896d04ee3efc02e8fc115621c043d790cc80bb4f6409a94051aa900ee7e1861f079e3ef401d805d2536213c0c784291f7e1d5c1438509a89a42e2143c9c303bf18cc1348f3a831f0f3c13b843280bb187c2938fbb1f7a3f0c30d801f00ba017c0ef8f3b1f4e4cbc4dd846b050d00ee2938fbb1f7a187c01d8177032e064c0c7894f101211ac7e18f790eb61b3430d83d111c625b4498870322c60b843318fa683d309cc7bc41df83d2077c2a88adc8a0f257c4b6829712225eec6a14505805e013c8b597c089e74b9c8c582ab2b1d0d7e47a9610856f0d5ca4c41a186be595c0b3873d03425c1c02e803d1ff1082639684ed200203744a28209299d054e276881723ca251c4ba90ab12822324893894d035a08dc1dc86a71db2034c4e496e7227a14f48c392f323e201343198091016e18440a982b681771a9405d44e7abea139c81e8e4689cf3e6cb138e4689b719a44b488471359135e72686b71c9d135624584c12b62166427f44d38f5e3e42266c0d30466142a074c99b11c2259c473885711ba43b423f861710724c24985909501d249ca25dcf5f1f3a5aec58a44b78872457c6bc41c5838a508a25ad2cd0fa512be3df86850c1912a62ea83db09ce2c12253c68f1621127e3c8833e891f123cb3e448d81a6033ca164481962a3e943d78fa288db2db47ea4465a01630840878c2688b306ac60144518152067a226cfad0be23f22221c3370d011096bb28076882f12ac24a9552882b) (ReplayFast.packedGroup 6 0x44ec4a088c91286260c118812307a2251c8558907046e2e441a284f10a0e2e521a2cb91171a0e845ce84ed046e173ca9483450ada3ef21e8cb9d011e1be42ce80d0846320443c583990462432c8fb92e70f6a1bdc4d840d187a22e62063c4e91022133c955800701a2033c05c92ad1352236411b921d128624044a289230d1e031c1e587eb090e12143f086a115a223744738d5511d2431c48a884b0de2252c2278077295e526c801442199aa023a19ecb2b08fe2aca070c4d9004258a454c4021804201549c18027011e13640bb8131052e03840cf8a910bca2a62010c65f09b204c421a863f237e067c0bb80210b9e46548d385e524b61fc4259833d289a16a40138421292213ac091442189b238f476484ef1d51008614b802109b204c421a8a8508061084013826b13a22d8c7be8e3d1d923aa4075864c804313640988a85004e067c4218020884313640cf91bf150a04c4355845d004104c62a1827502620f7e29892bc8263150c2a6829704ea10ac13b8131075614c41ef855b1d66294c56480b90d890f7e13a82770c42150c2a6866105220a5c1358531084200d442784e513da0f7c2758b0487bf0f7c2488aac89cb27b452944219efa38f45188a5301d63aa201ac0351b7104c62a1866104d6153414b805504ea10842158277079e023c2898531011e25440988a3114a603ac754915509ca0c647518c711d5d153613a80550a99153e3f381b3194a3aca2a6c5310769150e298827704ea067c2a0c9ed160504c60988f7c824f295c802402b8056049a29ec787147914ee1d988190e2a0ea44e24481950e2e446128a372ca1114e229819f2232149c0bb874b00be09e454c80731f7a3eec7d38a411e750b0e13b8055076a450c8df8177004e023cb9e830f021609ac197965704ae092462287410ffa4914145804913024dcc71f82c31cb211ac61481a32c4e1202161ca99081906b65b28b9d18962a4c0d680d30d4e0b0a28ecbd90239146eab98817189914667cd8e47006616f20c7cfa3031e3f4223dcb5f2f2d10a61448a5886230a7c55f831116410b860d884fe81c310a4070847b15bd03860d180e115be10a482782e08a2f074447e937a8a2b58140474145828a023a289c61f2809143e07584d68a1b14bc4d94021826609e401095f68a172c2c87d8b068a13034c0af4325901e13ac347832482df538c16f416b82d605bc56e81f08a0f32bc6fe8ceb0c9e0fbc0368478845308a453544fb8742023a267c2370fa90c8e5318b6716ba0c8c5b044cb952a2a2cbaf8a8e89772d9c5ae975f16c103e61d5808e81cb0394223817901f220f2246c3ad011d046e0d5880f09da21dc08d44798872127421d432386461e3211ac4ed173a2b5411a8357171511b68ee964a80970c1c18282f91fa63c140258f6a889b014c20e40bb8176116a220c825009a0144b3b40ff81fe209221bc361011d10c654c885088535e1c7b944238e36023a187c30f2122023a200c14b011d0ffe0478c9926aa0fac63184bc87d711b47c043e993c6023a1aac8c706a90c361868471011d0f9e991888886271a14314860c85bf0c4c16f808e814f132c05343d189da46ea1dacabb074b0c5c0474347860a3572192d11b12f2268c8f14323a3de25e218fcb3d0b562ce216cd4650d79047e27b82d88237047c08d9188863b0ee4b259651128a25042b9898d217d07668a98055135d047e89d8943224208dc0ec811f23150bb632886a327410b9e201970885b30f6c643416982d248d2117c78b03560ed41178325063e0834a8b422f8f160ed4200822f11a60c74973428380ce38f2117c22f1935095684d97371bb90876afa81250caa258447283d7296e12ea0fec39b03f9074e997934702ea08720e7ccd10b1a06420dbcfcd1c9e113475d41a9835a15ba0d3cfa3031f19247a141879c723cbc7aa86491e9905ee4e4897a827708843b8412982763144549812916ca2e74957859d024504a609d8c51025231346398a930b4a01c4630894712ea0ad45ce413b8b4604a46268a9300e2169c5b28ed9173904a62cd8b650252301c5498597186629cc2d58c508253165c2cc8c511866070c3d08a93173a1a9c06992af056a2d944b79127054e09f4adf402b8d4e563406983b9005604a45f5813b10b2218489389792dce1b0c1f583230ea62fa209dd58d0466034c1a480f3049a01b40c4884f166a35dc01a8b771bf2003c27b809a805708cc35380d3077200ac5f4813b0ea61b0c4bc886102f6083209dc23307f21564430817a80571a9c06983b900560b62094c5b92f3a22d48aa83ad0d4e563406983b9034a06ac48c83a504fa44f44539127114a21844b7841901e21b0c3178b57016e07343a9925d1629049ebce88b50d4e563406983b9161e2bbc4e589c7024e1cb422081a90a8e42ac452868901e203cc05b81a6824f1a9cac683b9161e2bbc39682d8806b23dcac69155075a2fac1d5979d255e00d204dc9190b6216bc5f5878b101e026c45a979d1a3a06ac1ed8e3f22aa1a9cac680d307720d2421b8f8b00aa32740758317040e061c08c89b903a602f643e84008137213c2d885af2f3a34747c582770077133c7c8400fa2aa093427b800f049a455432f86590075021605881cd196e09f4161403b85ae323c007884f036e5e741d0958d11ee193c02a900f197a00d62d48df8801f))))) (q (q (q (ReplayFast.packedGroup 6 0x65c3e741d5827e34bc10a83b0838b11143f141b5877230a44b886a70d1e151c3c58bfa835722d45ab8beb2f3a2dcc48c416988d200ae5f58919101e1e2c0154155930e1f7a08fc03f0a0201b49aa94470f722ad43ff8ae32b1a35dc4148508823b0ee406984488237071451e40f39d9a023a076d1272dcd03963548a5301a629f446a82a681a31a2434682531b59033e06986a70772203c1cc80cf01e6216442d91271192116c22389830552055406840cf8732034c35383b9101e01bc06788a711a2268c1dd82a901a3422c13f40cf90f608340bc918a819b09f489e8006818f10ec23c84fe8177136421e843b0b8a100c46540b78e42023a059c0b307320072059c4ed102e034c1dc9437003a461c1e68941035602dc05980e52311007635380d30796461c919913b0d1200bc4a091272dce0a9c027916128e201da003c007003a2b52003c0cd173a29ac063812309d6001c2d595850176033c5a08b91109e16545cc81d5172a081c27a8b970ad641fa067c5ad000d033653580c70246001c2d59585173e203c5c8823115aa08cc067808f01a2033448480071722031c0918a6b2dd6166c27a8b9921f62e52066cb910cc2033406cca8d011d033689082db019903462ca8b41045207f45cc40cd818e048c00385ab01762e7c535808f01da02e41cd81da8177001c2d58b9f101e03345ce80d1026a2e4405d80d9172e16541038b99172a1e24352811b2b0a048c8f7975f0e9a1d5c70583f88237047c00340d981a22e44003811f01a2007456a80cd173a15ac09a80070b5656147e640bb803a2b540668b9d01a2001c08d8b97017616b43d140bb8692001c2d58b9f101e59644c488bd1322249c490856b0e560b6c1ab8b8b111602ec06c411b9722001c2d58b9f0b2a081c5cc8b950d7604562d4811c81db16b45a040d1818e001c2d59585003a2b545c8884f01a206147e640d19efa060c14140cd8232007400385ad0f460d8cb8b871b19aa51fc16f81312b8252ea00ec01d1721031e2d48006803b29ac00385cf02ee06d42d58b9f2a5216a4047812307360c92003cb9b000e0e4c5358817018e05a41d783a9168200745c640c7818e0d9c0668b9f03f22e42066c0c7173629ac40b800707261e9408a83a707422d0404780cd0232293c036876f023a167406886ef04ee2652066c7a5000e2e6c08a83a70742023c53584ed1682524c114811d102e0e4c15d828a818f031c5cf8b9b14d613b40038115074e2d0440b839307421e8c15d8b99011e2b54a63859d0239031e5cd8a6b102e001c1c985b907522d045c681ab23ae16d403840079736001c06380cd019e29ac276823701621e9408a80c7011e046c56a91a116820e6ca1b949323c2251c08c8205215603b40368a4e8237023c53584ed046e02c43d28115018e53345a080c9023608241168b9882371cf41ae941305922b72066cb9b000e1e9408a80c700b2033408d873d06ba504c14a82af03e25b24a068269053e0ed4297955a855f1cf41ae941311ea10a491e42958f4a0454063870b011e29ac276881116821e8c46c88c1023a0a2e2ce8b9882372e6c003811b011e033453e8a6b15aa13b41048b99243a250c89085fb168216dc116c08f14d613b490e8943224217ec5a08941120e1e240638b8b17220d2c33087a5022a561409191bd26c243ec17786ef172a4f24aac8b972b32100ca6e91b08413023c53585a10b3a2d04a63812282372e6c00380c7019f0d8cb8c8b90819b2e6c00380c706ce2e4460d80891585001e5cd8007171a29ac5cf88170236023c2dc8b41072a00760d591d70b6a048a003cb9f000e16d42dc82290245001e5cd83b3045a00740038b8b06b603345cb80230106050c84440cd876608b41ad8b9d003a29ac27682370ace0ef406e886707de0334036954504f24af45c8400797360ecc11681770236023c5ce8a6b09da08dc4f789eb00b20c64396834d17220a2c5cb85670412037443382af019e001c220428b8f2e1da48be943d05162604306806307c218a211ac363103a056ca3f865d0c1a240c1d082d705160a7c10784a50259082e5339259041508c640e82d8831b2194047411b8b56016438a818d045904565cf8169022a171c5c6878b14d613b44f589ef16820e6408d8877286e2b54047894112860d9c4649121130613cc3779150822b29ac11b8b8d0f1605a42e785b700e204541c9959b06c61c62100c23906ce21fc09f8295034216dc04785030401007600b801d051231fa116c2352f6208d4047823114d62e7440a8ad50ada51dca19894512822e2c43889070b722d043d1822d0de605445cb8b910e8e44345ca8e91251908d65ce82ed14d62b541d6856d046a3df2176c5b9069208c45358721173a20545a083ad0b6a0c5c0918119017226a2118c4ed14d506360c6816906c258220c6c72102d32e7c063ca6b173a05a411b84ed13de27ac56a856d28ee25144a0898d120e031c04797b11d2a18d40c6849707ea2e445c58b970ca619443f28729235e1a2444188f1260637f4b0a8b94818f13b40b480c7046e0eac11a87a5029616dc9c295850dde1faa0b4c0c7046e04fc2768231253a0bb40b48b8b1d2a0d1614a808e85db04fc11c81670aca5902118c4ed046e0d241b0808f0df232b45c88b97011203d20b4c67302d254ea063cb41018e2e7427689ef05da) (q (ReplayFast.packedGroup 6 0x23c21b8267009602ac65b827d06c607ac17e8399046208b465b827d000e136427882d51e063adc0e883db08720fbc82d8b5c85ab13c426c822d196e09f48438aa508d63b9c81b8e7705120b5421c83ef20b60c54afa8e2b1c36324c720431583063bbc77c8cf70ada30ea16ac46b07ba107c16a8ebe85fb11ac003835706c62b242e682cf0b6a05d2167d7df162907ae1ed964682eb0ee45298ac9161e39bc60e86b50d4e44f45888aef114a1eac39684188157012c21b8007011e0d5c13388b5015608fc0f58293265e4d1c17682fd087a08c402182cf02ea2bea17ed347011e0d5c27f82fd0e420c5429f9021231e089427083310c524894b6a84ae86634d1c021849506610bf627f808f116a0d8c1ab934705da08b417e8fcd02460e7c02184952d660cc404f87f9082d0e7e912947885fb023c81b8c690b750bb65298b0509d6294c06980b1077a03c439090ab062a14fc8108947231e089440595d283d702ac21b808f06c607ac13782d9873208c20f5c0ab086e09bc0f58eb7059b1ab474b41eb811e012c21b80ab196e09bc11684ff09660d8c13382cd1dce07ac3d282ed1c9e18448698e452aae4e5c17e858505b23942176cee70966060c7838eef0c22434c77e92250be6555c77d82fd279a0c5c78488e912b62b5a0f5c23f04ce207c0f542cd8966023c79f8fcb1f9a3c0c176863303a248942f995570dae3ea417e836b046e3f3c47987af073d07ae65b826f045a13fc2599087000e22d481b81ad1cee05c42018439059a07ac7278e2b1c8a105428b42cd89c61304aab84c31a6a0f944ce426f800e294c5828b0d1db22b22055c04b086e001c04782670b560944149932f015610f402b80432d660664118886b0f2a1fe4b47851c846349047234199916a0ef2055d32f0b56001c0478363116a13d450783bd045a02ac7278e4d1c9638e471b866b0c2218cc0cc8e5105fa38ec1b6854504dd06663ab87af18a102ae047822d0b560d8c1188f3f1f963f347818f530486013c31995e30cd600c405582fd1ed20db42a2819881573c0c7e69347062a3f3c09182cd1f3e11cca2a85dd2986165429b8fb30bb602aa166cf530cd61254b598fb3011a0f0c99c82cc8463023c77381831e0e3bbc778866b0c2218cc11882fd1de60db42a285251e0108c60c18f071dce0c5c784971d18662b5c3d7836b12c62b1c46b8230845b08b47c743bd94a62c145bb8b1084a309441dd8eb91d761adc75943bb85de0ebe1d18e4f1c9a1adc72343a3878e0e7677381831e0e1adc77f4251996e16ac27a883304a23adc70d8ebb03d60e562538b0484a30bbc176822d03d6393c715841504a10bb67e68f8f1e064e8c128c1d116b507ae0c1882d0245035672784151865012e21b8007011e0d8c13382f9060e0a4414b80d50732340c128846b03d62c3c0258e2b1ca238ec1ed89531c81012e0479087060e0be41a5841f00960bb40c1831d9e7e33dc7cf42ed9e12355477c41eb811e0c1c1b1908705f20aa41cc8d03075a001c1dc832703d6294c047830705f2001c1a482ed1e7e3f2c7e68b111e063da47e78f530486013c07e874d01220c744ee882485db023c1838e6905f20f6c025875705d909461838363210e0be415483991a0639a41dc82ef09fe0e54259839d069a0d2c7738e4f1c56394471d8e391c6e390c33580e70d9e091c31982510c150e7627f841f097e0e6ea25812286970d2c1a643998176406a1cac30705f20bbc0f5c325083e07aa06ac5a901a9035e2878a5281ab023c17c8307052e0aa41d083ad06ae0d8c06b8c87087213d429b85dd0bb616543718d5f15da3524482944b01a907ae1838327060e0be41a4804b062e0abc1648f031f9e07ac7cf42a98552386a06bc08f052e421c148830705f210dc13380d71a060aec09140d7883e0bbc192834d1dce0d2c7288e3b1c6e1b3c06b434d9cd23cfc7e58fcd17de3ea47b48fcf1ea6090c1e086cf0cd636b21a5ce691dce060c15782c91de63c2477d82450cd61b3c1e08aaa864b0c94193ce4d1c961d5c72843259cd20c5c79f8fcb1f9a3c0c7d48f691f9e3d4c1e086cf01fa19ac0488a9e862f3b9c0c187f485df294c58280b915910bb67b78f0923323e9216cce2b27223922164cf531eb23bc46588f4680973f440258fa085770aec70d847d1c9d0aee154847d1fa20abe7e680930e0e3c1a154ce971d7a3a9c75c8cb11d6d0a8e79494c10d6e52fa132c0eb14a5055613280c302a90a56235870d03010a2e44f8d0682cb0a8c193401598ea00520a7cdaf08720932084c1650a05041e0848275029e276c08387f72ab20e8a13fc4f50bb63a62129c3b104722a0a034c0690c8655b20d6c1ad0225074e20f85dd0aba074a11bd3cd07fa0144729423196ee0e72116c4931c7d06b636f8b7709f104a609481ac801f16acac688b5001e2fac5bb8df8845320dc28142159b7200aa106cf211e164e3471742098606042c32e8725223220740f182d711d5081e19d83390fbe16240609022835706ac6fc4205851a278a0fed5b516be559a0fcc77f07ce14b486789b283b707e435781da83f3207c2ef80050899076e19b8e2d044a0ec42d0889883ab131c0e041c586761f7a0d0c0d301e2204c5984197a7ae491484d4193af2e17040af405b84ee064c0cb805b004e4b7c8a981a10efe426c0ea81c50326) (ReplayFast.packedGroup 6 0xec41b4818b06325f940cc81eb1c5a148c2ca95b100fe3f3478193a30da101fe73481a900fe393a0f5d087276a1b9c0ddc325069506a60c1831700123bba0cccee71f95062e58782ef154d01e6297807882f3547c1d84079a292293c844826700960b6c03c8b7f02f20a4c25593470f360b420bcd08905b62dfc88780572fa247ec5278177210e09c40bc813d01d65eea0bcc5ab047a46443378d4d05120f8ca11407982ee0b6c14b8291210e05c488780ff00f204f40758d02827b04f480d40eb87b60b6c20f821f16ea12cc03b8e4f1c9601fe7288e4313be392203bd5f900ee210447493931f5e3ea479c862d1df501e60bb82db221e03fc8fd85cf047a09fc681901b00fe01e42bb8e4f1ca238dc71c8e4907e624aa03cc3c900fe03ac2bb92e300f103fe8438e4d1e0a3d047aa8eb91f8e090c0278091078a03fa0b8d0871cd20b6ca608f29276a1b9c78e817906d60ec42d5817102ff1274094417981224ed474994c1226e379c681889b112e107c478884912ba1f5ca46417587f63eca0b8c6b71a0504f603f82b88253107c27f948d0966244a07dd08f2991039e2dd84ff143e10143cc8cd681cb11cc26d40d5ad5e3e42032cebb1c9e3d0c7e08ca11f45012e139808f00960c2418282fb00ca3f347b48f8f1f9e03947e68f8f1f9e1ebc7b486cf048e3f2c734829f04ce3cfc31986b701aa3ef4245955681cb0a4c19440d5a74607cc7d94065811e012c184830500ca05dc1b180fb01aa38a4003835706c605dc072829303ea039c09485b5206d04a60208293060a0bec1c581bb0ff20f6c52592ef190d039e0fa8ca300821644184830505f6480c0948afb0a7e14c46f5843d0a4e543c97740e582960c1414f827d06c605dc05d800705f6053409c80e50b6a0f6c81b8c8708724c7c27883ef2846416c20586fa81cb0a7caab8531190e512c21c84ff0806044a06ac08f00960c1418480fb00ca001c1b182fb0b560354072829303ea41042d4812881cb16a414f955701ca048c0738c2681ab16ac047804b00ca001c1b18309060a0bec06a829303ea410407d81eb025307d4058967f24064c7cb8e837b2b6a491c092875718123dbc1b68f5881f73e4458a8e3f119e3e540198d5481ab023c0a581eb053e555c06a407f8eae01fa06ac0e520820a7c13e812301ce03540be812881cf2a9c3ab85551fa903960928122812f02ac02b8f91162a3cd4467895519ed0196032836116050196184830505f6019404b829303ea0104651800704ce0d841ab82d52cfe480c99780e715f6027404f94a511fe14fc810853113f639ec07d8312812f0194182829f04fa001c1b1836107322c340a5826f0b6a0f6c28d8c8701ca13c45834065860a16ac0328097000e039c255964681cf07d40cc4097831614c4b2340658b560c24182826706c22c440328e4f1c7e1ebc728406580ca025c75d8f430a0a3f5204bc065012e591c27b83cf0d6e187a04bc68f160901967e884d31fa5012e047804b0756099c003806501ce0a4c064813d0b5a0594058901b0063392c781817902fe00c47a98f3f1f9618cc7e6822d046213fc25980971f52107c1cf8122812f08dc83188f30ade227404b836f1bcd04f6025808f00ca039c064813d05da08c42d68502827b012c047806501ce032409e800706c6099c0ba8591017608c427f85b90182031406483ab027a06b40b88403137e2b7421c8529170d05d62d6804a81cf0d8c2db80e71f9a112c09193a30b424e5a073c5b90b5a039c0b2d5d90a0608c2073c3ab03e2001c09e85ad0b220e640d6823109fe100c0734065811e012c09e800706c6059406483ab00ca16e41de406580ca1642095c59b160a04ac27a8125161e2c445839619161505962db813d160a16e42d681650a0617542538fc082cb04f4225827d0b7216b45868a53000e11b4225827d075607c409e80070b5a164428d81ad161a039c1cc80e508062c1a073d5ad0abd02ae58a8f9308fe3aaa025c08f086e22d41ab804b0156039c5818165094a406c1184165852e08b400382ed16b216d405882c7150e2f746118157035103f61678f3481cf02ac0258437011e0d8c13380e701fa05941168f03171e3ada0b2c5a91c5103f614f827d05f9039e04790870156012c21b800706c6099c45a82f9060e0a4473482a91606039c79f8fcb1f9a392c7818f531ed23f3c07e80910cd61b3c1fd8a9f1f660efc7cf84890745039e7348ee701ce0c5c0c182c9055e3bbc7798f09048a19ac51d86331c21039e7278e2b1ca238e471b8e3b01fa1b3c07382a1276e1ad40b240ab809610dc003808f01560a5c0ba82d9075d0bb677386b7176a135a0bad34706ae22d417685ab033102ae0258437011e0d5c1b180ab053e09f40ba82d907763adc1ce8e1a85b3048c16c82951f990b6616c82951c9d0b660c182951e0d05d60038a53160a09bc56485ab017205d475540ab809610dc047836304ce0be4183829101560b641d743158746135a16cc2a91cd2421c27e84b305b23cfc7e68e4b1e063d4c7b48fcf0486013c048866b01fa1b3c3bb92291f6612fc7d442d9862a393c19382d8862b3b9c157831705b30a5462d40ab8552294c58280b91595012e21b808f06c602ac02581eb05aa129416c42d5916a485c0038a5301a602c426c84f1192203c41f78859120e1042025c0ab0b6a))) (q (q (ReplayFast.packedGroup 6 0x29c0018f9e814f014cb1383f68147386c75192ed1d5901e603c8fcd1f3e208c7a940798006014c4e183270eae2aa2029cfd110463d52001ce411f423e8c79b8fa51e9a3fb46f1804f0005007e64380052c8e13d40e781d6802714c4002c26700960b6c03c843900a6007c00285ab0766004c1b480a30b560b6c1d98369066e321c05392ef098a23ea053c5ab094a167c29b8c8d1ce9028e05f93a88027001400f805300f2321c02582db211247ec8a4801305264b94055941f05a1004e002801f00a601e464383b32112012c5bf85ab0872129497787c50f764cbc00984c50ff612da002c01f00a601e4afa8c8704ce012c16d8293000e02ec00280a3047e029c1ae90f52c2603ecaae40a7847e10e416d8369103e0cd419b8809014e32ac65f80b504b1029e16d85372b8255ac25292a50b0e103a051d64709ea22d416d83bd045a4644a828a3522560c8c09094de800b10e416d8b7f2752001406384a50e2e039a002d4b71d122dfc1e984392bea0b6cb2384f5265e028c053874b0bba0014292841d0c56087492e40a785b60da405382191fe102ee16d908923f6452405380ab21ea507caae40ab9a9a381a053c3d305b63a24a5b83892322026671f8f3504ba0f5a00fc05300f2099c05d801f0b56026411f83b30b5610e402582db014e1b8409d85e3015602d684793fa81571ef46b940a785b6031c9d44099a112014c00f80bb00f2099c02582db04e2026498687971cee1f1405a4099a29205dc8b880ab0dae512c2da837a803f02ec02980790872321c02582db003e09c40658099047e038c1ae80a7070a4c32071c13b19560da440f8cbf1906319422140cb80a601e402594b71d124ea400f80bb190e0f4c21c826705b609c404c80c70e961c5c5be80e70c5611ac92e40c786d202fe7fd85c08133591c128401f8176014c03c843907de321c26c826700960b6c1a481772112293c65591a304e2001c65f827d20b602fc40f87fb013242bc53a89c5221e007c1c284b705ce33040a080fd2b5e4f945ae8a1d187228640a9409985b6468c05f8483229205dc377804701564644264809927ca0e34304810f0e121fdca5984f1186d02ae05580fc817f4524140823d09b902ee03c805308720fbc64384d92bea099c02582db0c52087c5bf8097049602ec3d285ab076602fc11f836906320cd40c7827104fa273c7f290d320b6001a05fd08921e902ee5bf82db232239dc87a94552b82245c0d8851080a70a5c02987d100a601e40238439190e099c02582db05220ec406380bb06fe0e04053876306ba275c33691a303b6025205dc0c700960b6c1d8836b00a60a4403c80470872321c1338c6f01961d2c3b980e31272412c292846b09e2049c05d8eb71c363a8c75682cd25d902ee1e995f5017e066405d83d7138633dc46e85eb29423cba05fc0ff017e02ec0248b471385038eb2385dd09ea19eca25815c81970b6c1d8836b06d219b48d183191ff614940658939209611ac8ae81870092038c2e08eb681c702fc0cc80bb1046069c72740bfabea02fc07f40cbac8e13d4230839a818f012c16d800707620a4402986ef072601e421c83ef190e136413383492112293c8fd91490cda468c8a68525197e031c15583812c260bcc115823d1176207c28d8949121a35e42eb920d05ce30ea063c17701fe452402384392bea31bc1c881170fee275c8a78b51083a08f402484ff209611ac05f8e1b1d5a3fbc75d40bf87a602ec1df83d72c4e23747158e392bda382205dce411f463be479b8f991f3a3d7c7fa86d907f5029e37083692aba46c466b801f22bd014e133821f00a61e9403c83d300960a44767809facd63ca478e847f2a99014e133821f00f218a4afa8c8700960b6c14883b106d6027c05d80c7047e014c1ae8e8080a710e41bf805307020dac10f83d305b60da440f83191d360b2c71689d9211e029c071860d053a090404686650a72061c8b0889b112e21544728933217a02fcb69820d1f3e04846f18574818f0b6c1d884392c8e176c2ee84f51696062c1b4819906323a6c05382410da238ac0d48f028177087c1b5809f05b64224740409facd63ca44118f1c80f314bc03c4095940608640bc40798096025402b8a7f16fe01e413382db02e20a4c04f8d030956031c2d583b30175031ead784eb2a09027e24a8043083e128446693470196147c60c83e1013e031c19884b50b75027e02184a10196027c99781d309ea177419a89b682e3012c04a8057049629fc03c8267043e05c4681839d04c905c604a804b00ae5f4453f8b7f1cd201e413382db083e2dd424e825104de17043a5835d221e060a04ac07904ce012c14b8291012a08fc10f817103e6340a0b8c21f1cd20b6c20f849d018e05c40dd874b06ba5cdc887853b140e130c93d86c705de06640c18fcd1e7e3d4c7e28bef0cd6090c1e28dac8307060c7288e371c56390c6548e488307060c78088b11df5087e1e48eb68377107c0b880c70966127473482db06d21f2c18c97e5043e1e941d487c1213a3b0426a81bb033201fc7e68eb721a63eca0ddd08701d603fa0b8d087276a1b9c0dd8170843f0ec449c8e2d05960f843e94095812a340c80d83c903e7035c0f8c3151a05025616d841f0bb613d42ee81f10e960d74b9b81f3012a532474c41f3a76a0d2c0b841f18bb6127420f82db0b56) (ReplayFast.packedGroup 6 0x3d1475e8f59271a19ac86091608013002400180770066099c38985b5002d00ce004874b000600140258349006501de004874b0006001402583490b5600ce614826706ba001c000c6a720de203c16d8765160628245ee8a0d1e0e3c14777815700020342004c04b05b600141c9800306920024012cba30eca2c0c5ac8c251c525252004c04b05b600141b4831904ce000c2d58297052200cc04b8025001100ce2d582db00661d948058f088067189c04a4025830216a436840178a0657646814005802e0094002853106ce57d4001848300960b6c5d1826700663b440038a87141228346128a99065500ce58a8e3f0066026200bc017004901c6bcf805f80ae2c5471f95f50066017a012c005004a57d41e980772292000c02582db00e2099c04c8ed122ce0a4c01885b5183d01c6001804b05b601c203bc00300960b6c2d58071af3e017e1338098804b012c16d8003000a015c0b0914900ae000c02582db2e062fcc1ad910f0a5e16d411495d92f7500160bb800300960b6c1338005052e009402f803100e216d41d88c29184a0dac003801d803a2a1a038c17702125764273405f8a620012029cfb921a63f52012c005002f000c02f40058726000c0258349002e0014377802500a60aac3e882f3052e30a445c8031133e307c8a8859d2955014e0128483000a45241b3800300960b6c1a487d10a4a276c3fb8c25229e1192018c46b0a06521a012c005002e47ec8a4835b06ce099c001804b05b616ac140823d052e0ec414891a30336584c04b914d211a33c40b1801f0a4206040db4005802e0f4c1ad804b05b614dc88782970522001200bc35b06ce099c001804b05b600941ea910f052e005c1148a991a05005e1ad82db221e45242d58281047a16542d497d50bfe18142fc8cf107da005c2338c1f030206dc41640258a5e000c0258f2905460a5431b801f8b52307a001c2730005006618e8fca8007000c01280c900960b6c00180a3004a07d4133801f006216b4afa83d3013210e421e84ff211e101420184070b7207bc6a8805306ba399487a961300322df49d484b9072d014e16d816b06d100c614b8024803f000c01281f50146012c16d829700ae00c420f852f2fa2007c35b826c806300941ed829700ae010c1498267000607d405880a300960b6c21d84d90b5a001c2dc80c10a4614bc0f289bf1cd229fcbe880310e9655640c1838f25b500c62c883bd035a00c2012c0030b6e00940388053087901c62d68002804b000c1ed8267004a14c402b85a10b5a14bc10f804b003e0a7c9cb8fe508ee01c2012c02503ee000a012c52f0146099c10f8e6907b6000c02582db074e0a442d6807f0e960d7404f910f05a20b4c07b8025021a1684363860503ce119ca6484b3014e02d403b841f1a0607c42548b0c80ef060c03b40b59e7e3f340ba8e4a80ef421c5828077105a10540db40a7833203fa04fce9329824ed4053839d297e0aec582407f874e421c1ed82db06d20e6418c90d91a062d2420f84b3013e029c84e80eb00fe3cfc055cc711f51029e20f9087276a07ac09440a3800604fc11c866f256e012c16d800304ce08e409f85b90cde03d4410905f052227fc051887f23461432051c5b905b6208409f91fb0472066c0b38baf04a60a440e3821f1e523c74931966b0a460b6c11c813f0336224c843882102ce47ec2d68177175e0a4412980ff276a04f40bf8d02813f3d046388faa81333e4404c8b14812f57d48438e2b1dde3c1c7828e971df209744cd401f956e3f52002c2db0dce59ac7948f1d000a266c3d288dd076243b49d64005813e1b9a001c00500960b6c00181b907b612946434013ab5e4f9406983cc8007001402582db0006004c04b85ab0766328c051801f148a0da42da859f0a4e0cd4867827103ba423c594401f80960b6c085851f08720d6cbea910f0bfe453c1388383003e064204bc01308720fbc64384d900060014133804b05b6028c085851f014e22d452293ed0a66025c13895af2322001cb7d827d01a60e1473b8cbb0772416c65f82251016176c651881f27ca085c1ae83cd0bae05446878941088e100c0e68b5c814f012c16d80a3000a042c28f80130872321c0ca836706b65f54887928f0bfe1814374914f1976137465f881f0449028e00989552bea000c002826700960b6c2998097157a2f5c60783d711c609744b68f431e620b947a24003800616ac0098c870b6a014e27f9225289601c2004c18f1c9d000e1c980050232012c16d83490762001c00188b5148a002415587b327da0dfc1788c8708725bec45d84d907de2524486920d00a6328c10b8e9b1a1e04ec1b496550806202c2eb8c3a80a71364b2384f502462d7488d8a8a8013001402582db000636dc1d8836b0522099c8468045190e255403c85331272412c293846b00120c641b4874b29fe556437683130c56028c92e80531d71028e7208fa11f463cdc7568f9d1ebe3e641e286d9020a084a004c9552bea061c00483d711ba43b48a28fb710463ac2004ce411f3e3e8479b8de3001101e6b2384f508c60e6a022c0450a6a041a001c04b05b60ec4002819506b6000c08590a1221e0dfc28f85ff0322453c2988439003f423c226400380960b6c0bb83b106d600141488267211a004c64395f5003e14cc49c904b0c5211ac0a180a300f218ac4e98ab90092)) (q (ReplayFast.packedGroup 6 0x146c009404d9f2238fc58a8f931f1e3e243ae89cd06aa239a01ec08f011209ec0a784390c960fbc21e84d92326001c95e95f50ef632dc13e905b007a0bac026805304f20a3403140538f4a3af41bc8052809b46441448278807b3e4458a8f93095a3aaa01ac00307bd002e0018005006a019c21e84d90872067c0038e3d02ee3dc47bf8f8104f657d47b98daf05ba520ca1896270bca034c47386a70d6a002c02683b71662215c0788085244500d600180671e2500567e680931f4606f47834005800600d43bf8533000600140338015006a001c043808904d21dfc148829700da28846f9803d00be289c4f3949910021b840348433290e32543bf874b082622240d8862b150a3efc92e8f9a80d31dfca4c96c5084e5cd40ef82ac80bf2c7c8c38e9e807b16b40028003006a1dfc033801529da1b6c39c8b4f052e0a446f9808903b24b7c1d88d0d0b520f9cadb85950f3a521a01ac015052e0014001806700da09a40449155000e526402285ab006a07dc1348a2f005500d603680670112011401a803c808b564c0698192807b019c04485ad007a16a42a7403d80ce022445a959309b213d427b812307e21024a25402b876210bc1a087f713b500561488297000a000c03383ad08960e8400a802b007a09a417f830b10ca001c2988629008a085415b8347093e28fc524874503bd0116185862904460bfc22583a1075a01141a3849f147e0cfc52487ef0b52084422f845d0bc2136491c8122808b16a40d5402b80065c64015800500060034180801507420a4414b844b075a019c2978269010e001c10a82b7093e28fc1a086db0e8a1c8c0f4402b80065c640028003001a0c0400a83a105220a5c22583ad00ce09a4003802b008a0cfc1be8340808b16a40b4402b8dde22d4033806d09b213d427b812300560cfc0a885950976132c22c811c806b14bc00640158112001600283a900060a4414b83ad0b564b7c00a8007006a45540148f4f0b8100d63d28e3d1f023d247548b790cd600bcb018f73083e00d429a852b0446011201ac9ed0fa200d200ac003000a0eb41d48291052e067c8df914304f63c4c21e843923261d7c25f80af04f1001600a82910006017c21c827b2326192c6d781f900d2000c00a8005052e017c13d843903aa0edc003843d05b627b4529806f09e21d7c1d389cb161a2c444e380b3159101be27f8b05097e512a034c003002a0a4402f827b087236bc325919303f2067a02fc0031be60052022cf7f1f022de4308841f009500a623d9592802b00541488297000a0b6c0018045087a10e426c827b000e36bc02f80690a660b6c21e84d900d20edc28d8223161e00a4ac9979716be44742e0402984460ee44aa95f51c7a3dfc7c08f491efa3aa40f08f731f060244335817d077e1d240148d9f24ba1e9c35388dd00de034c31794110ab101a613d824f0a3627b45298b0f01a601a4bcb8b5f2dce1d74145406984461bbcafa8e3d1efe3e047a48f7d1d5207847b98751012219ac33888232e561ac424d405f8006001414b8291008a09ec21c8daf002a207c16d819f237e47548a183b102ce3c644ed8763025e050c0344045802a001416d8003079e017c20f807116f2564cbcb84ed0c3e0112038c05f083e0f3c00a8003033e14d430f82230571017e00a800505b6000c7898007008a14d42958e6904462c3c025909f2b265e5c5af928d0561012e71e8f7f1efa3dd44588f7a808b27b4587822307aa12f41ed8394806b38f47bf8f7d1d523e0c72a8f74802b000c002829704f6173c16d8015087a10e4b2381c11b5e3d3ca1a90cf074e00d46db926900f100d64f68b050a4a00d200ac005052e000c00a8e8b0bca14bc29889ed280a0fac06b8c16802b14c4001800505b60a5c148827b002a13dc2e789ed160a14bc01ac22307d61a3c18f401589ee13d495e8a67237e475411e8a5f27c6005405783b11dc65402002c08f00065c6404780050616000c4f692bd060209ec14b8035087a10e48c98e5b0c962bfc46d8074806b14bc002403381a608ba00cce3d1eea32247b94009800e00d401540058006088c04782970522001417f94a5029a002447c90f915b2209c29889b2801309ec6d785310871001695e89ed161d000e13980030012001402582db00be005e2d685b92af22a1c5048a0d184a486c0034009800a07dc0028017000600242db81651605005e2d680048013001463d8003000a099c2d68297001214bc2db8044801316b409f85b7002d001600480050766000c02582db00e1001600480050006012c13382db06d20c6400c97031da216ac0038a87141228346128e29070d00667c88e3f162a192479a40098066002414b8005000601dc00c85b50a6201160188c1e80330014004803300ee1d2c14b804b05b604641c98003069230a413380450062255400c809505e20bdc15586ef2ab201fa04ac8bb12922d646128a99286d01fe16d83b1110a08642939005146d01163d9804480ef012c16d8a450a6616ac148881d06ba0954133874b00061de41a685270b5213440c081228067012c16d800506d20c641338297000600cc3d285ab05220ea486c92c51c963f2c7e68eb71ea62d6479f938d0c2200bc0fd888f01723caa019c00300960b6c00283690632099c004829707620a441b580770a6600ca03bc2db201500ce7e98e511faa) (ReplayFast.packedGroup 6 0x4e427800d001622d4002800309b2004c036842d00ce427cac880a1000e021c13480d321461a9c42c9127054e09f414f848f007a0d9405d9298807b02c4ac884a51a2602e4bca92af29be16ac0908b1080271364427800d001622d4001827b000e093c009959101a65b9c453894910c203c40a080b909ee59d4bca4013909e000c002800b001a09ec127800709b222d47b8801304be00f4058829300a627b402080ef01da3a14199403d909e0014005800304f6004c12f8ad9000e0a7c13e8e3d1d5200bc7bf8f810c22136401e83ef083e416c7b98e2507ae2374863812326f645742788f7724d2395a009c84f00063dfc7c08611000a002c006827b1b5e023c21c84a10086004c9a3816d050a11c2047c84f00060014005827b1b5e3aa401ecf71087214c401e400d801a023a025c04b011d00d601a808e82d324dc047404585b60112015c2db005500a616d8028804b0b6c01241658412023a02dc2db00b5008616d802081c30b6c070402785b6009a06dc0db011d058e11a808e82c328cc047415d85b60b0a0abc2db0621047e08f808e82ab0b6c2a7415386be023a0a8c2b7011d053e16d8286829b0b6c1ff414b868e023a0a3c65d011d050616d81b2827b0b5c047413b85b60c8209cc431011d04be401808e82530b14047412785b60a3a045c08b011d049616d8b62823b32e4047411785b6332a087c2db1931043616d824882133204047410794ba023a081c103011d041638c808e81ff5d4404740fdae1a023a07dd01d011d03de16d89da81eb0b6c5ba40ef85b636da076c2db1ce503aea90808e81cf21cc04740e585b655ea071ced7011d035e81a808e81ab4c4c04740d185b635ca065d4bb011d031e1ac808e817f0b6c89840bb85b628ba05cc2db0fcd02d6929808e816753c404740af85b632aa053c9f1011d0296609808e81470b6ca48409f85b6502a04dc7df011d0266a3f808e812f47fc047409585b64f6a049c2c1011d021615f808e80ff0af404740798602023a03bc2ff011d01c609c808e80df0c140474069829a023a02fc303011d0136185808e80771364ac68beb007602c406480ef1bf221844bc82b48077563426c8cb704fa01c489e85910466229c2d884f50b36048c486850a801b012c04082690006019c003800b000a003402689f11826509401d805d0fb2030c02f837b21722f6441d8a2880bf03547c9403b809609a400180050016001c033800d009a304ca1282b7196e0a3401d85ab17a20d04b1083030a6216d411194871142044c7de403b809609a400180050016001c033800d009a304ca128cb7051a27c436b803b294a47f4524830300d100ee002804b0006002c0038067001a013402f8003000a09a44f88cb70dae47f4435803a80bf3ef47df806f1dfd013645a806d009a00b4038827d196d01366dc8469001e026a006c04b04d2000c0058005084e0034026829320a2017c6099425294a02740618a4d060601a42d59021289d01a6091806900eb2c546a38f9280bf019c036800700be16ac2da8af6809b10b426c88b500ce01b40038cb704fa01342d5871f00e2304c38794250b6a0a3417040718f065632026c00700be0adc4f886d72896048c27b85330b8201a47c7400d809610b4afa82690006001c0058005001a0c340269621010e123c216806700da017c15f94250186048ca6f81252a8e01be0c2807080bf136445a958d2f3a2fac85192af2156048c4a384f7286e35da026c30d085a32dca3786d728960c342168081024613c427b8dcd047e353463e9425056e02342e08f8f1f3e3c0c75b81d10ce1012e01a800304f6002c002804b0526017c026843d0872053c8c9864b00de2b4c05280ad2896048c8ae817303d901be0a385b913da0c34642820706760de440f85f7289632fc58285a50d01017e001804b052600d413d800b000a017c21c814f2326192c037807500ee1c7c38782050c1901de001827b0872192c21e9193029e001403483031cb6457457f839a80eb3e447c7806100e31d74587406f84f6017c0a78293061a011ca788339038a1b5c52d944b047e591c091405f8a62017a034c2232e1a5c7202fc9ed2c42015c00383771456003c1ed8af6809700d4001827b0016001465b804b087a10e40a791930c96017ca9080c501820714186405f84c61364058800304f6093c00388b500be27b4020905100c2018c2d5871f0e1e055425784b509fd018eb8e81a12b69018671f81891f1d017e45a805394a6034c07880ed10b1012e00280032dc500d60018f7f1f02184471e827b001600147be803505263aa402581c7009a3dcc8c981e11a9619c477a808d15a501360a589368097000c002800b006a0a4c754827d1f023dc413d8007007a14c421e84391ee6464c0f084d907de192c4cd905b11ba048c863964722ba13c49bd823f1cb601847bb814d1a6900f64f68ef503a22b2201acf8104f632dc01a85b9019254844f68394806b3e047a4866b196e3df47b88e3d04f62de401a84391ee636bc131803d05ba5cac1bd87a52c8e40da01ecf7113da58841bb40359efe184449b8013883e14d4111852b0095002e01a800500061dec005817701124af4533827b087a10e4003814f09b20c642f283b72a52023c01e80b10526414402682eb00261e94972875f277212cc3538ac323a2290c0728fb88027)))) (q (q (ReplayFast.packedGroup 6 0x42ec9138f3b0a923e9a004c003047a0a5c14c8177000a067c07d80b500da002400780790027093477a8f5b065a078450d400f85be51540654009800a4cdc2fc86270195000e09a82750005001600482770009002600780230012004c002884f00aa00a4187826b021600841498157069d00860078023000a004c330884f0262002402a802904d6001c010909f061e042c32f8659053e049c05680ef289616dc05c4021861e0aac0d182831f023dc47b98f331f06008416e94810f5e570c069972b11ba238c35385eb0bde19ac85d896d054e1bfc9508a77114500a600280550012004c1da400f80760a4c00980050cc2002401180550056213c098801b061e003c049898102a203f40038029080200b401e92032e764cbc0ee809d0d5500f60208093000a197c330884f0186026ca2687c6805b22d405885ab0b525cec01680752de6018a01dc013000a1984004802300aa00ac427813100360c3c00780931302001c014829f051a03f436b944b02a21004034809b1d0a00b4b8885c103fa3e3a016cb0506f60182007c02d052600a40208013000a1984004802300aa00ac42781310036001c353830f0232193c20088b52f3a00ec0838ab9001e086410d94f900d62a14a26851880775634155891923e249cc6bb85ab17d500b600980050cc200240118055109e04c400d80070d4e563432f8659061e193c14f811101ae512c6fc971123e235da015c26b0009006e7b99791003500a600280550012004c1d240238026002400280232286067c0bb8131109e01540d1830f0216197c13580210052043492c89d08053004c18780050cc21db477680a30dd20e3c14480cd0f9e2984453822b024a5a7c516402185063dcc79982dd1379006e7b88f811f060e943d782dd135a17bc4174009800a01540168119000a004c3308131109e0a4414b800904d6001c010803b213e0cbc00d85ab0051006e00280130cc2427c1978007005a00a40fb80050026198484f826b01de0dd4015854b0b52006a014c5c1005100ee4aa81a305063e047b98f8303c23aa47a487491e660efc122882301d20244473804f056500860048007000a09ac01682970262213c0d1801302ee00ec01085ab075204cc330864f021a028c62a8a2c8043213c0028013052e002401686610042001c1488131034609ac0bb803b237e475432f86610c9e050c01e85e502ce2744556832f196a09e4024806b290e01942898fbd0946391a01ec0a3017e315465e81151459002642780050262004c330802d02320a4414b80f909f61234011800704d6197c45a8077007a002447c8a49149a0fa422b845d08be048c7198043031221e2021c351159100f64aa81a305063e047b98f8303c23aa47a48f5b00761d2479983bf0d9e32843829263104620e4335837311ba013ca0880ce80770a0c7b981e1137a3cca016c00500aa00ec00280130cc204c4327884f07d60a4414b8007077200b419e92bd213e02e4197816e8077001402a802300260b7c002865f091a13ec07c86610262193c42780d5021209ac0038047077200b40048093001b05440428aad05be530c006402d85063bd47c08f731e92072475440238a2a004e13a8004801b538c9c3400b80de01343bf40058016213c001920b0046213c00180670016004c13480870102001cb62877f03b201b4002800d061a37cc01640359f1e3bdc7c88b150bd23cd2016c6e1082600b4b64814f04320844110838f01a100b63708a7b19ca04ec8c3881d13c9008e005884f0006482c009884f000a000c1da830d04f6002c1d9800d0e9607644f680232a7e532c91e852f0872464c3d892451b5d008e4f68f711c7e3e4458a8057132e10e44738daf118e137a009c84f00061084005400d8016003442780030efe001404481af155e36bc8c68afd27ae1c5c105400d909e000c95e400b80460034009884f0006002c2dc8005005a427cac880430b5a5e542768f8b081a426417480af0dc2027c77f85b7029202541f08197017206fc85c402d80460034009884f0016000c025808104d200d401d802d0192040456e403b806a0034009884f009609a404380810046001c005800500060f1c42685b90b6e0a7c2c881ad01b632cca4c8db92425008e0068013000e213c001800b0b72001401e80b101920314060803b213e5644011879101a6010c02985912f2a06b406e4053847613d4307404384be020413d403b801a00f40608013000e213c001800b0b720014025806d04d25094052803a807b13640098007109e002c002829f04fa00d42c8803d2b22291cbca403d806a213c002829f001a004c0038003001616e40e3804b00da109c216826900764a34afa80a7014a1b5ca12944b011a00f475b86711f3d00f62db8112806b16b40064013909e000c5bc884f0006019c00983b71efa00147b88035001600342dc80070b6e213c27f81ad080603d421c90910a6a0b8a009c84f00063df4033800b001a16e400284f7002609ec09b89ed0255004e4278003001a001414f859b272e2684091400d909e003400580050006004c01e806d00ce5644003826900a6017427584ed008602e2029d591116a0a7c0aa827d227a229c43090a309da010e2d49794807b004c427800d001622d4001827b000e093c5bc959101a65b9c4538861007a02c407884eb242e02e201ed21702a9) (q (ReplayFast.packedGroup 6 0x4c005800100b2001c0048003000a0044327805504d6068c00b92c5065e00aa00bc6a70b22392c7cf8f3f184a013c5af8e8f28ad0046002800300120004009800b00b209ec00b801101d608fc00c92c501be1a0c126852d0035006602c800526f20f1a008c0170002000c13d824f000a0024003801300221a9c0058059053e00c413e82a51146229c45f894900324b1458985b5080240dc0818e7880332e8c2c88059203617646124017800a000400480030a81004e0058005000200240018b03184e004c09889ed009a088a009c00901f208fc0028003000e002c6138001160613ec14b859100b200c460f89ed009a088c327826b00321ffc0a5824d0039002e00080090006001400583b30022005c009402382621082009c0030016041400380050d4e00242c8800b076630a400180d900aa000402c8c2529120c3c88c8657028e00449688c1f023a04f44558cbb09321e7a008cf7100c22c0a005c0010012164402c80070006001414b82910022002cbd08b031c7a3aa47a489ed005e0244009864f026201540d18f73136a00b2009c74b04f61dfc6d785350025002e14b80010012164402c80070006001427d80f9047e2c0c4f6804d0016446432781310062307c00cc05900e201a42ce802d09b2489c25884550235004600480050022193c19784808023000400180050012001c1c98019160627b408c873d28260a4414b81d900b209ec96f877f04c214d400880310556503410c80f715e60ccc1a18c1f08ae222200cc73d00020024001800501b209ac0a58540802f005cb81401380b200c4bd08f731efe5ecc7ba4001800e0024001800500da09a40098001003200767148f7c80335e54ac8909f01a65264962815e8003004c0008269000a002413b8007000604e402c831902a227549628f3f20363ef428185010032022c25980aa80270004002800904d209dc9aa800307661dfc007920b061a008c14297030e7a10fcb64400184d20014004827700da01640038003052e0a44000848d0026146c6148c270d4e088c3778079003a323c7c0832d1d523d247bf8f7d1046498c3a8849a803b001402c8319025e49349628fa91e7e406c7de89fd18e100662818489023d004e000800f84ee0362000c291052e09a40368059000e00240018001001e3e041968ea91e92004c0e39262802700240028003000e01b4134839300020094007d09f29320112000c009000a043c14b826904ee4d5402c80030e96288400083a70b7205340c0800d2f42289c237877e801b09a4036832d053633dc79940018e960024002810f052e09a413b8059000e000c96f8c29001a5e84000400d80b21cf4a09948b00624b7c614880f0efe1bbc0368b03183e1674612918714ca0dc454e4009801a000c002800f0012207411e867f098e056c0ac91430fe62abc2294009801e001400386a7001a002401381770006334c527811900260ecc61497031c7e3e4c58a81810d1a520cb1389bd131e01240288f3511463e1c1358b011b5e22e432597710efe01ec377897c8027003c00183b7000e003400280090032004c96f40198726003c0068a4f0232000c1db914319a607640038009000a03dc1558011132a004e327804080231a9c3778aaf05ea093c45b9127131e2a1a007c00d0012000c002826904ee020c0079657002216ac11e85ad033a07643bf929d2e06045c0114011801e09dc134800d0012000c00292df00221decb818022802300140068011074e08042db95d8802300140048003001a001c13b92df185205dc7f4836b003a3092007c00d0012001402d400d800a002400685ab0b5a5c0c007826904ee000c008801300450046007808300fa00342d6823d0b5601b40028009004e000c14b82911fd20dac55c8013253a311400840138b5202a2008c24d1f020cb475488231e910036002800f04ee01b4004800300fa001c1348013002200a43bd97031da2309c3cb801908ea0032008c013000a001c3538ba3001e09a413b806d0012009c00182970522309c11186ef00323e047bf8f7d065a3d24821875100223e04335800513e600c475492630b92208a00cc24d184a526454383d90a11004e007800504ee000c01d400f807a04c40028009004e01540d18003228605dc00985e508a2003c126846b0031004e01e800504d601549c1813100060024009813f004e010c3b682570a7e050c0ae4043802604fc002803d0906001c327800900060106070802c807b001400180130077309c2998222805b1a9c9cf8c2480130514004402b849a006a014cf911ee23e3c010c75d184d003e11e94351ac900260048161000600241d280b7002609a40018009074a015400283450046003c96880b300b2000c002824d16f24de4006400f800600241d2801311de4a7403e800f061a1b84002823d044e106c05a8cf50512038c84b91a7179e0a7c3ec80c30041008e01a8f708043000c002824d0fba048a009c003033d003e001800902d1003600180051dea2e3c754400980060024211819f04ee0632004c00500060a4414b80f9091a002414c84fb033e09dc134800d00f214bc8c2806d02ee004a006c19f010605dc00282df1cd2088c00789f30c52008404b800c80430b7c98d824d1ef63bd49878f82801f067c041806d02ee096c1268319014a031cb9c835306361ffc462853d00e6) (ReplayFast.packedGroup 4 0x72c46f895d061a0aac00082691e6618cc8b285ad000a00042d580070012000c9688b0301662f742668a868023000c00683b500aa0c3400085ab00120014211824d01660214009826904be004456e81291909004e00285ab006a16b4968400d800a00042d58c29101e001c35383b90012000c14b8291053213ec07c88b5001a046402680770346004c7b98f7d006e3aa47a481e11f023e0c7ad80910f4e1b3c3388823224a462c3a780bc802701dc02686a70b56004c1268c27044609ac0a5833f0e4e1fbc10885e109b206d42d481228027013408c88b50b5630a440792e917f61c9c22d887523162d62006c29905220a5c00189f300263dcc7be8ef51e9207847c090190c32239c437800d13da38f4bb29626801b3e0480c88e710ae237487688e11d5201b4006829b0eae080a009c0050012000c2a08013000a093414c80010b5609dcafa801700f2005400cc181003d005e001826929320024002935500020b7c04994c280270a5c4f980f909f60a641c98005000216ac61485cf000e0024001874b0cfe004c7b98f7d03c242dc00689ec802722d440786a717f6003c4f68a55159600cc5784011a5a235c4581400b80ae001407985ab076a09348e985b700fe4b42000c00300160024002800101ca0072000c0030026000429881688003))) (q (q (ReplayFast.packedGroup 3 0x203c18780fd1f060aac5ee87a90e9e230ca58401380221004002800f049a004400680010b56000c009805500be23e400a92d1263e0fa200acf8f00423e42009c24d01fa4b447c78f950eb6309a007c011001a0004001881d0cfe056c007801302ca08ec0f180ff0fe62aba009c009116a108c0048003000219fc00284c7162e20740ad81470132004400685ab1852203c00386a707720c3c07392e902a6058c09e8727221206941078cbb038604b434384d90a8e1b040bd81fe8023003400183b500aa00447b98ef51efe00e42bd88e710de212c00989ed084a38f2009c0031dea3dc401c83b500aa3dfc2bd88e710de) (ReplayFast.packedGroup 2 0x15041e7806d007e002c196400f800a000c00380230262003c006c5350019003e0028003000e008c004800f00f215041e7806d04d2511c01f832d093e0932007c00702620014001818d001b088c6134007800e1a9c00085ab07720024001800d0022003c00984011efa3dc40028c2925a22c0c61385331ee2)) (q (ReplayFast.packedGroup 1 0x1400085ab000e009c00680e5001500360028007004e00042d58009000619fcbd0800b80323e02003c0050002002400180070262008c007800d000a) (ReplayFast.packedGroup 0 0x90006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42920 : (runProg 6 (evenMask 217) (s42920,get4 s42920 0) p42920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h32 h36 h56 h82 h84 h86 h88 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s42920 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3258 127),Z7604,(R u1 Z3 1)⟩,⟨(R u15 Z730 15),(R (R Z4469 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1791,(R (R Z5657 u32 32) u96 96),Z1791,Z1791⟩,⟨(R u113 Z2532 113),Z6667,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3462,(R Z7826 u108 108),(R u84 Z177 84)⟩,⟨(R Z1044 u22 22),(R (R (R Z4838 u32 32) u72 72) u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1945 u46 46),Z5807,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2744 113),Z6848,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3672,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1321,Z5001,Z1321,Z1321⟩,⟨(R (R Z2081 u72 72) u120 120),Z6094,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R Z2988 u42 42),(R (R Z7047 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z579,Z3845,Z579,Z579⟩,⟨Z1480,(R (R (R Z5420 u32 32) u87 87) u96 96),Z1480,Z1480⟩,⟨(R Z2318 u46 46),(R (R Z6222 u18 18) u82 82),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3122 u108 108),(R (R Z7236 u18 18) u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3317,Z7635,(R u65 Z26 65)⟩,⟨(R u79 Z751 79),(R (R Z4530 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1847,(R (R (R Z5711 u32 32) u36 36) u96 96),Z1847,Z1847⟩,⟨(R u113 Z2570 113),Z6721,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3538,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,(R (R Z4866 u36 36) u72 72),Z1141,Z1141⟩,⟨Z1963,Z5864,Z1963,Z1963⟩,⟨(R u63 (R u56 Z2808 56) 63),Z6899,(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨Z471,Z3716,Z471,Z471⟩,⟨Z1349,Z5023,Z1349,Z1349⟩,⟨Z2135,Z6139,Z2135,Z2135⟩,⟨(R u106 Z3010 106),Z7134,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z616 u108 108),Z3877,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u86 Z1531 86),(R (R Z5465 u36 36) u87 87),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u110 (R u106 Z2381 106) 110),Z6287,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3166 127),(R (R Z7254 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,Z7672,(R u65 Z66 65)⟩,⟨Z811,Z4602,Z811,Z811⟩,⟨Z1873,(R (R Z5738 u32 32) u96 96),Z1873,Z1873⟩,⟨(R u113 Z2624 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3578,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1265,(R Z4897 u72 72),Z1265,Z1265⟩,⟨Z2006,Z5983,Z2006,Z2006⟩,⟨(R u56 (R Z2883 u24 24) 56),Z6972,(R u56 (R Z2883 u24 24) 56),(R u56 (R Z2883 u24 24) 56)⟩⟩,⟨⟨Z499,Z3758,Z499,Z499⟩,⟨Z1389,(R (R (R Z5091 u32 32) u87 87) u96 96),Z1389,Z1389⟩,⟨Z2198,(R (R Z6170 u18 18) u82 82),Z2198,Z2198⟩,⟨(R u127 Z3057 127),(R (R Z7185 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4014 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5538 u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6547,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u110 Z3213 110),(R (R Z7276 u18 18) u82 82),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3397,(R Z7724 u108 108),(R u65 Z126 65)⟩,⟨(R u84 Z952 84),(R Z4749 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1918,(R Z5764 u36 36),Z1918,Z1918⟩,⟨(R u84 Z2693 84),(R Z6813 u108 108),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u79 Z344 79),Z3635,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1292,(R (R Z4968 u32 32) u96 96),Z1292,Z1292⟩,⟨(R u56 Z2038 56),Z6022,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2947 113),Z7014,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3799,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1434 84),(R (R Z5143 u32 32) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2238 u108 108),(R (R Z6199 u18 18) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,(R (R Z7218 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z703,(R (R Z4146 u32 32) u96 96),Z703,Z703⟩,⟨(R u106 Z1752 106),(R (R Z5600 u32 32) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2505 u108 108),(R Z6611 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3238 63),Z7352,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3263 127),Z7609,(R u1 Z7 1)⟩,⟨(R u15 Z735 15),(R (R (R Z4513 u32 32) u36 36) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1799,(R (R Z5662 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u113 Z2537 113),(R Z6679 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3467,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u86 Z1057 86),(R (R (R Z4850 u32 32) u72 72) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1951,Z5824,Z1951,Z1951⟩,⟨(R u56 Z2755 56),Z6866,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3682,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,(R (R Z5006 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2099,(R (R Z6104 u18 18) u82 82),Z2099,Z2099⟩,⟨(R u106 Z2994 106),(R (R Z7052 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z585,Z3858,Z585,Z585⟩,⟨Z1494,(R Z5430 u87 87),Z1494,Z1494⟩,⟨(R u110 Z2328 110),(R (R Z6226 u18 18) u82 82),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3127 63),(R (R Z7240 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,Z7640,(R u65 Z31 65)⟩,⟨(R u79 Z757 79),(R (R Z4538 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1854,(R (R (R Z5716 u32 32) u36 36) u96 96),Z1854,Z1854⟩,⟨(R Z2593 u82 82),Z6729,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u65 Z237 65),Z3543,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R Z4872 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 Z1967 110),(R (R Z5886 u18 18) u82 82),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u63 Z2826 63),(R (R Z6905 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3724,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1356,Z5032,Z1356,Z1356⟩,⟨(R u106 Z2170 106),Z6146,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3019 63),Z7155,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z620 15),Z3881,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u86 Z1535 86),(R Z5495 u87 87),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6459,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨Z3184,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z88,Z3357,Z7689,Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z4636,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1893,(R (R Z5743 u32 32) u96 96),Z1893,Z1893⟩,⟨(R u113 Z2635 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u86 Z293 86),Z3589,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1273,(R (R Z4910 u32 32) u96 96),Z1273,Z1273⟩,⟨Z2015,Z5992,Z2015,Z2015⟩,⟨(R u49 Z2914 49),Z6980,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3762,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1394,Z5106,Z1394,Z1394⟩,⟨Z2205,(R (R Z6182 u18 18) u82 82),Z2205,Z2205⟩,⟨Z3068,(R (R Z7190 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z676,(R (R Z4078 u32 32) u96 96),Z676,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5543 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6563,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 Z3217 110),(R (R Z7281 u18 18) u82 82),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3415,Z7741,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4767 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1923,(R Z5778 u36 36),Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z6818,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z364,Z3642,Z364,Z364⟩,⟨Z1300,Z4973,Z1300,Z1300⟩,⟨Z2045,(R (R Z6034 u18 18) u82 82),Z2045,Z2045⟩,⟨(R u113 Z2956 113),Z7021,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3816,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1443 u96 96),(R Z5149 u36 36),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2249,(R (R Z6204 u18 18) u82 82),Z2249,Z2249⟩,⟨Z3097,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3097,Z3097⟩⟩,⟨⟨Z708,Z4174,Z708,Z708⟩,⟨(R u106 Z1756 106),(R (R Z5606 u32 32) u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2512 49),Z6623,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3243 63),Z7423,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z3267 63),Z7615,(R u1 Z15 1)⟩,⟨(R u79 Z743 79),(R (R Z4517 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,Z5678,Z1809,Z1809⟩,⟨(R u49 Z2542 49),(R Z6686 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3505,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z4855 u32 32) u72 72) u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u110 Z1955 110),Z5834,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2778 u22 22),(R Z6876 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z449 65),Z3690,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1337,(R (R Z5011 u32 32) u96 96),Z1337,Z1337⟩,⟨(R Z2108 u42 42),Z6119,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3001 106),Z7107,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z594,Z3863,Z594,Z594⟩,⟨Z1499,(R (R (R (R Z5454 u32 32) u36 36) u87 87) u96 96),Z1499,Z1499⟩,⟨Z2339,(R (R Z6231 u18 18) u82 82),Z2339,Z2339⟩,⟨(R u63 Z3140 63),(R (R Z7245 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,Z7645,(R u1 Z37 1)⟩,⟨(R u15 Z762 15),(R (R Z4550 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1863,(R (R Z5721 u32 32) u96 96),Z1863,Z1863⟩,⟨(R u49 Z2597 49),Z6741,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z247,Z3559,Z247,Z247⟩,⟨Z1239,(R Z4879 u72 72),Z1239,Z1239⟩,⟨Z1973,Z5958,Z1973,Z1973⟩,⟨(R u56 Z2860 56),(R (R Z6909 u18 18) u82 82),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z488,Z3729,Z488,Z488⟩,⟨Z1366,Z5045,Z1366,Z1366⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z6151 u108 108),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u63 Z3031 63),(R (R Z7175 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z634 15),Z3885,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1549 u96 96),(R (R Z5510 u32 32) u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u110 Z2389 110),Z6483,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R Z3198 u46 46),(R (R Z7265 u18 18) u82 82),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3373,Z7705,(R u1 Z92 1)⟩,⟨Z934,(R Z4737 u72 72),Z934,Z934⟩,⟨Z1899,(R (R Z5752 u32 32) u96 96),Z1899,Z1899⟩,⟨(R u56 Z2652 56),(R (R Z6763 u18 18) u82 82),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u15 Z305 15),Z3595,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1282,Z4917,Z1282,Z1282⟩,⟨Z2025,Z6006,Z2025,Z2025⟩,⟨(R u49 Z2926 49),Z6990,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z512,Z3767,Z512,Z512⟩,⟨Z1410,Z5111,Z1410,Z1410⟩,⟨Z2214,(R (R Z6188 u18 18) u82 82),Z2214,Z2214⟩,⟨Z3079,(R (R Z7195 u18 18) u82 82),Z3079,Z3079⟩⟩,⟨⟨Z688,(R Z4082 u36 36),Z688,Z688⟩,⟨(R (R Z1733 u36 36) u42 42),Z5553,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R Z2475 u46 46),(R Z6583 u108 108),(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u110 Z3222 110),(R (R Z7290 u18 18) u82 82),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨Z152,Z3434,Z7752,Z152⟩,⟨(R u84 Z1006 84),(R (R Z4816 u36 36) u72 72),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1928,(R Z5788 u36 36),Z1928,Z1928⟩,⟨(R u49 Z2719 49),Z6827,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3649,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1309 u18 18),(R Z4981 u36 36),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2057,Z6070,Z2057,Z2057⟩,⟨Z2966,(R (R Z7038 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z556 79),Z3827,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,(R Z5155 u36 36),Z1464,Z1464⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z6208 u18 18) u82 82),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3108,(R (R Z7227 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u110 Z713 110),(R (R (R Z4328 u32 32) u87 87) u96 96),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1782,Z5621,Z1782,Z1782⟩,⟨(R u49 Z2522 49),(R Z6635 u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3250 127),(R Z7573 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3291 127),(R Z7624 u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),(R (R Z4521 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1814,Z5700,Z1814,Z1814⟩,⟨(R u49 Z2547 49),Z6713,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3521,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4860 u36 36) u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u110 Z1959 110),Z5856,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u86 Z2798 86),Z6889,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z459,Z3701,Z459,Z459⟩,⟨Z1341,(R Z5016 u36 36),Z1341,Z1341⟩,⟨(R u106 Z2115 106),Z6131,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3006,(R Z7123 u108 108),Z3006,Z3006⟩⟩,⟨⟨Z612,Z3873,Z612,Z612⟩,⟨Z1510,(R (R (R Z5459 u32 32) u87 87) u96 96),Z1510,Z1510⟩,⟨(R u110 Z2377 110),Z6263,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3162 127),(R (R Z7249 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3331,Z7665,(R u1 Z44 1)⟩,⟨(R u79 Z785 79),(R Z4582 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1868 u108 108),(R (R Z5727 u32 32) u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2610 49),(R (R Z6749 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z262,Z3566,Z262,Z262⟩,⟨Z1259,(R Z4890 u72 72),Z1259,Z1259⟩,⟨Z1990,(R (R Z5963 u18 18) u82 82),Z1990,Z1990⟩,⟨(R u56 Z2876 56),(R (R Z6914 u18 18) u82 82),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u106 Z495 106),Z3735,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1381,Z5052,Z1381,Z1381⟩,⟨Z2189,Z6163,Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R (R Z7179 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z3998 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5533 u32 32) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6510,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3208,(R (R Z7271 u18 18) u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,(R Z7713 u108 108),(R u65 Z115 65)⟩,⟨(R Z938 u20 20),(R Z4743 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1911,(R Z5757 u36 36),Z1911,Z1911⟩,⟨(R u84 Z2683 84),Z6809,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u15 Z317 15),Z3613,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1287,(R Z4960 u87 87),Z1287,Z1287⟩,⟨Z2030,(R Z6011 u108 108),Z2030,Z2030⟩,⟨(R u49 Z2932 49),(R Z6996 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3774,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1423,(R (R (R Z5138 u32 32) u36 36) u96 96),Z1423,Z1423⟩,⟨Z2231,(R (R Z6194 u18 18) u82 82),Z2231,Z2231⟩,⟨Z3086,(R (R Z7201 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R Z695 u46 46),Z4105,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1737 u42 42),Z5576,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2479,Z6600,Z2479,Z2479⟩,⟨(R u63 Z3233 63),Z7333,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3455,Z7801,(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1016 84),(R Z4822 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1936,Z5794,Z1936,Z1936⟩,⟨(R u113 Z2733 113),(R Z6834 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3665,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1315,(R (R Z4991 u32 32) u96 96),Z1315,Z1315⟩,⟨(R Z2077 u120 120),Z6080,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2978,(R (R Z7043 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z567,Z3831,Z567,Z567⟩,⟨Z1471,Z5178,Z1471,Z1471⟩,⟨Z2295,(R (R (R Z6214 u18 18) u82 82) u108 108),Z2295,Z2295⟩,⟨(R Z3118 u108 108),(R (R Z7231 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4379 u32 32) u96 96),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1786 u36 36),Z5643,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2527 113),Z6652,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),Z7598,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3259 127),Z7605,(R u1 Z4 1)⟩,⟨(R u15 Z731 15),(R (R Z4470 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1796,(R (R Z5658 u32 32) u96 96),Z1796,Z1796⟩,⟨(R u113 Z2533 113),Z6670,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3463,Z7831,(R u84 Z181 84)⟩,⟨(R Z1046 u22 22),(R Z4845 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1946 u46 46),Z5812,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2745 113),Z6857,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3675,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1324,(R (R (R Z5002 u32 32) u36 36) u96 96),Z1324,Z1324⟩,⟨(R (R Z2082 u72 72) u120 120),Z6095,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2989 u42 42),(R (R (R Z7048 u18 18) u82 82) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z580,Z3847,Z580,Z580⟩,⟨Z1490,(R (R Z5421 u36 36) u87 87),Z1490,Z1490⟩,⟨(R Z2319 u46 46),(R (R Z6223 u18 18) u82 82),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3123 u108 108),(R (R Z7237 u18 18) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3318,Z7636,(R u65 Z27 65)⟩,⟨(R u79 Z752 79),(R (R Z4532 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1848,(R (R (R Z5712 u32 32) u36 36) u96 96),Z1848,Z1848⟩,⟨(R u113 Z2572 113),Z6723,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3539,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,(R (R Z4867 u36 36) u72 72),Z1142,Z1142⟩,⟨(R u110 Z1964 110),Z5865,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u63 (R u56 Z2811 56) 63),(R (R Z6901 u18 18) u82 82),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨Z476,Z3719,Z476,Z476⟩,⟨Z1350,Z5024,Z1350,Z1350⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6140,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u106 Z3011 106),Z7135,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z617 u108 108),Z3878,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1532,(R (R Z5467 u36 36) u87 87),Z1532,Z1532⟩,⟨(R u110 Z2382 110),Z6424,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3175,(R (R Z7255 u18 18) u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,(R Z7679 u108 108),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4606,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1885,(R (R Z5739 u32 32) u96 96),Z1885,Z1885⟩,⟨(R u113 Z2632 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3579,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1267,(R Z4899 u72 72),Z1267,Z1267⟩,⟨Z2007,Z5984,Z2007,Z2007⟩,⟨(R u56 (R Z2884 u24 24) 56),Z6974,(R u56 (R Z2884 u24 24) 56),(R u56 (R Z2884 u24 24) 56)⟩⟩,⟨⟨(R u106 Z500 106),Z3759,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1390,(R (R Z5092 u36 36) u87 87),Z1390,Z1390⟩,⟨Z2199,(R (R Z6172 u18 18) u82 82),Z2199,Z2199⟩,⟨(R u127 Z3061 127),(R (R Z7186 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4018 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5540 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6549 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3214,(R (R Z7277 u18 18) u82 82),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3399,(R Z7726 u108 108),(R u65 Z127 65)⟩,⟨(R u84 Z953 84),(R (R (R Z4757 u32 32) u72 72) u96 96),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1919,(R Z5766 u36 36),Z1919,Z1919⟩,⟨(R Z2694 u120 120),Z6815,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3637,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1294,(R Z4969 u36 36),Z1294,Z1294⟩,⟨Z2039,Z6023,Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R Z7017 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3800,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 Z1435 84),(R (R Z5144 u32 32) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2240 u108 108),(R (R Z6200 u18 18) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3094,(R (R Z7219 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z4148 u32 32) u96 96),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u106 Z1753 106),(R (R Z5602 u32 32) u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2509 49),(R Z6612 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),(R Z7365 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3264,Z7611,(R u1 Z8 1)⟩,⟨(R u15 Z737 15),(R (R (R Z4514 u32 32) u36 36) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1800,(R Z5663 u36 36),Z1800,Z1800⟩,⟨(R u113 Z2538 113),(R Z6681 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3498,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u86 Z1058 86),(R (R (R Z4851 u32 32) u72 72) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u110 Z1952 110),Z5826,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u56 Z2756 56),Z6868,(R u56 Z2756 56),(R u56 Z2756 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3684,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,(R (R Z5007 u32 32) u96 96),Z1333,Z1333⟩,⟨(R Z2104 u42 42),Z6107,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2995,Z7058,Z2995,Z2995⟩⟩,⟨⟨Z588,Z3859,Z588,Z588⟩,⟨Z1495,(R (R (R Z5432 u32 32) u87 87) u96 96),Z1495,Z1495⟩,⟨(R u110 Z2329 110),(R (R Z6227 u18 18) u82 82),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3128 63),(R (R Z7241 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3322,Z7641,(R u65 Z34 65)⟩,⟨Z758,(R (R Z4540 u32 32) u96 96),Z758,Z758⟩,⟨Z1856,(R (R Z5717 u32 32) u96 96),Z1856,Z1856⟩,⟨Z2594,(R (R Z6731 u18 18) u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3553,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,(R Z4874 u72 72),Z1235,Z1235⟩,⟨(R u110 Z1968 110),(R (R Z5887 u18 18) u82 82),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u127 Z2846 127),(R (R Z6906 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z484 u42 42),Z3725,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1357,Z5034,Z1357,Z1357⟩,⟨(R u106 Z2171 106),Z6147,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3024 63),Z7157,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z621 15),Z3882,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1543 86),(R Z5497 u87 87),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6471,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3186,(R (R Z7262 u18 18) u82 82),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,Z7690,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4678,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1894,(R (R Z5745 u32 32) u96 96),Z1894,Z1894⟩,⟨(R u113 Z2636 113),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3591,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1274,(R Z4911 u36 36),Z1274,Z1274⟩,⟨Z2016,Z5995,Z2016,Z2016⟩,⟨(R u49 Z2917 49),Z6982,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u106 Z504 106),Z3763,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1397,Z5107,Z1397,Z1397⟩,⟨Z2210,(R (R Z6184 u18 18) u82 82),Z2210,Z2210⟩,⟨Z3071,(R (R Z7191 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z677,(R (R Z4079 u32 32) u96 96),Z677,Z677⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5545 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6571,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3219 110),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩⟩,⟨⟨⟨Z139,Z3417,(R Z7743 u108 108),Z139⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R (R Z4802 u32 32) u72 72) u87 87) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1924,(R Z5779 u36 36),Z1924,Z1924⟩,⟨(R u49 Z2707 49),Z6819,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z366,Z3644,Z366,Z366⟩,⟨Z1301,Z4975,Z1301,Z1301⟩,⟨(R u56 Z2046 56),(R (R Z6035 u18 18) u82 82),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2958 113),(R Z7029 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3817,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R Z5151 u36 36),Z1447,Z1447⟩,⟨Z2252,(R (R Z6205 u18 18) u82 82),Z2252,Z2252⟩,⟨Z3099,(R (R Z7224 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨Z709,(R (R (R Z4325 u32 32) u87 87) u96 96),Z709,Z709⟩,⟨(R u106 Z1758 106),(R (R Z5607 u32 32) u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2514 49),Z6628,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),Z7436,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 (R u56 Z3269 56) 63),Z7617,(R u1 Z18 1)⟩,⟨(R u79 Z744 79),(R (R Z4518 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1810,Z5683,Z1810,Z1810⟩,⟨(R u49 Z2543 49),Z6703,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3506,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z4857 u32 32) u72 72) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1956,Z5837,Z1956,Z1956⟩,⟨(R u86 Z2788 86),Z6882,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z450 65),Z3696,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1338 u82 82),(R Z5012 u36 36),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2110 106),Z6120,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3003 106),Z7111,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z602,Z3864,Z602,Z602⟩,⟨Z1500,(R (R (R Z5455 u32 32) u87 87) u96 96),Z1500,Z1500⟩,⟨Z2347,(R (R Z6232 u18 18) u82 82),Z2347,Z2347⟩,⟨(R u127 Z3151 127),(R (R Z7246 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3326,(R Z7647 u108 108),(R u1 Z39 1)⟩,⟨(R u15 Z763 15),(R (R Z4552 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1865 u108 108),(R (R Z5723 u32 32) u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2598 49),Z6742,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z249,Z3560,Z249,Z249⟩,⟨Z1241,(R Z4881 u72 72),Z1241,Z1241⟩,⟨Z1977,Z5959,Z1977,Z1977⟩,⟨(R u56 Z2865 56),(R (R Z6910 u18 18) u82 82),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u106 Z489 106),Z3730,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1369,Z5046,Z1369,Z1369⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z6152 u108 108),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u63 Z3035 63),(R (R Z7176 u18 18) u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z645 79),Z3886,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1553,Z5520,Z1553,Z1553⟩,⟨(R u110 Z2390 110),Z6487,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3199,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,Z7709,(R u1 Z102 1)⟩,⟨Z935,(R (R (R Z4740 u32 32) u72 72) u96 96),Z935,Z935⟩,⟨Z1900,(R Z5753 u36 36),Z1900,Z1900⟩,⟨(R u56 Z2658 56),(R Z6774 u108 108),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u15 Z308 15),Z3596,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1283,(R Z4952 u87 87),Z1283,Z1283⟩,⟨Z2027,Z6007,Z2027,Z2027⟩,⟨(R u49 Z2927 49),Z6991,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3769,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1418 u20 20),Z5114,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2215,(R (R Z6190 u18 18) u82 82),Z2215,Z2215⟩,⟨Z3080,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z692,(R Z4083 u36 36),Z692,Z692⟩,⟨(R (R Z1734 u36 36) u42 42),Z5555,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R Z2476 u46 46),(R Z6584 u108 108),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u110 Z3223 110),(R (R Z7291 u18 18) u82 82),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3437,(R Z7761 u108 108),(R Z163 u36 36)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4817 u72 72),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1930,Z5790,Z1930,Z1930⟩,⟨(R u113 Z2727 113),Z6829,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3651,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1310 u18 18),Z4982,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2058,Z6071,Z2058,Z2058⟩,⟨Z2969,(R (R Z7040 u18 18) u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z557 79),Z3828,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,Z5161,Z1465,Z1465⟩,⟨(R Z2265 u42 42),(R (R Z6210 u18 18) u82 82),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3110,(R (R Z7228 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨Z714,(R (R Z4330 u36 36) u87 87),Z714,Z714⟩,⟨Z1783,Z5623,Z1783,Z1783⟩,⟨(R u49 Z2524 49),(R Z6636 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3251 127),Z7587,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3293 127),(R Z7626 u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),(R (R Z4522 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,Z5703,Z1815,Z1815⟩,⟨(R u49 Z2549 49),(R (R Z6714 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z218,Z3524,Z218,Z218⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4862 u36 36) u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1960,Z5858,Z1960,Z1960⟩,⟨(R u86 Z2799 86),Z6891,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z460,Z3703,Z460,Z460⟩,⟨Z1343,(R Z5017 u36 36),Z1343,Z1343⟩,⟨(R u106 Z2116 106),Z6132,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3007 106),Z7127,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z613 u108 108),Z3874,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1519,(R (R (R Z5460 u32 32) u87 87) u96 96),Z1519,Z1519⟩,⟨(R u110 Z2378 110),Z6267,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3163 127),(R (R Z7250 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3335,(R Z7668 u108 108),(R u65 Z62 65)⟩,⟨(R u79 Z788 79),(R Z4583 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1869 u108 108),(R (R Z5728 u32 32) u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2621 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3569,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1260,(R Z4892 u72 72),Z1260,Z1260⟩,⟨Z2001,(R (R Z5964 u18 18) u82 82),Z2001,Z2001⟩,⟨(R u56 Z2880 56),(R (R Z6915 u18 18) u82 82),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z496,Z3738,Z496,Z496⟩,⟨Z1382,Z5053,Z1382,Z1382⟩,⟨Z2191,Z6164,Z2191,Z2191⟩,⟨(R u127 Z3050 127),(R (R Z7181 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4006 u32 32) u72 72) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5534 u32 32) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u110 Z2398 110),Z6522,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u110 Z3209 110),(R (R Z7272 u18 18) u82 82),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,Z7715,(R u65 Z116 65)⟩,⟨(R Z940 u20 20),(R Z4745 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1912,(R Z5759 u36 36),Z1912,Z1912⟩,⟨Z2687,Z6810,Z2687,Z2687⟩⟩,⟨⟨(R u15 Z318 15),Z3620,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1288,(R Z4962 u87 87),Z1288,Z1288⟩,⟨Z2032,(R Z6012 u108 108),Z2032,Z2032⟩,⟨(R u113 Z2940 113),Z6999,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3793,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u84 Z1428 84),(R (R Z5139 u32 32) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2235,(R (R Z6195 u18 18) u82 82),Z2235,Z2235⟩,⟨Z3087,(R (R Z7215 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R Z696 u46 46),Z4106,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u106 Z1749 106),(R (R Z5587 u32 32) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u110 Z2494 110),Z6603,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u63 Z3234 63),Z7341,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3456,(R Z7810 u108 108),(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R (R Z4827 u32 32) u72 72) u96 96),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1937,Z5802,Z1937,Z1937⟩,⟨(R u113 Z2738 113),Z6838,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3666,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1317,Z4993,Z1317,Z1317⟩,⟨(R Z2078 u72 72),(R Z6081 u108 108),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨Z2980,(R (R Z7044 u18 18) u82 82),Z2980,Z2980⟩⟩,⟨⟨Z573,Z3832,Z573,Z573⟩,⟨Z1473,Z5179,Z1473,Z1473⟩,⟨Z2313,(R (R (R Z6215 u18 18) u82 82) u108 108),Z2313,Z2313⟩,⟨Z3119,(R (R Z7232 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨Z718,(R (R Z4426 u32 32) u96 96),Z718,Z718⟩,⟨(R Z1787 u36 36),(R (R (R Z5653 u32 32) u36 36) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2529 113),(R Z6655 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3255 127),Z7599,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3260 127),Z7606,(R u1 Z5 1)⟩,⟨(R u15 Z732 15),(R (R Z4471 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1797,(R (R Z5659 u32 32) u96 96),Z1797,Z1797⟩,⟨(R u113 Z2534 113),Z6672,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z182,Z3464,(R Z7847 u108 108),Z182⟩,⟨(R Z1048 u22 22),(R Z4848 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1948 u46 46),Z5813,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2750,Z6861,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z426 1),Z3677,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1326,(R (R Z5003 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2083,(R (R Z6102 u18 18) u82 82),Z2083,Z2083⟩,⟨(R Z2990 u42 42),(R (R Z7050 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z581,Z3848,Z581,Z581⟩,⟨Z1491,(R Z5422 u87 87),Z1491,Z1491⟩,⟨(R u110 Z2326 110),(R (R Z6224 u18 18) u82 82),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3124,(R (R Z7238 u18 18) u82 82),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3319,Z7637,(R u65 Z28 65)⟩,⟨(R u79 Z753 79),(R (R Z4534 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1850,(R (R (R Z5713 u32 32) u36 36) u96 96),Z1850,Z1850⟩,⟨(R u113 Z2573 113),Z6725,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3540,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),(R Z4868 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u110 Z1965 110),Z5871,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u63 (R u56 Z2814 56) 63),(R (R Z6902 u18 18) u82 82),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3721,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1351,Z5025,Z1351,Z1351⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6143,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3013,Z7150,Z3013,Z3013⟩⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,⟨Z1533,(R (R Z5471 u36 36) u87 87),Z1533,Z1533⟩,⟨(R u110 Z2383 110),Z6428,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3177,(R (R Z7256 u18 18) u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3353,(R Z7680 u108 108),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4618,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1886,(R (R Z5741 u32 32) u96 96),Z1886,Z1886⟩,⟨(R u113 Z2633 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3581,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1268,(R Z4900 u72 72),Z1268,Z1268⟩,⟨Z2009,Z5986,Z2009,Z2009⟩,⟨(R u56 (R Z2885 u24 24) 56),Z6975,(R u56 (R Z2885 u24 24) 56),(R u56 (R Z2885 u24 24) 56)⟩⟩,⟨⟨(R u106 Z501 106),Z3760,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1392,(R (R Z5104 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2203,(R (R Z6174 u18 18) u82 82),Z2203,Z2203⟩,⟨(R u127 Z3062 127),(R (R Z7187 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z669,(R Z4034 u72 72),Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5541 u32 32) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6551 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u110 Z3215 110),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3412,Z7731,(R u65 Z128 65)⟩,⟨(R Z969 u87 87),(R (R Z4758 u36 36) u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1920,(R Z5775 u36 36),Z1920,Z1920⟩,⟨Z2700,Z6816,Z2700,Z2700⟩⟩,⟨⟨Z354,Z3639,Z354,Z354⟩,⟨Z1295,Z4970,Z1295,Z1295⟩,⟨(R u56 Z2040 56),Z6026,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u113 Z2953 113),Z7019,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3810,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1436,(R (R Z5146 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2241,(R (R Z6202 u18 18) u82 82),Z2241,Z2241⟩,⟨Z3095,(R (R Z7220 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u110 Z706 110),Z4154,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1754,(R (R Z5603 u32 32) u96 96),Z1754,Z1754⟩,⟨(R u49 Z2510 49),Z6619,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),(R Z7389 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3265 63),Z7612,(R u1 Z9 1)⟩,⟨(R u15 Z741 15),(R (R (R Z4515 u32 32) u36 36) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1801,(R Z5670 u36 36),Z1801,Z1801⟩,⟨(R u113 Z2540 113),(R Z6683 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z194,Z3500,Z194,Z194⟩,⟨(R u86 Z1059 86),(R (R (R Z4853 u32 32) u72 72) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1953,Z5828,Z1953,Z1953⟩,⟨(R u56 Z2764 56),Z6872,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3686,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1335 u82 82),(R (R Z5008 u32 32) u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2105 u42 42),Z6108,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z2997 106),Z7096,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z590,Z3860,Z590,Z590⟩,⟨Z1496,(R (R (R Z5443 u32 32) u87 87) u96 96),Z1496,Z1496⟩,⟨(R u110 Z2330 110),(R (R Z6228 u18 18) u82 82),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3136 63),(R (R Z7242 u18 18) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨Z35,Z3323,Z7642,Z35⟩,⟨(R u15 Z759 15),(R (R Z4546 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1857,(R (R Z5719 u32 32) u96 96),Z1857,Z1857⟩,⟨(R u49 Z2595 49),Z6737,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3555,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1236,(R Z4875 u72 72),Z1236,Z1236⟩,⟨Z1969,Z5930,Z1969,Z1969⟩,⟨(R u127 Z2849 127),(R (R Z6907 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z485 u42 42),Z3726,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1361,Z5035,Z1361,Z1361⟩,⟨(R u106 Z2172 106),Z6148,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3025 63),(R Z7165 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z622 15),Z3883,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1544 86),(R Z5504 u87 87),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6474 u108 108),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3188,(R (R Z7263 u18 18) u82 82),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3370,Z7695,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4694,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1896,(R (R Z5748 u32 32) u96 96),Z1896,Z1896⟩,⟨Z2645,(R (R Z6761 u18 18) u82 82),Z2645,Z2645⟩⟩,⟨⟨Z300,Z3593,Z300,Z300⟩,⟨Z1277,Z4912,Z1277,Z1277⟩,⟨Z2022,Z5999,Z2022,Z2022⟩,⟨(R u49 Z2920 49),Z6985,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z505 106),Z3764,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1398,Z5109,Z1398,Z1398⟩,⟨Z2211,(R (R Z6186 u18 18) u82 82),Z2211,Z2211⟩,⟨Z3073,(R (R Z7192 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨Z679,(R (R Z4080 u32 32) u96 96),Z679,Z679⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5547 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6576,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u110 Z3220 110),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨Z141,Z3418,Z7746,Z141⟩,⟨(R u84 Z1004 84),(R (R Z4809 u72 72) u87 87),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1925,(R Z5784 u36 36),Z1925,Z1925⟩,⟨(R u49 Z2713 49),Z6821,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z375,Z3645,Z375,Z375⟩,⟨Z1304,Z4978,Z1304,Z1304⟩,⟨(R u56 Z2050 56),(R (R Z6036 u18 18) u82 82),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2961,Z7035,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z551 79),Z3823,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,(R Z5152 u36 36),Z1452,Z1452⟩,⟨Z2261,(R (R Z6206 u18 18) u82 82),Z2261,Z2261⟩,⟨Z3101,(R (R Z7225 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u110 Z710 110),(R (R (R Z4326 u32 32) u87 87) u96 96),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1761,(R Z5608 u36 36),Z1761,Z1761⟩,⟨(R u49 Z2515 49),Z6631,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),Z7445,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3270 63),(R Z7618 u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z745 79),(R (R Z4519 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1812,Z5694,Z1812,Z1812⟩,⟨(R u49 Z2544 49),Z6706,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3517,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z4858 u32 32) u72 72) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1957,Z5853,Z1957,Z1957⟩,⟨(R u86 Z2789 86),Z6883,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u65 Z452 65),Z3697,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1339 u82 82),(R Z5013 u36 36),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u106 Z2112 106),Z6123,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3004,(R Z7113 u108 108),Z3004,Z3004⟩⟩,⟨⟨Z603,Z3866,Z603,Z603⟩,⟨Z1506,(R (R (R Z5456 u32 32) u87 87) u96 96),Z1506,Z1506⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6249,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3152 127),(R (R Z7247 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3327,Z7650,(R u1 Z40 1)⟩,⟨(R u15 Z765 15),(R Z4553 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1866 u108 108),(R (R Z5724 u32 32) u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2608 49),Z6746,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z251,Z3561,Z251,Z251⟩,⟨Z1245,(R Z4882 u72 72),Z1245,Z1245⟩,⟨Z1978,Z5960,Z1978,Z1978⟩,⟨(R u56 Z2870 56),(R (R Z6911 u18 18) u82 82),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z491,Z3732,Z491,Z491⟩,⟨Z1370,Z5047,Z1370,Z1370⟩,⟨(R u106 Z2182 106),Z6158,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3037 63),(R (R Z7177 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z3931 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5521 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6490,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R Z3200 u46 46),(R (R Z7269 u18 18) u82 82),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3378,Z7710,(R u1 Z104 1)⟩,⟨Z936,(R (R Z4741 u36 36) u72 72),Z936,Z936⟩,⟨Z1901,(R Z5755 u36 36),Z1901,Z1901⟩,⟨(R (R Z2671 u20 20) u36 36),Z6780,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3598,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1285,(R (R (R Z4955 u32 32) u87 87) u96 96),Z1285,Z1285⟩,⟨Z2028,Z6008,Z2028,Z2028⟩,⟨(R u49 Z2929 49),Z6993,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3771,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1419 u20 20) u32 32),(R (R Z5116 u32 32) u96 96),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2229,(R (R Z6191 u18 18) u82 82),Z2229,Z2229⟩,⟨Z3083,(R (R Z7199 u18 18) u82 82),Z3083,Z3083⟩⟩,⟨⟨(R Z693 u46 46),Z4086,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1735 u36 36),Z5562,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2477 u46 46),Z6591,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3225,(R (R Z7292 u18 18) u82 82),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3451,(R Z7788 u108 108),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4818 u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1931,Z5791,Z1931,Z1931⟩,⟨(R u113 Z2731 113),Z6830,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3661,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1313 u18 18),Z4985,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2061,Z6076,Z2061,Z2061⟩,⟨Z2972,(R (R Z7041 u18 18) u82 82),Z2972,Z2972⟩⟩,⟨⟨Z562,Z3829,Z562,Z562⟩,⟨Z1467,Z5163,Z1467,Z1467⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z6211 u18 18) u82 82),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3112,(R (R Z7229 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4377 u32 32) u96 96),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1784,Z5628,Z1784,Z1784⟩,⟨(R u113 Z2525 113),Z6647,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),Z7591,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3296 127),Z7633,(R u65 Z24 65)⟩,⟨(R u79 Z749 79),(R (R Z4523 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,Z5704,Z1817,Z1817⟩,⟨(R u113 Z2568 113),Z6718,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3525,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1122 86),(R (R Z4863 u36 36) u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u110 Z1961 110),Z5859,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R Z2800 u120 120),Z6893,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z465,Z3704,Z465,Z465⟩,⟨Z1344,(R Z5019 u36 36),Z1344,Z1344⟩,⟨(R u106 Z2119 106),Z6135,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z3008 106),Z7129,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z614 u108 108),Z3875,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1522 u22 22) u32 32),(R (R (R Z5462 u32 32) u87 87) u96 96),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u110 (R u106 Z2379 106) 110),Z6271,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3164 127),(R (R Z7251 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,Z7670,(R u65 Z63 65)⟩,⟨(R u79 Z791 79),Z4590,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1870 u108 108),(R (R Z5730 u32 32) u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2622 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3572,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1262,(R Z4893 u72 72),Z1262,Z1262⟩,⟨Z2002,Z5967,Z2002,Z2002⟩,⟨(R u56 (R Z2881 u24 24) 56),(R (R Z6916 u18 18) u82 82),(R u56 (R Z2881 u24 24) 56),(R u56 (R Z2881 u24 24) 56)⟩⟩,⟨⟨Z497,Z3739,Z497,Z497⟩,⟨Z1383,Z5056,Z1383,Z1383⟩,⟨Z2192,Z6166,Z2192,Z2192⟩,⟨(R u127 Z3051 127),(R (R Z7182 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4008 u32 32) u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5536 u32 32) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2401,Z6539,Z2401,Z2401⟩,⟨Z3210,(R (R (R Z7273 u18 18) u82 82) u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3394,Z7716,(R u65 Z117 65)⟩,⟨(R Z941 u20 20),(R Z4746 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1913,(R Z5760 u36 36),Z1913,Z1913⟩,⟨(R u84 Z2688 84),Z6811,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u15 Z320 15),Z3632,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1289,(R Z4964 u87 87),Z1289,Z1289⟩,⟨(R u56 Z2033 56),Z6018,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u113 Z2943 113),Z7009,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z529 15),Z3794,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u84 Z1429 84),(R (R Z5140 u32 32) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2236 u108 108),(R (R Z6196 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3091,(R (R Z7216 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R Z697 u46 46),Z4107,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1750,(R (R (R Z5598 u32 32) u36 36) u96 96),Z1750,Z1750⟩,⟨(R u110 Z2495 110),Z6604,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u63 Z3235 63),Z7347,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3458,(R Z7824 u108 108),(R u84 Z175 84)⟩,⟨Z1023,(R Z4834 u72 72),Z1023,Z1023⟩,⟨Z1940,Z5803,Z1940,Z1940⟩,⟨(R u113 Z2739 113),Z6840,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3668,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1318,Z4998,Z1318,Z1318⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z6084 u108 108),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨Z2983,(R (R Z7045 u18 18) u82 82),Z2983,Z2983⟩⟩,⟨⟨Z574,Z3842,Z574,Z574⟩,⟨Z1478,Z5183,Z1478,Z1478⟩,⟨(R Z2316 u46 46),(R (R (R Z6216 u18 18) u82 82) u108 108),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3120 u108 108),(R (R (R Z7233 u18 18) u82 82) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4428 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1788 u36 36),(R (R Z5654 u32 32) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2530 113),(R Z6656 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),(R Z7600 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3261 127),(R Z7607 u108 108),(R u1 Z6 1)⟩,⟨(R u15 Z734 15),(R (R Z4472 u32 32) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1798,(R (R Z5661 u32 32) u96 96),Z1798,Z1798⟩,⟨(R u113 Z2536 113),(R Z6678 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3465,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1049,(R (R (R (R Z4849 u32 32) u36 36) u72 72) u96 96),Z1049,Z1049⟩,⟨(R Z1950 u46 46),Z5816,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2753,(R Z6864 u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z434 65),Z3680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R (R Z5004 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2095,(R (R Z6103 u18 18) u82 82),Z2095,Z2095⟩,⟨(R Z2991 u42 42),(R (R Z7051 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z582,Z3854,Z582,Z582⟩,⟨Z1492,(R Z5427 u87 87),Z1492,Z1492⟩,⟨(R u110 Z2327 110),(R (R Z6225 u18 18) u82 82),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3125 63),(R (R Z7239 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3320,(R Z7638 u108 108),(R u65 Z29 65)⟩,⟨(R u79 Z754 79),(R (R Z4536 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1851,(R (R (R Z5715 u32 32) u36 36) u96 96),Z1851,Z1851⟩,⟨(R u113 Z2575 113),(R Z6726 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3542,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R Z4870 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1966,Z5874,Z1966,Z1966⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z6904 u18 18) u82 82),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3722,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1355,Z5027,Z1355,Z1355⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6144,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3018,(R Z7153 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z619 15),Z3880,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u86 Z1534 86),(R Z5486 u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u110 Z2384 110),Z6450,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3182,(R (R Z7258 u18 18) u82 82),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3355,(R Z7681 u108 108),(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4634,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1892,(R (R Z5742 u32 32) u96 96),Z1892,Z1892⟩,⟨(R u113 Z2634 113),(R (R Z6757 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3587,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1271,(R Z4903 u72 72),Z1271,Z1271⟩,⟨Z2010,Z5991,Z2010,Z2010⟩,⟨Z2912,(R Z6977 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z502,Z3761,Z502,Z502⟩,⟨Z1393,(R Z5105 u36 36),Z1393,Z1393⟩,⟨Z2204,(R (R Z6176 u18 18) u82 82),Z2204,Z2204⟩,⟨(R u127 Z3063 127),(R (R Z7189 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z671,(R (R Z4077 u32 32) u96 96),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5542 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6559,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3216,(R (R Z7280 u18 18) u82 82),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3413,(R Z7736 u108 108),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4764 u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1922,(R Z5777 u36 36),Z1922,Z1922⟩,⟨(R u49 Z2705 49),Z6817,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z360,Z3641,Z360,Z360⟩,⟨Z1298,Z4971,Z1298,Z1298⟩,⟨(R u56 Z2044 56),Z6031,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2955 113),Z7020,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3813,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 Z1440 84),(R (R Z5147 u32 32) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2248,(R (R Z6203 u18 18) u82 82),Z2248,Z2248⟩,⟨Z3096,(R (R Z7221 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u110 Z707 110),Z4173,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u106 Z1755 106),(R (R Z5604 u32 32) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2511 49),Z6622,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),Z7416,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 (R u56 Z3266 56) 63),(R Z7613 u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R (R (R Z4516 u32 32) u36 36) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z5676,Z1808,Z1808⟩,⟨Z2541,(R Z6684 u108 108),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z199 1),Z3501,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1075 u87 87),(R (R (R Z4854 u32 32) u72 72) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1954,Z5833,Z1954,Z1954⟩,⟨(R u56 Z2767 56),Z6873,(R u56 Z2767 56),(R u56 Z2767 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3688,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1336 u82 82),(R (R Z5010 u32 32) u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R Z2107 u42 42),Z6112,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2998,Z7097,Z2998,Z2998⟩⟩,⟨⟨Z593,Z3861,Z593,Z593⟩,⟨Z1497,(R (R Z5444 u36 36) u87 87),Z1497,Z1497⟩,⟨(R u110 Z2331 110),(R (R Z6230 u18 18) u82 82),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3137 63),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3324,Z7644,(R u1 Z36 1)⟩,⟨(R u15 Z760 15),(R (R Z4548 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1860,(R (R Z5720 u32 32) u96 96),Z1860,Z1860⟩,⟨(R u49 Z2596 49),Z6738,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z244,Z3557,Z244,Z244⟩,⟨Z1238,(R Z4877 u72 72),Z1238,Z1238⟩,⟨(R u110 Z1970 110),(R Z5934 u108 108),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6908 u18 18) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z486,Z3727,Z486,Z486⟩,⟨Z1364,Z5043,Z1364,Z1364⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z6150 u108 108),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u63 Z3030 63),(R (R Z7173 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z630 15),Z3884,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1546 86),Z5509,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u110 Z2388 110),Z6482,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3195,(R (R Z7264 u18 18) u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3372,Z7696,(R u1 Z91 1)⟩,⟨Z917,Z4714,Z917,Z917⟩,⟨Z1897,(R (R Z5749 u32 32) u96 96),Z1897,Z1897⟩,⟨Z2647,(R (R Z6762 u18 18) u82 82),Z2647,Z2647⟩⟩,⟨⟨(R u15 Z302 15),Z3594,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1280,Z4916,Z1280,Z1280⟩,⟨Z2024,Z6003,Z2024,Z2024⟩,⟨(R u49 Z2921 49),Z6989,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z506,Z3765,Z506,Z506⟩,⟨Z1404,Z5110,Z1404,Z1404⟩,⟨Z2212,(R (R Z6187 u18 18) u82 82),Z2212,Z2212⟩,⟨Z3074,(R (R Z7194 u18 18) u82 82),Z3074,Z3074⟩⟩,⟨⟨Z682,(R Z4081 u36 36),Z682,Z682⟩,⟨Z1712,(R Z5550 u36 36),Z1712,Z1712⟩,⟨Z2454,Z6579,Z2454,Z2454⟩,⟨Z3221,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z146,Z3420,(R Z7749 u108 108),Z146⟩,⟨(R u84 Z1005 84),(R (R (R Z4815 u32 32) u72 72) u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1927,(R Z5785 u36 36),Z1927,Z1927⟩,⟨(R u49 Z2717 49),Z6822,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3647,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1307,(R (R Z4980 u32 32) u96 96),Z1307,Z1307⟩,⟨(R Z2052 u36 36),Z6063,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2965,(R (R Z7037 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z555 79),Z3826,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1455,(R Z5153 u36 36),Z1455,Z1455⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z6207 u18 18) u82 82),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3106,(R (R Z7226 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u110 Z712 110),(R (R (R Z4327 u32 32) u87 87) u96 96),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1765,(R Z5611 u36 36),Z1765,Z1765⟩,⟨(R u49 Z2518 49),Z6632,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z7567,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 (R u56 Z3272 56) 63),Z7620,(R u65 Z20 65)⟩,⟨(R u79 Z746 79),(R (R Z4520 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1813,Z5697,Z1813,Z1813⟩,⟨(R u49 Z2546 49),Z6712,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3519,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4859 u36 36) u72 72),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u110 Z1958 110),Z5855,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u86 Z2797 86),(R (R Z6884 u18 18) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z455,Z3699,Z455,Z455⟩,⟨(R Z1340 u82 82),(R Z5015 u36 36),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u106 Z2113 106),Z6126,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3005 106),Z7118,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z605,Z3868,Z605,Z605⟩,⟨Z1507,(R (R (R Z5458 u32 32) u87 87) u96 96),Z1507,Z1507⟩,⟨(R u110 Z2376 110),Z6255,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u127 Z3154 127),(R (R Z7248 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,Z7660,(R u1 Z42 1)⟩,⟨(R u15 Z767 15),(R Z4574 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1867,(R (R Z5726 u32 32) u96 96),Z1867,Z1867⟩,⟨(R u49 Z2609 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z258,Z3563,Z258,Z258⟩,⟨Z1254,(R Z4889 u72 72),Z1254,Z1254⟩,⟨Z1989,(R (R Z5962 u18 18) u82 82),Z1989,Z1989⟩,⟨(R u56 Z2871 56),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u106 Z492 106),Z3733,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1371,Z5049,Z1371,Z1371⟩,⟨(R (R u106 Z2186 106) u108 108),Z6159,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z7178 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z3974 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5532 u32 32) u36 36) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u110 (R u106 Z2392 106) 110),Z6498,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R Z3201 u46 46),(R (R Z7270 u18 18) u82 82),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨Z113,Z3380,Z7711,Z113⟩,⟨Z937,(R Z4742 u72 72),Z937,Z937⟩,⟨Z1907,(R Z5756 u36 36),Z1907,Z1907⟩,⟨(R u84 Z2682 84),Z6784,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u15 Z315 15),Z3604,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1286,(R (R Z4956 u36 36) u87 87),Z1286,Z1286⟩,⟨Z2029,(R Z6010 u108 108),Z2029,Z2029⟩,⟨(R u49 Z2930 49),Z6994,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3773,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z1422 84),(R (R Z5127 u32 32) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2230,(R (R Z6192 u18 18) u82 82),Z2230,Z2230⟩,⟨Z3085,(R (R Z7200 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R Z694 u46 46),Z4088,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5573,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2478 u46 46),Z6595,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3232 63),Z7332,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3452,(R Z7798 u108 108),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4820 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1934,Z5792,Z1934,Z1934⟩,⟨(R u113 Z2732 113),Z6833,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z406,Z3663,Z406,Z406⟩,⟨(R Z1314 u18 18),Z4989,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2067,Z6079,Z2067,Z2067⟩,⟨Z2976,(R (R Z7042 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨Z565,Z3830,Z565,Z565⟩,⟨Z1470,Z5168,Z1470,Z1470⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R Z6212 u18 18) u82 82),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3115,(R (R Z7230 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z4378 u32 32) u96 96),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1785,Z5639,Z1785,Z1785⟩,⟨(R u113 Z2526 113),Z6648,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),Z7597,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3316 u96 96) u120 120),Z7634,(R u65 Z25 65)⟩,⟨(R u79 Z750 79),(R (R Z4524 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1845,(R (R (R Z5708 u32 32) u36 36) u96 96),Z1845,Z1845⟩,⟨(R u113 Z2569 113),Z6719,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3536,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4864 u36 36) u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z1962,Z5862,Z1962,Z1962⟩,⟨Z2806,(R Z6896 u108 108),Z2806,Z2806⟩⟩,⟨⟨Z470,Z3706,Z470,Z470⟩,⟨Z1345,Z5021,Z1345,Z1345⟩,⟨Z2121,Z6136,Z2121,Z2121⟩,⟨Z3009,Z7131,Z3009,Z3009⟩⟩,⟨⟨(R Z615 u108 108),Z3876,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1525 u22 22),(R (R (R Z5463 u32 32) u87 87) u96 96),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6283,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3165 127),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3342,Z7671,(R u65 Z65 65)⟩,⟨(R (R Z810 u72 72) u96 96),Z4597,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1871,(R (R Z5731 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u113 Z2623 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3575,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1264,(R Z4894 u72 72),Z1264,Z1264⟩,⟨Z2004,Z5978,Z2004,Z2004⟩,⟨(R u56 (R Z2882 u24 24) 56),Z6971,(R u56 (R Z2882 u24 24) 56),(R u56 (R Z2882 u24 24) 56)⟩⟩,⟨⟨(R u106 Z498 106),Z3756,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1388,(R Z5088 u87 87),Z1388,Z1388⟩,⟨Z2193,Z6168,Z2193,Z2193⟩,⟨(R u127 Z3056 127),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4010 u36 36) u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5537 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6543,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u110 Z3211 110),(R (R Z7275 u18 18) u82 82),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,Z7717,(R u65 Z118 65)⟩,⟨(R u84 Z951 84),(R Z4747 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1917,(R Z5762 u36 36),Z1917,Z1917⟩,⟨(R u84 Z2689 84),Z6812,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u79 Z341 79),Z3633,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1291,Z4966,Z1291,Z1291⟩,⟨Z2034,Z6019,Z2034,Z2034⟩,⟨(R u113 Z2946 113),(R Z7011 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3797,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1430,(R (R Z5142 u32 32) u96 96),Z1430,Z1430⟩,⟨(R Z2237 u108 108),(R (R Z6198 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3092,(R (R Z7217 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨Z702,Z4113,Z702,Z702⟩,⟨Z1751,(R (R Z5599 u32 32) u96 96),Z1751,Z1751⟩,⟨Z2500,Z6607,Z2500,Z2500⟩,⟨(R u63 Z3237 63),(R Z7348 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z176,Z3460,(R Z7825 u108 108),Z176⟩,⟨Z1038,(R Z4837 u72 72),Z1038,Z1038⟩,⟨Z1943,Z5805,Z1943,Z1943⟩,⟨(R u113 Z2743 113),Z6846,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3670,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1320,Z5000,Z1320,Z1320⟩,⟨(R (R Z2080 u72 72) u120 120),Z6091,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R Z2986 u42 42),(R (R Z7046 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z576,Z3843,Z576,Z576⟩,⟨Z1479,(R Z5419 u87 87),Z1479,Z1479⟩,⟨(R Z2317 u46 46),(R (R Z6221 u18 18) u82 82),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R Z3121 u108 108),(R (R Z7235 u18 18) u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z728 15),Z4454,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1789 u36 36),(R (R Z5655 u32 32) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2531 113),Z6663,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),Z7602,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42920 ok42920)
