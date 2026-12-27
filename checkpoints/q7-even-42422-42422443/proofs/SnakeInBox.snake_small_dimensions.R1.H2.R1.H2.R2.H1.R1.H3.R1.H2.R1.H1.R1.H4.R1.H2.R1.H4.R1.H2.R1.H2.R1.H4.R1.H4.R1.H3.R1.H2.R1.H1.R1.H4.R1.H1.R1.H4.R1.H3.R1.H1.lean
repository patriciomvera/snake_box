import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s29829 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 92363272028184) (lf 29140078370853) (lf 29140078370853)) (node (lf 1908933) (lf 1080983764853276758) (lf 1908933) (lf 1908933)) (node (lf 1958095) (lf 93469628776486) (lf 1958095) (lf 1958095))) (node (node (lf 5033385995) (lf 107212047671312) (lf 5033385995) (lf 5033385995)) (node (lf 11611234443) (lf 8855256896282189807644) (lf 11611234443) (lf 11611234443)) (node (lf 16443400341) (lf 1004423674189283364) (lf 16443400341) (lf 16443400341)) (node (lf 135805928259766) (lf 108864805060676) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1204243) (lf 1080971125167358006) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 819749694476828716) (lf 133603213631667) (lf 133603213631667)) (node (lf 876647) (lf 1099000919389798492) (lf 876647) (lf 876647)) (lf 1153058960071049438)) (node (node (lf 14698111115) (lf 7600815242275805528080) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136281) (lf 138550679928886) (lf 66524279136281) (lf 66524279136281)) (node (lf 13282196226605860044840) (lf 8117504218126684389388) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3309863))) (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 98960341893144) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695823) (lf 122607492284424) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837160) (lf 8707691958588081111082) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887652990688889487364) (lf 107212048367632) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3020201997) (lf 85769960816668) (lf 3020201997) (lf 3020201997)) (node (lf 12618104422856248672278) (lf 1004413779524010034) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 120960238452816) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 786467) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864357) (lf 11543429164) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990819) (lf 990883183660941320) (lf 1990819) (lf 1990819)) (lf 3219847)) (node (node (lf 121506572181645) (lf 6862999522521609830416) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 13825065024) (lf 1531963) (lf 1531963)) (node (lf 7449960491) (lf 115458653700116) (lf 7449960491) (lf 7449960491)) (lf 3326259))) (node (node (node (lf 10000375941) (lf 3260781) (lf 10000375941) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 8053587992) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 1004403881369075724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 120958225186866) (lf 16443662515) (lf 16443662515))) (node (node (lf 774704907479523460) (lf 878300893853155356) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040386703) (lf 810740298346299432) (lf 16040386703) (lf 16040386703)) (node (lf 120410684874907) (lf 14966898758) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227553884) (lf 8117504250012521594950) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537312389) (lf 119859854442586) (lf 10537312389) (lf 10537312389)) (node (lf 1098979476296319140) (lf 1135001672419835948) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15638241477) (lf 15838576648) (lf 15638241477) (lf 15638241477)) (lf 3326221)) (node (node (lf 1319063) (lf 79171280175120) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 1135026961187029056) (lf 1597507) (lf 1597507)) (node (lf 68727060930605) (lf 9002776810074652622884) (lf 68727060930605) (lf 68727060930605)) (lf 3440961))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 7046766601) (lf 131949449314328) (lf 7046766601) (lf 7046766601)) (node (lf 50033618214931) (lf 1004413777510744084) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549875) (lf 7305793459875714990136) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973581) (lf 107213658783784) (lf 1140973581) (lf 1140973581)) (node (lf 1369129474045837328) (lf 11274993704) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 138553297944732) (lf 1004423676336767044) (lf 138553297944732) (lf 138553297944732)) (lf 1056887)) (node (node (lf 10330428900450345598996) (lf 79172890460176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 135801968418983) (lf 1080962874132398132) (lf 135801968418983) (lf 135801968418983)) (node (lf 15638257831) (lf 7674611223571009454092) (lf 15638257831) (lf 15638257831)) (lf 3522845)) (node (node (lf 4362346521) (lf 1134986279256850448) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 983126) (lf 1630279) (lf 1630279)) (node (lf 1080994218402152620) (lf 134151425392676) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3162443)))) (node (node (node (node (lf 90119) (lf 3539287) (lf 90119) (lf 90119)) (node (lf 88255274414891845003001860) (lf 92367030124568) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 50033081278475) (lf 1080983765390327898) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722695761) (lf 7674674288259443916838) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476770955) (lf 878287698908119056) (lf 11476770955) (lf 11476770955)) (node (lf 129204227498123) (lf 981870486714056732) (lf 129204227498123) (lf 129204227498123)) (node (lf 2007237) (lf 1004413778718703654) (lf 2007237) (lf 2007237)) (node (lf 13872528070710259515448) (lf 120959433146436) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3422740499) (lf 1597504) (lf 3422740499) (lf 3422740499)) (node (lf 8929061901273753084066) (lf 819749696624312364) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 106994141370981130044981282) (lf 828739301008310280) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658067553)) (node (node (lf 51129237069837) (lf 756683910288834576) (lf 51129237069837) (lf 51129237069837)) (node (lf 31339638497305) (lf 1080963973644025910) (lf 31339638497305) (lf 31339638497305)) (node (lf 15638257833) (lf 7453223277486374420500) (lf 15638257833) (lf 15638257833)) (lf 3326251))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192706764834) (lf 98964099989528) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 44535523106831) (lf 122608700391432) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011597586640) (lf 120957688315946) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 86321394720907) (lf 107213926793240) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068532857727317475340) (lf 774711499179786280) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51133398278171) (lf 12348547128) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315707) (lf 129756465823826) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944596496403) (lf 16107462768) (lf 15944596496403) (lf 15944596496403)) (node (lf 11363716797751741530148) (lf 11543707692) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 7315726437) (lf 990889780730806280) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 990879889489084556) (lf 8855247882485865283600) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11585104751532957843482) (lf 16107044928) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040960235) (lf 134150351650836) (lf 16040960235) (lf 16040960235)) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 786456) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843434513) (lf 1004418175020449804) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 8117450195821876772914) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 85766403784732) (lf 5301723143) (lf 5301723143)) (node (lf 15973269646) (lf 8855256902879259574312) (lf 15973269646) (lf 15973269646)) (node (lf 9224371956933029609626) (lf 14764728412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105067180253)) (node (node (lf 1677910023) (lf 13087211616) (lf 1677910023) (lf 1677910023)) (node (lf 1499191) (lf 819754096281436212) (lf 1499191) (lf 1499191)) (node (lf 15906676901) (lf 1044949469739221000) (lf 15906676901) (lf 15906676901)) (lf 3277077)) (node (node (lf 1269903) (lf 113259361976336) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 131949449314368) (lf 680003) (lf 680003)) (node (lf 13429788193594314407980) (lf 7674674287159932289060) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 3219847) (lf 13745036271623) (lf 13745036271623)) (node (lf 128105521160359) (lf 756690503600504860) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470512453668770955282) (lf 1004393987374891044) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104664461493) (lf 8560181064089500958776) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44531361882121) (lf 927848737165393964) (lf 44531361882121) (lf 44531361882121)) (node (lf 11216124835160998084624) (lf 11275272232) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 778327) (lf 1004417079401119814) (lf 778327) (lf 778327)) (lf 974959)) (node (node (lf 1269787) (lf 6715317483540607893520) (lf 1269787) (lf 1269787)) (node (lf 1107986675685179542) (lf 12214337590) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16577781927) (lf 7674674273965792755724) (lf 16577781927) (lf 16577781927)) (lf 3490079)) (node (node (lf 6510092321) (lf 774704900767711256) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 14630715482) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1957999) (lf 8117450188125295378468) (lf 1957999) (lf 1957999)) (lf 3457359)))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 94562295316504) (lf 125905692598437) (lf 125905692598437)) (node (lf 12175328519691862294538) (lf 122605479125012) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584161873) (lf 114360350015526) (lf 7584161873) (lf 7584161873))) (node (node (lf 13624369291) (lf 79169334018064) (lf 13624369291) (lf 13624369291)) (node (lf 8633913990596238000266) (lf 1134992876326354972) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832672917) (lf 11409285162) (lf 14832672917) (lf 14832672917)) (node (lf 2056315) (lf 115462009143366) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 13087014976) (lf 5570453523) (lf 5570453523)) (node (lf 1482805) (lf 11543248940) (lf 1482805) (lf 1482805)) (node (lf 1876163) (lf 738671705165299720) (lf 1876163) (lf 1876163)) (lf 8658034753)) (node (node (lf 51129237020685) (lf 774698305040252944) (lf 51129237020685) (lf 51129237020685)) (node (lf 66524816023593) (lf 12482773050) (lf 66524816023593) (lf 66524816023593)) (node (lf 16175145129) (lf 7231889370199221420052) (lf 16175145129) (lf 16175145129)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 11342766215) (lf 1080963973643681816) (lf 11342766215) (lf 11342766215)) (node (lf 100949364644900102929465414) (lf 122609640030216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679219) (lf 7748515309948968140842) (lf 7852679219) (lf 7852679219))) (node (node (lf 95117487743109) (lf 286744) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 8855211866882985787432) (lf 130303739076749) (lf 130303739076749)) (node (lf 67626072694811) (lf 1004413779926663224) (lf 67626072694811) (lf 67626072694811)) (node (lf 9298289549712696230074) (lf 129757942218856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83417800140907063963435012) (lf 1597560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973740181) (lf 94564443144236) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852630117) (lf 936849882931986440) (lf 7852630117) (lf 7852630117)) (lf 3211529)) (node (node (lf 270351) (lf 819734303461523472) (lf 270351) (lf 270351)) (node (lf 137451504287914) (lf 113256140750912) (lf 137451504287914) (lf 137451504287914)) (node (lf 16040943819) (lf 6789149506826970382372) (lf 16040943819) (lf 16040943819)) (lf 3359035))) (node (node (node (lf 1543577607) (lf 3178869) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241161) (lf 113257751363608) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513271053890756624) (lf 1004393986301149204) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 68727597867123) (lf 107764488110136) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 981891931620196380) (lf 13892722831) (lf 13892722831)) (node (lf 7583670313) (lf 11274813480) (lf 7583670313) (lf 7583670313)) (node (lf 53332555816989) (lf 15838576735) (lf 53332555816989) (lf 53332555816989)) (lf 139104664527069)) (node (node (lf 5838921751) (lf 702640708586242064) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 1080962874132135988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003074085041038983332) (lf 6051198665889813790732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424537)) (node (node (lf 1826959) (lf 131951059927056) (lf 1826959) (lf 1826959)) (node (lf 1728707) (lf 119860592590926) (lf 1728707) (lf 1728707)) (node (lf 132507057873069) (lf 107763145932836) (lf 132507057873069) (lf 132507057873069)) (lf 3260741))) (node (node (node (lf 9740061028098481635332) (lf 3506557) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127554691580068) (lf 6715389547731715719196) (lf 127554691580068) (lf 127554691580068)) (node (lf 1089990970752647314) (lf 11006369828) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 7748569360841078079544) (lf 2023543) (lf 2023543))) (node (node (lf 82209907356971112272592904) (lf 13087703092) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 92487031319405306755432466) (lf 1080956277062631464) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555735073) (lf 1004418179181199434) (lf 53332555735073) (lf 53332555735073)) (lf 2105583)) (node (node (lf 85232590957988797898440714) (lf 702640713149677584) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 31339772813353) (lf 1080963973643763766) (lf 31339772813353) (lf 31339772813353)) (node (lf 66528037642343) (lf 108861046964236) (lf 66528037642343) (lf 66528037642343)) (lf 3227941)) (node (node (lf 319523) (lf 85768349646872) (lf 319523) (lf 319523)) (node (lf 14027382981) (lf 16912449632) (lf 14027382981) (lf 14027382981)) (node (lf 16175194347) (lf 7748524313849688014884) (lf 16175194347) (lf 16175194347)) (lf 3211601)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 1080958476085461016) (lf 99517413499013) (lf 99517413499013)) (node (lf 981897982089117834) (lf 122609640030271) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303419347177) (lf 134151559610406) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15944059559947) (lf 927831143100301328) (lf 15944059559947) (lf 15944059559947)) (node (lf 7315234859) (lf 10469769244) (lf 7315234859) (lf 7315234859)) (node (lf 65426781003847) (lf 1099000916034355242) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 134153707094086) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 13087211584) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 1080958476085624876) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892547) (lf 990882084149297160) (lf 1892547) (lf 1892547)) (lf 17249050865)) (node (node (lf 86322065875085) (lf 774698307187736592) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416630964) (lf 131953878499386) (lf 12416630964) (lf 12416630964)) (node (lf 8255283307) (lf 107762072190996) (lf 8255283307) (lf 8255283307)) (lf 3162419))) (node (node (node (lf 4630618117) (lf 3391851) (lf 4630618117) (lf 4630618117)) (node (lf 12282290311) (lf 102262634922008) (lf 12282290311) (lf 12282290311)) (node (lf 8781650092566125297862) (lf 1004384090159480844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7718199347) (lf 108863597101106) (lf 7718199347) (lf 7718199347))) (node (node (lf 702640716170477700) (lf 13087014936) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129753983254668) (lf 6862999535715749363752) (lf 129753983254668) (lf 129753983254668)) (node (lf 138003542139091) (lf 1099000916973879352) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558109) (lf 8117504248913009967172) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 99516339626131) (lf 1080977171206242382) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025317) (lf 94566053838892) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852564517) (lf 13153894408) (lf 7852564517) (lf 7852564517)) (lf 3178765)) (node (node (lf 188431) (lf 837748701971038224) (lf 188431) (lf 188431)) (node (lf 532543) (lf 131948912230464) (lf 532543) (lf 532543)) (node (lf 9224444023324234301610) (lf 93469494558756) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522875))) (node (node (node (lf 2617434119) (lf 3309941) (lf 2617434119) (lf 2617434119)) (node (lf 31338833158153) (lf 1135026961187029016) (lf 31338833158153) (lf 31338833158153)) (node (lf 16174948497) (lf 9932890132) (lf 16174948497) (lf 16174948497)) (node (lf 66528306044981) (lf 120958627840056) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13892706439) (lf 774711505823563816) (lf 13892706439) (lf 13892706439)) (node (lf 4362412049) (lf 1080956277062369320) (lf 4362412049) (lf 4362412049)) (node (lf 16980353243) (lf 909834881834975295) (lf 16980353243) (lf 16980353243)) (lf 1153060609606910172)) (node (node (lf 13745439023113) (lf 819734300642705424) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 12080382004) (lf 101717107957911) (lf 101717107957911)) (node (lf 6912794663) (lf 7674584201973245181964) (lf 6912794663) (lf 6912794663)) (lf 3375389)) (node (node (lf 2214830097) (lf 927820696129224720) (lf 2214830097) (lf 2214830097)) (node (lf 1459221259480481796) (lf 138552290541646) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091565) (lf 115459727441956) (lf 139104396091565) (lf 139104396091565)) (lf 3211591))) (node (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 10994520700901422022666) (lf 774704905868115996) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1728661) (lf 1004411579561197604) (lf 1728661) (lf 1728661)) (node (lf 7986798647) (lf 9002947957855609290808) (lf 7986798647) (lf 7986798647))) (node (node (lf 936836693155233932) (lf 1135014320561684532) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 102816485367955) (lf 98967589650476) (lf 102816485367955) (lf 102816485367955)) (node (lf 106390194929471084095471648) (lf 1004423677142073424) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 2056415)) (node (node (lf 14698127515) (lf 6641584550441164013584) (lf 14698127515) (lf 14698127515)) (node (lf 35737953558553) (lf 12214517814) (lf 35737953558553) (lf 35737953558553)) (node (lf 13282196226605860044900) (lf 120955675049996) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162407)) (node (node (lf 1368227) (lf 774711497837576216) (lf 1368227) (lf 1368227)) (node (lf 15638077639) (lf 113256140816462) (lf 15638077639) (lf 15638077639)) (node (lf 16040943823) (lf 9002947946860493013028) (lf 16040943823) (lf 16040943823)) (lf 3162451))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 88253503491431971867082756) (lf 11274616856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1908945) (lf 131948912312406) (lf 1908945) (lf 1908945)) (node (lf 1974385) (lf 101166210285606) (lf 1974385) (lf 1974385))) (node (node (lf 5033517067) (lf 107212852977692) (lf 5033517067) (lf 5033517067)) (node (lf 15772000427) (lf 102265050841116) (lf 15772000427) (lf 15772000427)) (node (lf 1810629) (lf 1062972118612672548) (lf 1810629) (lf 1810629)) (node (lf 66528440393833) (lf 111063828348996) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1812111379) (lf 107214598504502) (lf 1812111379) (lf 1812111379)) (node (lf 133602945163411) (lf 100067101294636) (lf 133602945163411) (lf 133602945163411)) (node (lf 942183) (lf 1099008066416705644) (lf 942183) (lf 942183)) (lf 2105473)) (node (node (lf 14698373275) (lf 756683908007133200) (lf 14698373275) (lf 14698373275)) (node (lf 35737953542185) (lf 100062001283126) (lf 35737953542185) (lf 35737953542185)) (node (lf 13282196226605860028456) (lf 6272631656766815633428) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3326247))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 12080021528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535523139655) (lf 122607894986760) (lf 44535523139655) (lf 44535523139655)) (node (lf 1085498367919587536) (lf 107763548586026) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9887652997286160605194) (lf 107212852920344) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7315234853) (lf 1080949680529866780) (lf 7315234853) (lf 7315234853)) (node (lf 12618104422856248573974) (lf 1004417078058942514) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 127557308317776) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 1335392) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864341) (lf 119858310889516) (lf 64325255864341) (lf 64325255864341)) (node (lf 1597603) (lf 11408850952) (lf 1597603) (lf 1597603)) (lf 3227907)) (node (node (lf 720662262378037388) (lf 810727102059282448) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11584834533905444192282) (lf 704576) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8255266891) (lf 120956211920916) (lf 8255266891) (lf 8255266891)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3342701) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 13825064984) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 14966423564) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 127555295051826) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 878301993364799516) (lf 1171471) (lf 1171471)) (node (lf 11409866894) (lf 8855247895680004816936) (lf 11409866894) (lf 11409866894)) (node (lf 9224371956933029675210) (lf 14966931530) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025498824900700) (lf 9003002008747719229510) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12147990677) (lf 119859854639194) (lf 12147990677) (lf 12147990677)) (node (lf 1098979476296319124) (lf 819754092523339828) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15638241445) (lf 16375513096) (lf 15638241445) (lf 15638241445)) (lf 3457297)) (node (node (lf 1319055) (lf 1080943082922835984) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 131948912312384) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 97867541135396) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473729))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999369) (lf 138546787581976) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470512453668972421186) (lf 1004417076045676564) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104664576181) (lf 7674728341350577111096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973577) (lf 1080971124227833896) (lf 1140973577) (lf 1140973577)) (node (lf 1369155863667114024) (lf 119858042454056) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1826911) (lf 1062972120760156228) (lf 1826911) (lf 1826911)) (lf 1007735)) (node (node (lf 10330428896601853558792) (lf 1134986279256260624) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 828762948696850582) (lf 837769590544482358) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16040911047) (lf 97865930522636) (lf 16040911047) (lf 16040911047)) (lf 3359007)) (node (node (lf 6509830169) (lf 1080943083460100112) (lf 6509830169) (lf 6509830169)) (node (lf 56630687948871) (lf 16912449622) (lf 56630687948871) (lf 56630687948871)) (node (lf 1135039063399415980) (lf 7305793448880598712356) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3293515)))) (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 88255274414894044026257412) (lf 1134999473395925016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 58829979607051) (lf 131949449314400) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584194665) (lf 8560118003799113007142) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624254603) (lf 774698305241579536) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 85768349941788) (lf 12550758539) (lf 12550758539)) (node (lf 1613973) (lf 1004418176765280294) (lf 1613973) (lf 1613973)) (node (lf 13872496543863466164280) (lf 127556503011396) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570224147) (lf 113262784528448) (lf 5570224147) (lf 5570224147)) (node (lf 8929043885775664726162) (lf 8855256905078282829868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1892581) (lf 9395339272) (lf 1892581) (lf 1892581)) (lf 8658067521)) (node (node (lf 18143888187405) (lf 9297915697060171284496) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524279119913) (lf 100063611977782) (lf 66524279119913) (lf 66524279119913)) (node (lf 16175145189) (lf 7674584206371291693076) (lf 16175145189) (lf 16175145189)) (lf 3440941))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 10847144904496058220550) (lf 837769590141796376) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 61028197556295) (lf 122608834625544) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 127554758180906) (lf 1990771) (lf 1990771))) (node (node (lf 95117487743115) (lf 107214463729688) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 94569274638376) (lf 95119232770189) (lf 95119232770189)) (node (lf 67626206978123) (lf 12348809272) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 127558113624156) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944596496389) (lf 16107044931) (lf 15944596496389) (lf 15944596496389)) (node (lf 11363716797751741530132) (lf 138550008840236) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 7852597349) (lf 12348489736) (lf 7852597349) (lf 7852597349)) (lf 3326211)) (node (node (lf 990878240020267148) (lf 9297969740255699828752) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 102816351084699) (lf 983104) (lf 102816351084699) (lf 102816351084699)) (node (lf 16846266603) (lf 7453367392674450538516) (lf 16846266603) (lf 16846266603)) (lf 3424567))) (node (node (node (lf 882795696851353733) (lf 3457393) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3825541159) (lf 16107044888) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192721) (lf 1062972117002059788) (lf 62128917192721) (lf 62128917192721)) (node (lf 16309182643) (lf 8117459203021131530290) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 13087506460) (lf 9731956875) (lf 9731956875)) (node (lf 130853293572238) (lf 819747499211669544) (lf 130853293572238) (lf 130853293572238)) (node (lf 9224371956382669815962) (lf 14967079004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224719085)) (node (node (lf 3691192343) (lf 138551552344160) (lf 3691192343) (lf 3691192343)) (node (lf 31339772796967) (lf 102266661453876) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443547845) (lf 1062963868517138440) (lf 16443547845) (lf 16443547845)) (lf 3293461)) (node (node (lf 1826971) (lf 9664380944) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 1135039055815114816) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590572) (lf 8117396144929766834212) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178821))) (node (node (node (lf 13745036271621) (lf 3375485) (lf 13745036271621) (lf 13745036271621)) (node (lf 128105521160357) (lf 92369446043676) (lf 128105521160357) (lf 128105521160357)) (node (lf 16309248211) (lf 1004396186398179364) (lf 16309248211) (lf 16309248211)) (node (lf 16980549813) (lf 8707755016679445807160) (lf 16980549813) (lf 16980549813))) (node (node (lf 44532435656717) (lf 94568939520044) (lf 44532435656717) (lf 44532435656717)) (node (lf 1466419) (lf 138549740404776) (lf 1466419) (lf 1466419)) (node (lf 778319) (lf 1004418178912763974) (lf 778319) (lf 778319)) (lf 115457138689183988937637950)) (node (node (lf 3959660571) (lf 6862891436130552741904) (lf 3959660571) (lf 3959660571)) (node (lf 1107986125593821334) (lf 927841584031465526) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15503777959) (lf 8560117989505461846028) (lf 15503777959) (lf 15503777959)) (lf 3522847)) (node (node (lf 10805813393) (lf 85766202163224) (lf 10805813393) (lf 10805813393)) (node (lf 15503843527) (lf 138553095848026) (lf 15503843527) (lf 15503843527)) (node (lf 7584211023) (lf 8560172045895129923620) (lf 7584211023) (lf 7584211023)) (lf 3490127)))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 1138821) (lf 1138821)) (node (lf 99517145063557) (lf 11543085080) (lf 99517145063557) (lf 99517145063557)) (node (lf 129207314800843) (lf 122606552866852) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991999184976) (lf 120957419880486) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624500363) (lf 107212047908880) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 113260167282716) (lf 1417261) (lf 1417261)) (node (lf 16443482261) (lf 14966669354) (lf 16443482261) (lf 16443482261)) (node (lf 8389615731) (lf 120959567364166) (lf 8389615731) (lf 8389615731))) (node (node (lf 10134659219) (lf 131952334995520) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 927836086473326636) (lf 31339638579237) (lf 31339638579237)) (node (lf 1876131) (lf 9932275720) (lf 1876131) (lf 1876131)) (lf 8657969249)) (node (node (lf 10477894764999764770828) (lf 94567664025616) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 66524816023577) (lf 102262634971194) (lf 66524816023577) (lf 66524816023577)) (node (lf 1080992019110461608) (lf 97866467393556) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3260777) (lf 4630585349) (lf 4630585349)) (node (lf 15503532199) (lf 100063611633688) (lf 15503532199) (lf 15503532199)) (node (lf 100949364644900102929465358) (lf 122610311200776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896979) (lf 8560172049193664806954) (lf 7986896979) (lf 7986896979))) (node (node (lf 95118293082253) (lf 1335320) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119165653132) (lf 774711502937882664) (lf 95119165653132) (lf 95119165653132)) (node (lf 104576584825608357357961242) (lf 1004418177973239864) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 134155988795496) (lf 2072701) (lf 2072701))) (node (node (lf 10182728842672787832836) (lf 16912449571) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 99517816152213) (lf 1080958476085805100) (lf 99517816152213) (lf 99517816152213)) (node (lf 7315693637) (lf 990893079265738760) (lf 7315693637) (lf 7315693637)) (lf 3227913)) (node (node (lf 221207) (lf 8855256889685120040976) (lf 221207) (lf 221207)) (node (lf 137451504287898) (lf 1080977167783411776) (lf 137451504287898) (lf 137451504287898)) (node (lf 16846250187) (lf 91270471270436) (lf 16846250187) (lf 16846250187)) (lf 3391803))) (node (node (node (lf 2617319431) (lf 3195253) (lf 2617319431) (lf 2617319431)) (node (lf 3825541157) (lf 119853210615832) (lf 3825541157) (lf 3825541157)) (node (lf 16174948559) (lf 1004400583371014164) (lf 16174948559) (lf 16174948559)) (node (lf 68727329415221) (lf 108863999754296) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1171595) (lf 107212853477404) (lf 1171595) (lf 1171595)) (node (lf 4362444817) (lf 927833887450071080) (lf 4362444817) (lf 4362444817)) (node (lf 68725718605853) (lf 15839518828) (lf 68725718605853) (lf 68725718605853)) (lf 9445872513900345131228)) (node (node (lf 12282159251) (lf 756683904919994384) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 98964100087860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7449944167) (lf 81373255860236) (lf 7449944167) (lf 7449944167)) (lf 3490073)) (node (node (lf 999887088542466190) (lf 9664659472) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1613893) (lf 13825212494) (lf 1613893) (lf 1613893)) (node (lf 139104127639725) (lf 108862657576996) (lf 139104127639725) (lf 139104127639725)) (lf 3293509))) (node (node (node (lf 9740061028098951421958) (lf 3539325) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127555698237606) (lf 774704902110019612) (lf 127555698237606) (lf 127555698237606)) (node (lf 1810643) (lf 11006631972) (lf 1810643) (lf 1810643)) (node (lf 8121147479) (lf 8117504242315940200504) (lf 8121147479) (lf 8121147479))) (node (node (lf 114908697059469) (lf 107214464008244) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619602099) (lf 1080956277599633448) (lf 102816619602099) (lf 102816619602099)) (node (lf 12987084341976450695248) (lf 1062972121162809418) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 2105567)) (node (node (lf 10537361555) (lf 702640714760290320) (lf 10537361555) (lf 10537361555)) (node (lf 31339772813337) (lf 100063611715638) (lf 31339772813337) (lf 31339772813337)) (node (lf 62129454243881) (lf 111060070252556) (lf 62129454243881) (lf 62129454243881)) (lf 3260709)) (node (node (lf 352291) (lf 1080949679992307736) (lf 352291) (lf 352291)) (node (lf 1630405) (lf 16107110512) (lf 1630405) (lf 1630405)) (node (lf 16175194343) (lf 8117459195324550135844) (lf 16175194343) (lf 16175194343)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 94566053412888) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053955576127045770) (lf 122604941836296) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507057856721) (lf 97867943788586) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15944059559941) (lf 89619862126608) (lf 15944059559941) (lf 15944059559941)) (node (lf 24741897609229) (lf 131951865233436) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834326425623) (lf 1004403883919212594) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255266907) (lf 114362765934666) (lf 8255266907) (lf 8255266907))) (node (node (lf 12013723795) (lf 13826023502) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 94566053576748) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892515) (lf 1044925280483049480) (lf 1892515) (lf 1892515)) (lf 17249042672)) (node (node (lf 121506572230797) (lf 8855211853688846254096) (lf 121506572230797) (lf 121506572230797)) (node (lf 101717040857256) (lf 12483231802) (lf 101717040857256) (lf 101717040857256)) (node (lf 7315742795) (lf 108861583835156) (lf 7315742795) (lf 7315742795)) (lf 3195187))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 524312) (lf 15503646887) (lf 15503646887)) (node (lf 8191291231262545068174) (lf 1004392886252634124) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 111062620389426) (lf 16577896691) (lf 16577896691))) (node (node (lf 774698310208405636) (lf 13087211544) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11476983951) (lf 810740296198815784) (lf 11476983951) (lf 11476983951)) (node (lf 138003542139083) (lf 13153894463) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 9003002007648207601732) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537312403) (lf 119859854393430) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025301) (lf 1135001672419639340) (lf 134702591025301) (lf 134702591025301)) (node (lf 6778560549) (lf 13959299080) (lf 6778560549) (lf 6778560549)) (lf 3244301)) (node (node (lf 516119) (lf 9664200720) (lf 516119) (lf 516119)) (node (lf 516155) (lf 8053768256) (lf 516155) (lf 516155)) (node (lf 1941613) (lf 7231889378995314442276) (lf 1941613) (lf 1941613)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 131948912312344) (lf 57727112224777) (lf 57727112224777)) (node (lf 131955422773392) (lf 14966489108) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936103172250681444) (lf 127555697705016) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1695887) (lf 878304193193394216) (lf 1695887) (lf 1695887)) (node (lf 7583834153) (lf 92367030321192) (lf 7583834153) (lf 7583834153)) (node (lf 14832853149) (lf 1004413780731969604) (lf 14832853149) (lf 14832853149)) (lf 1139548161054703836)) (node (node (lf 18143619751945) (lf 79169132363792) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669491) (lf 131953475846196) (lf 135802102669491) (lf 135802102669491)) (node (lf 16040927463) (lf 6789149493632830849036) (lf 16040927463) (lf 16040927463)) (lf 3391773)) (node (node (lf 4362346525) (lf 1134986279256768528) (lf 4362346525) (lf 4362346525)) (node (lf 1459221259480481796) (lf 14630469718) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104127590573) (lf 120957285662756) (lf 139104127590573) (lf 139104127590573)) (lf 3260743))) (node (node (node (lf 5033271307) (lf 3441023) (lf 5033271307) (lf 5033271307)) (node (lf 10994736873683535806474) (lf 98966515908636) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14832787653) (lf 1004413778584485924) (lf 14832787653) (lf 14832787653)) (node (lf 7986667575) (lf 8560280143281303289912) (lf 7986667575) (lf 7986667575))) (node (node (lf 114358941237388) (lf 100066497396790) (lf 114358941237388) (lf 114358941237388)) (node (lf 133603213615283) (lf 810742497369554988) (lf 133603213615283) (lf 133603213615283)) (node (lf 12987084341976450596896) (lf 1099000918584492112) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 2023663)) (node (node (lf 12550627475) (lf 6862945479326081286160) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023607) (lf 12214599734) (lf 66524816023607) (lf 66524816023607)) (node (lf 108807751488355205487820840) (lf 127552744914956) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211559)) (node (node (lf 1400995) (lf 810740295393411096) (lf 1400995) (lf 1400995)) (node (lf 1908935) (lf 981897974907617358) (lf 1908935) (lf 1908935)) (node (lf 1958123) (lf 8560280132286187012132) (lf 1958123) (lf 1958123)) (lf 3195219))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 88255274414894044227608610) (lf 92365419511832) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127557309087940) (lf 138546787385430) (lf 127557309087940) (lf 127557309087940)) (node (lf 62129856946281) (lf 7231952430489609371686) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9597722763) (lf 107214463729699) (lf 9597722763) (lf 9597722763)) (node (lf 102815948431499) (lf 10469507100) (lf 102815948431499) (lf 102815948431499)) (node (lf 2007261) (lf 1099000915631702052) (lf 2007261) (lf 2007261)) (node (lf 70926621122665) (lf 114362363281476) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422724115) (lf 524323) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 7600878308063751618604) (lf 133603213598867) (lf 133603213598867)) (node (lf 942187) (lf 666609712007053320) (lf 942187) (lf 942187)) (lf 8658067577)) (node (node (lf 1286173) (lf 756683908678221840) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 1080963973643943990) (lf 35737953542169) (lf 35737953542169)) (node (lf 16175145191) (lf 90169885884436) (lf 16175145191) (lf 16175145191)) (lf 3162411))) (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 98962489376792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535523139599) (lf 778248) (lf 44535523139599) (lf 44535523139599)) (node (lf 1153054011731837136) (lf 108863060230186) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9887652997285959254020) (lf 107213658325016) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7315234829) (lf 6641602578033813061672) (lf 7315234829) (lf 7315234829)) (node (lf 1794139) (lf 1004418177570586674) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 129756331606096) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 1597536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 11543511084) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929278100447367282850) (lf 11945787400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391)) (node (node (lf 8117288054694580748428) (lf 98965710602256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11585104751532957909034) (lf 14630469696) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181262891) (lf 127553281785876) (lf 7181262891) (lf 7181262891)) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (node (lf 2751782949) (lf 704536) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192783) (lf 1004410478438940684) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 129754318340146) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 878304192388087836) (lf 5301739535) (lf 5301739535)) (node (lf 15973302438) (lf 9297969753449839362088) (lf 15973302438) (lf 15973302438)) (node (lf 8191345281055680184474) (lf 14093639762) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 8560280156475442823248) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12147925125) (lf 131952334995552) (lf 12147925125) (lf 12147925125)) (node (lf 1098977826827436180) (lf 100067638165556) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16443613413) (lf 1044942872669356040) (lf 16443613413) (lf 16443613413)) (lf 3178773)) (node (node (lf 1826977) (lf 79172890787856) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 8053850176) (lf 581699) (lf 581699)) (node (lf 110016824881924623630630956) (lf 7305712384087305895972) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3506497))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335525) (lf 6346436651858344083484) (lf 101716168335525) (lf 101716168335525)) (node (lf 12470404365078690807826) (lf 1004418175557320724) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662517) (lf 8117450199120411656248) (lf 16443662517) (lf 16443662517))) (node (node (lf 18143082815497) (lf 107213658980392) (lf 18143082815497) (lf 18143082815497)) (node (lf 1369155862324903952) (lf 11275075624) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 794719) (lf 1099000917779185732) (lf 794719) (lf 794719)) (lf 1007727)) (node (node (lf 10330428900450345598984) (lf 6198808649475800924176) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1107986675685277862) (lf 102266795671606) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16040911015) (lf 101164465455116) (lf 16040911015) (lf 16040911015)) (lf 3408159)) (node (node (lf 4362346513) (lf 1134986279257047056) (lf 4362346513) (lf 4362346513)) (node (lf 47834057990151) (lf 14630518874) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135037413930598572) (lf 7453367401470543560740) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342667)))) (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 99517413531813) (lf 810742494416699416) (lf 99517413531813) (lf 99517413531813)) (node (lf 12175256455500754599946) (lf 1135039055815114848) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584194641) (lf 107763280150566) (lf 7584194641) (lf 7584194641))) (node (node (lf 11476787339) (lf 79169132453904) (lf 11476787339) (lf 11476787339)) (node (lf 15772115115) (lf 1080949679992602652) (lf 15772115115) (lf 15772115115)) (node (lf 2007189) (lf 1004423674323501094) (lf 2007189) (lf 2007189)) (node (lf 13872528070710259417144) (lf 129755526299716) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3422773267) (lf 13086933056) (lf 3422773267) (lf 3422773267)) (node (lf 8929061900174174208146) (lf 819749698234925100) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1925349) (lf 882782497342062600) (lf 1925349) (lf 1925349)) (lf 8658034801)) (node (node (lf 51129505521685) (lf 6641602564839673528336) (lf 51129505521685) (lf 51129505521685)) (node (lf 66524279119897) (lf 1135007169977778230) (lf 66524279119897) (lf 66524279119897)) (node (lf 132506789388457) (lf 91269397528596) (lf 132506789388457) (lf 132506789388457)) (lf 3457325))) (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 100059853537304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 122609103093768) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255348851) (lf 129753781469226) (lf 8255348851) (lf 8255348851))) (node (node (lf 95118293049483) (lf 10939269144) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125925) (lf 7600833269868454576168) (lf 130303739125925) (lf 130303739125925)) (node (lf 67626072694859) (lf 14966784056) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 129757136912476) (lf 16846250171) (lf 16846250171))) (node (node (lf 29139004497941) (lf 16107724912) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716797751741415444) (lf 927836087681400876) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 7047258181) (lf 882806686598234120) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 990879889489035404) (lf 819734301314039824) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 138001260109995) (lf 16912449600) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906726091) (lf 8560172037099036901396) (lf 15906726091) (lf 15906726091)) (lf 3506487))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 2751782921) (lf 983064) (lf 2751782921) (lf 2751782921)) (node (lf 1513271052884099088) (lf 1099000914021089292) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 9224480056519836713138) (lf 8560235103986494619698) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 927848736091652124) (lf 9731956871) (lf 9731956871)) (node (lf 4362444841) (lf 837761893963087912) (lf 4362444841) (lf 4362444841)) (node (lf 1810525) (lf 15571083368) (lf 1810525) (lf 1810525)) (lf 141304224719069)) (node (node (lf 5838675991) (lf 131954482544752) (lf 5838675991) (lf 5838675991)) (node (lf 31339772796951) (lf 12080119860) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443547813) (lf 1098999263142838280) (lf 16443547813) (lf 16443547813)) (lf 3326229)) (node (node (lf 1237135) (lf 119856431841296) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 138546787582016) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314358828) (lf 8560118002699601379364) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3195205))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (node (lf 101166412513444) (lf 7600815248872875294748) (lf 101166412513444) (lf 101166412513444)) (node (lf 14698569875) (lf 1004400584444756004) (lf 14698569875) (lf 14698569875)) (node (lf 16443547829) (lf 7674755362948341383224) (lf 16443547829) (lf 16443547829))) (node (node (lf 5435957261) (lf 107213927219244) (lf 5435957261) (lf 5435957261)) (node (lf 32439284441139) (lf 927833888658145320) (lf 32439284441139) (lf 32439284441139)) (node (lf 1827035) (lf 1004423676470984774) (lf 1827035) (lf 1827035)) (lf 2105595)) (node (node (lf 6107144219) (lf 702640711002193936) (lf 6107144219) (lf 6107144219)) (node (lf 1515577) (lf 981884780365217846) (lf 1515577) (lf 1515577)) (node (lf 9076870068535266164902) (lf 8707691942095406694412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789)) (node (node (lf 10805805200) (lf 10469212184) (lf 10805805200) (lf 10805805200)) (node (lf 13893165191) (lf 16107044960) (lf 13893165191) (lf 13893165191)) (node (lf 7449960527) (lf 8707745998485074772004) (lf 7449960527) (lf 7449960527)) (lf 3539279)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 927836086473162776) (lf 125906229469349) (lf 125906229469349)) (node (lf 120410416439435) (lf 1826879) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507192107241) (lf 127554489745446) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7453250302387237781643) (lf 10939924496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020251173) (lf 10469687324) (lf 3020251173) (lf 3020251173)) (node (lf 16443285653) (lf 1004413778987139114) (lf 16443285653) (lf 16443285653)) (node (lf 8389615723) (lf 127556637229126) (lf 8389615723) (lf 8389615723))) (node (node (lf 10403094675) (lf 131954482479168) (lf 10403094675) (lf 10403094675)) (node (lf 31339638579221) (lf 94563771875372) (lf 31339638579221) (lf 31339638579221)) (node (lf 1925351) (lf 828752495148040200) (lf 1925351) (lf 1925351)) (lf 8657969217)) (node (node (lf 10478164982626875818004) (lf 7600833256674315042832) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 66524279021593) (lf 12482953274) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925227) (lf 101165002326036) (lf 1925227) (lf 1925227)) (lf 3309873))) (node (node (node (lf 1409392645) (lf 3309929) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707719) (lf 12482723864) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929432590) (lf 129757338238984) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255332435) (lf 101167015591986) (lf 8255332435) (lf 8255332435))) (node (node (lf 95118293049477) (lf 1597464) (lf 95118293049477) (lf 95118293049477)) (node (lf 129753983303844) (lf 9297933724652820332584) (lf 129753983303844) (lf 129753983303844)) (node (lf 104576584825608357357895706) (lf 1004423675531460664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 134156257230956) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836929063844724740) (lf 16913031292) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322573477) (lf 981879283209945132) (lf 134702322573477) (lf 134702322573477)) (node (lf 7315693605) (lf 1044936275599491080) (lf 7315693605) (lf 7315693605)) (lf 3293449)) (node (node (lf 221199) (lf 819734305072136208) (lf 221199) (lf 221199)) (node (lf 137451504222362) (lf 113257751363648) (lf 137451504222362) (lf 137451504222362)) (node (lf 16846250155) (lf 8117315080136474017828) (lf 16846250155) (lf 16846250155)) (lf 3440955))) (node (node (node (lf 4764803079) (lf 3228021) (lf 4764803079) (lf 4764803079)) (node (lf 2751766537) (lf 1080983764853276696) (lf 2751766537) (lf 2751766537)) (node (lf 14027448465) (lf 1004403881905946644) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867109) (lf 111063023042616) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892706443) (lf 1080971123422527516) (lf 13892706443) (lf 13892706443)) (node (lf 7583834157) (lf 92364748619816) (lf 7583834157) (lf 7583834157)) (node (lf 68725987057693) (lf 16376389748) (lf 68725987057693) (lf 68725987057693)) (lf 1153060609606975724)) (node (node (lf 12282159239) (lf 774698303697911824) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 113261777895476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047274567) (lf 6789140486433576091660) (lf 7047274567) (lf 7047274567)) (lf 3522841)) (node (node (lf 1318945) (lf 138548129792016) (lf 1318945) (lf 1318945)) (node (lf 178127595151426) (lf 131955220676686) (lf 178127595151426) (lf 178127595151426)) (node (lf 139104396091621) (lf 111061680865316) (lf 139104396091621) (lf 139104396091621)) (lf 3342661))) (node (node (node (lf 9740061028098951421956) (lf 3359103) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 127555698237604) (lf 94568469331996) (lf 127555698237604) (lf 127555698237604)) (node (lf 1728709) (lf 14966620196) (lf 1728709) (lf 1728709)) (node (lf 8121147447) (lf 8560226100085774745656) (lf 8121147447) (lf 8121147447))) (node (node (lf 114909770817677) (lf 981891933230809140) (lf 114909770817677) (lf 114909770817677)) (node (lf 100617462112403) (lf 6715425585324827770924) (lf 100617462112403) (lf 100617462112403)) (node (lf 12986944728738600452128) (lf 1099000918181838922) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 2056439)) (node (node (lf 10537361547) (lf 9297861653864642740240) (lf 10537361547) (lf 10537361547)) (node (lf 66524279136309) (lf 1135007169977516086) (lf 66524279136309) (lf 66524279136309)) (node (lf 66528037642341) (lf 114358605185036) (lf 66528037642341) (lf 66528037642341)) (lf 3309861)) (node (node (lf 417827) (lf 85769960259608) (lf 417827) (lf 417827)) (node (lf 15637995717) (lf 138554572243056) (lf 15637995717) (lf 15637995717)) (node (lf 16175194319) (lf 9002920925262728740900) (lf 16175194319) (lf 16175194319)) (lf 3293521)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 1135001672419213336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1053962173196812426) (lf 122605478772744) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 141303419347153) (lf 101166478721066) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 24740957921293) (lf 1080953530431176720) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 10469965852) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104422856248672326) (lf 14966734898) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255135803) (lf 127556905664586) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 1597526) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 1135001672419377196) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990891) (lf 828753594659684360) (lf 1990891) (lf 1990891)) (lf 3162371)) (node (node (lf 88521223348365) (lf 774698308798349328) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416630952) (lf 138550948364346) (lf 12416630952) (lf 12416630952)) (node (lf 7315742763) (lf 111060607123476) (lf 7315742763) (lf 7315742763)) (lf 3277107))) (node (node (node (lf 4630683653) (lf 3195245) (lf 4630683653) (lf 4630683653)) (node (lf 15503515783) (lf 6442975256) (lf 15503515783) (lf 15503515783)) (node (lf 8781650092566125297806) (lf 1004396184787566604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 114361155321906) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907479523466) (lf 138551552344088) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040419495) (lf 98967321215016) (lf 16040419495) (lf 16040419495)) (node (lf 138003542139035) (lf 13154115652) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020102025499227619436) (lf 9003056050843736145988) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12147925139) (lf 131954482479190) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 1080958476622889004) (lf 134702322458773) (lf 134702322458773)) (node (lf 15906709733) (lf 14764703752) (lf 15906709733) (lf 15906709733)) (lf 3260685)) (node (node (lf 86441664369572614215221262) (lf 927820693310537744) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516151) (lf 138546787303488) (lf 516151) (lf 516151)) (node (lf 62129722712109) (lf 7674611236765148987428) (lf 62129722712109) (lf 62129722712109)) (lf 3375425))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 3825541129) (lf 8053850136) (lf 3825541129) (lf 3825541129)) (node (lf 1728595) (lf 1004410478975811604) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316468) (lf 129754720993336) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1187857) (lf 92369916002344) (lf 1187857) (lf 1187857)) (node (lf 7583637521) (lf 1134999473396121640) (lf 7583637521) (lf 7583637521)) (node (lf 139103053766813) (lf 1004417079266902084) (lf 139103053766813) (lf 139103053766813)) (lf 1153060609204256988)) (node (node (lf 31337759285257) (lf 9663873040) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 12080578612) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577798375) (lf 91268860657676) (lf 16577798375) (lf 16577798375)) (lf 3440925)) (node (node (lf 6509830173) (lf 1080943082923098128) (lf 6509830173) (lf 6509830173)) (node (lf 1876165) (lf 786518) (lf 1876165) (lf 1876165)) (node (lf 1135039063399416036) (lf 127554355527716) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293511))) (node (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 819740898383806492) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16443482323) (lf 1004417077119418404) (lf 16443482323) (lf 16443482323)) (node (lf 16577880247) (lf 8707854095871248138296) (lf 16577880247) (lf 16577880247))) (node (node (lf 936836693155233932) (lf 107214598045750) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 133602810945683) (lf 8855247897879028072492) (lf 133602810945683) (lf 133602810945683)) (node (lf 843877) (lf 1062972121699680338) (lf 843877) (lf 843877)) (lf 2023647)) (node (node (lf 14698111123) (lf 756683906530738192) (lf 14698111123) (lf 14698111123)) (node (lf 31339772715033) (lf 131953610063926) (lf 31339772715033) (lf 31339772715033)) (node (lf 13282160193960349040680) (lf 129751768203276) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227943)) (node (node (lf 1466531) (lf 819747494782369816) (lf 1466531) (lf 1466531)) (node (lf 1712325) (lf 113257751511118) (lf 1712325) (lf 1712325)) (node (lf 16040911055) (lf 8707854084876131860516) (lf 16040911055) (lf 16040911055)) (lf 3277139))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 1080956277062172696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 119854821277786) (lf 1663051) (lf 1663051)) (node (lf 7584211049) (lf 7305739406784581795878) (lf 7584211049) (lf 7584211049))) (node (node (lf 10403029131) (lf 1597475) (lf 10403029131) (lf 10403029131)) (node (lf 129205167038635) (lf 927827290380304412) (lf 129205167038635) (lf 129205167038635)) (node (lf 1810581) (lf 14966636582) (lf 1810581) (lf 1810581)) (node (lf 66528306077753) (lf 115461874925636) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 548928) (lf 5570207763) (lf 5570207763)) (node (lf 6863008549520194945170) (lf 819749695953223724) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 876579) (lf 738667307118723080) (lf 876579) (lf 876579)) (lf 8658067569)) (node (node (lf 15944730714125) (lf 8855193839290336739344) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524816023605) (lf 8855419040162426601526) (lf 66524816023605) (lf 66524816023605)) (node (lf 132506789404841) (lf 7231862348601457147924) (lf 132506789404841) (lf 132506789404841)) (lf 3309867))) (node (node (node (lf 1597587) (lf 3162467) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1080962874132037656) (lf 1368103) (lf 1368103)) (node (lf 61028331806791) (lf 1826824) (lf 61028331806791) (lf 61028331806791)) (node (lf 1153054011731804368) (lf 114360618450986) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9887652997286160605188) (lf 94568939094040) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 59926403915789) (lf 6715389554328785485864) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133398278219) (lf 1099000916571226162) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 134154378182736) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 16107044899) (lf 1220629) (lf 1220629)) (node (lf 11363446580124630417428) (lf 131952938975276) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1876069) (lf 945853783786012680) (lf 1876069) (lf 1876069)) (lf 3293443)) (node (node (lf 990879889489084564) (lf 810727104206766096) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11585104751532957909018) (lf 786496) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 109412288176133265261412394) (lf 129752305074196) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 14630469656) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412305) (lf 1004413776973873164) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 134152364916786) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 85766202220572) (lf 5301723147) (lf 5301723147)) (node (lf 15973302414) (lf 819747495453573160) (lf 15973302414) (lf 15973302414)) (node (lf 9224371956933029675162) (lf 14966997074) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 9003074085033454960744) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 810733704834072708) (lf 131954482479200) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098979476296204436) (lf 8855256909476329340980) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15906676933) (lf 990906273405468680) (lf 15906676933) (lf 15906676933)) (lf 3195157)) (node (node (lf 1269911) (lf 1134986279256588304) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 138546787385408) (lf 614467) (lf 614467)) (node (lf 13429734148749317144620) (lf 101166076067876) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522881))) (node (node (node (lf 891803995751956615) (lf 3187075) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 128104447402149) (lf 6641584557038233780252) (lf 128104447402149) (lf 128104447402149)) (node (lf 12470512451469747699730) (lf 1099000914557960212) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549861) (lf 8707746009480191049784) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140957193) (lf 927836092177694764) (lf 1140957193) (lf 1140957193)) (node (lf 1369155863667081232) (lf 131952670539816) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 778331) (lf 1004413780866187334) (lf 778331) (lf 778331)) (lf 1007711)) (node (node (lf 10330428900450345582600) (lf 6641530507245635469328) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1107986675685277846) (lf 837769592691966006) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16577781959) (lf 7231952416195958210572) (lf 16577781959) (lf 16577781959)) (lf 3440927)) (node (node (lf 6509830161) (lf 756690501989793816) (lf 6509830161) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 131956025983066) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135039063399366828) (lf 7748515306650433257508) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3359055)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 819749693805658136) (lf 95119098552453) (lf 95119098552453)) (node (lf 12175328513094792527882) (lf 138546787582048) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8657969257) (lf 108862791794726) (lf 8657969257) (lf 8657969257))) (node (node (lf 11476885643) (lf 89619861864464) (lf 11476885643) (lf 11476885643)) (node (lf 15771984011) (lf 85769960554524) (lf 15771984011) (lf 15771984011)) (node (lf 16443482309) (lf 11409023018) (lf 16443482309) (lf 16443482309)) (node (lf 13872528070710125199416) (lf 134153572876356) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5570256915) (lf 10939531328) (lf 5570256915) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 837764095133827116) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990885) (lf 990868890009567240) (lf 1990885) (lf 1990885)) (lf 8658034785)) (node (node (lf 51129505521677) (lf 6715389541134645952528) (lf 51129505521677) (lf 51129505521677)) (node (lf 35737953443865) (lf 1080963974181027894) (lf 35737953443865) (lf 35737953443865)) (node (lf 15638241449) (lf 93468420816916) (lf 15638241449) (lf 15638241449)) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 12282306727) (lf 12214255640) (lf 12282306727) (lf 12282306727)) (node (lf 61028197523471) (lf 122609505796104) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852679251) (lf 134151828045866) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720901) (lf 13086752792) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125901) (lf 774711501327269928) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033349713947) (lf 1004410481391730744) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 134155183489116) (lf 16846119099) (lf 16846119099))) (node (node (lf 29138736029701) (lf 983107) (lf 29138736029701) (lf 29138736029701)) (node (lf 101716973740197) (lf 927836089292013612) (lf 101716973740197) (lf 101716973740197)) (node (lf 7047258149) (lf 891813885987192840) (lf 7047258149) (lf 7047258149)) (lf 3178761)) (node (node (lf 270359) (lf 100065222246416) (lf 270359) (lf 270359)) (node (lf 102816283967642) (lf 981897974504865856) (lf 102816283967642) (lf 102816283967642)) (node (lf 15906726059) (lf 9002947938064399990804) (lf 15906726059) (lf 15906726059)) (lf 3522871))) (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (node (lf 7046766631) (lf 16912449560) (lf 7046766631) (lf 7046766631)) (node (lf 12396716473473078771728) (lf 1004392886789505044) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007157) (lf 8707809056576439468082) (lf 2007157) (lf 2007157))) (node (node (lf 1187983) (lf 107212853395484) (lf 1187983) (lf 1187983)) (node (lf 3020234769) (lf 102265856147496) (lf 3020234769) (lf 3020234769)) (node (lf 68725987057755) (lf 15838576703) (lf 68725987057755) (lf 68725987057755)) (lf 141304224653533)) (node (node (lf 5838659603) (lf 138551552344184) (lf 5838659603) (lf 5838659603)) (node (lf 93694038668630720082395158) (lf 98962489475124) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15369543845) (lf 1062977062656868360) (lf 15369543845) (lf 15369543845)) (lf 3375385)) (node (node (lf 1826967) (lf 9664462864) (lf 1826967) (lf 1826967)) (node (lf 1663171) (lf 13825130574) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 8707691955289546227748) (lf 139104396091627) (lf 139104396091627)) (lf 3227973))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044936279962468516) (lf 756690505747988508) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16309182611) (lf 1004403882979688484) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980596) (lf 8707773031077955321912) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5435957257) (lf 1080971124496269356) (lf 5435957257) (lf 5435957257)) (node (lf 92487031301390908245950482) (lf 8855364989270316662824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827023) (lf 1004417079669555274) (lf 1827023) (lf 1827023)) (lf 2105591)) (node (node (lf 6107389979) (lf 85771570872336) (lf 6107389979) (lf 6107389979)) (node (lf 35737953558581) (lf 100062001102902) (lf 35737953558581) (lf 35737953558581)) (node (lf 1908841) (lf 107761535320076) (lf 1908841) (lf 1908841)) (lf 3195173)) (node (node (lf 303139) (lf 981870486713761816) (lf 303139) (lf 303139)) (node (lf 1035941177349128326) (lf 983136) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503521126143666995278) (lf 9002893903664964468772) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 125905424130181) (lf 94564442800152) (lf 125905424130181) (lf 125905424130181)) (node (lf 1053962173398212802) (lf 122609103093823) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192107217) (lf 129753513033766) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1155085) (lf 927820693310300176) (lf 1155085) (lf 1155085)) (node (lf 3020251149) (lf 119857237147676) (lf 3020251149) (lf 3020251149)) (node (lf 1098999269451923604) (lf 1062972119015325738) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389615707) (lf 129755660517446) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 10939727936) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864371) (lf 94564442964012) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990887) (lf 11006148616) (lf 1990887) (lf 1990887)) (lf 8657838145)) (node (node (lf 10478164982626875817996) (lf 774698306516647952) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 101717107974313) (lf 12483035194) (lf 101717107974313) (lf 101717107974313)) (node (lf 7449976939) (lf 7674674278363839266836) (lf 7449976939) (lf 7449976939)) (lf 3326257))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (node (lf 127005875314855) (lf 102261024309272) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644899552838074382) (lf 134155384815624) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8255332403) (lf 107764085456946) (lf 8255332403) (lf 8255332403))) (node (node (lf 6346382602072256233604) (lf 119859854393368) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129753983303820) (lf 6715425583125804515368) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510733439179) (lf 1062972119954849848) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558125) (lf 8560199085085080240196) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10182836931262867980292) (lf 113260637192270) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973625493) (lf 1080958476085887020) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852564549) (lf 1062950674377408520) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 516123) (lf 102264245534736) (lf 516123) (lf 516123)) (node (lf 1126002723126591642) (lf 6443155520) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15772246187) (lf 8560036937906308562980) (lf 15772246187) (lf 15772246187)) (lf 3506491))) (node (node (node (lf 4764852231) (lf 3277173) (lf 4764852231) (lf 4764852231)) (node (lf 7046766629) (lf 119854821228568) (lf 7046766629) (lf 7046766629)) (node (lf 132505178595473) (lf 9932627988) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867061) (lf 114361557975096) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171591) (lf 107212853674012) (lf 1171591) (lf 1171591)) (node (lf 7583670289) (lf 92365419708456) (lf 7583670289) (lf 7583670289)) (node (lf 1567320846287716380) (lf 1004411581708681284) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 1153060609606975708)) (node (node (lf 100065692762246) (lf 810727101253746704) (lf 100065692762246) (lf 100065692762246)) (node (lf 101717107957927) (lf 119858847760436) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047274535) (lf 90169349013516) (lf 7047274535) (lf 7047274535)) (lf 3244315)) (node (node (lf 2214830105) (lf 8855364976076177129488) (lf 2214830105) (lf 2214830105)) (node (lf 1459221259480481796) (lf 13825409102) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132507057823917) (lf 114360215797796) (lf 132507057823917) (lf 132507057823917)) (lf 3162439))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 774704904257503260) (lf 1400875) (lf 1400875)) (node (lf 2007251) (lf 1004410480049553444) (lf 2007251) (lf 2007251)) (node (lf 7986896951) (lf 8707800052675719594040) (lf 7986896951) (lf 7986896951))) (node (node (lf 87970662170764) (lf 107214464090164) (lf 87970662170764) (lf 87970662170764)) (node (lf 133602945179827) (lf 810742495222071340) (lf 133602945179827) (lf 133602945179827)) (node (lf 12987084341976450695200) (lf 1004418179583852624) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2056431)) (node (node (lf 12550643867) (lf 6346436645261274316816) (lf 12550643867) (lf 12550643867)) (node (lf 35737953558569) (lf 113261912113206) (lf 35737953558569) (lf 35737953558569)) (node (lf 66528037642281) (lf 115458116829196) (lf 66528037642281) (lf 66528037642281)) (lf 3326245)) (node (node (lf 1351843) (lf 1134992876326060056) (lf 1351843) (lf 1351843)) (node (lf 1712327) (lf 16912449656) (lf 1712327) (lf 1712327)) (node (lf 1974511) (lf 8117504231320823922724) (lf 1974511) (lf 1974511)) (lf 3342673)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855906) (lf 819754091852234776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8634058124478159274122) (lf 122606552645640) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419314385) (lf 7674674290458467172394) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9887580933094851559428) (lf 1080971122617221136) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926403964941) (lf 138548935098396) (lf 59926403964941) (lf 59926403964941)) (node (lf 12617996332616565440534) (lf 1004410480989077554) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980599027) (lf 115462680232016) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 14631329882) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 113261241024556) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990851) (lf 11140382728) (lf 1990851) (lf 1990851)) (lf 3187075)) (node (node (lf 121506840682637) (lf 9297933711458680799248) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416614568) (lf 102262635233338) (lf 12416614568) (lf 12416614568)) (node (lf 7449960523) (lf 114359142055956) (lf 7449960523) (lf 7449960523)) (lf 3309875))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298439) (lf 131948912050200) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092566125265038) (lf 1004400582834143244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662547) (lf 115460666966066) (lf 16443662547) (lf 16443662547))) (node (node (lf 774704907278172292) (lf 878294296783290396) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040419471) (lf 810740297675210792) (lf 16040419471) (lf 16040419471)) (node (lf 138003407855819) (lf 14966882372) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619420) (lf 9003074065242245660740) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 99516339626117) (lf 138551552344150) (lf 99516339626117) (lf 99516339626117)) (node (lf 828761849185206420) (lf 9298239971626505338924) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16443580645) (lf 15570108424) (lf 16443580645) (lf 16443580645)) (lf 3293453)) (node (node (lf 1319067) (lf 79170609086480) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705568800) (lf 1080983764853276736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68726792478765) (lf 7748398213060121411620) (lf 68726792478765) (lf 68726792478765)) (lf 3408193))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 7046897705) (lf 138546787385368) (lf 7046897705) (lf 7046897705)) (node (lf 63228026216531) (lf 1004411578487455764) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781798452) (lf 134152767569976) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9346855575561) (lf 107213658521640) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583834129) (lf 113260972589096) (lf 7583834129) (lf 7583834129)) (node (lf 16980353181) (lf 1004418178778546244) (lf 16980353181) (lf 16980353181)) (lf 1056891)) (node (node (lf 84626873552489231146975240) (lf 1080943082922508304) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 135802102669479) (lf 138550545711156) (lf 135802102669479) (lf 135802102669479)) (node (lf 15638257863) (lf 93467883945996) (lf 15638257863) (lf 15638257863)) (lf 3490077)) (node (node (lf 2214797329) (lf 79172891050000) (lf 2214797329) (lf 2214797329)) (node (lf 1613957) (lf 16107044950) (lf 1613957) (lf 1613957)) (node (lf 9298240007368016167084) (lf 129753378816036) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342663))) (node (node (node (lf 5033287691) (lf 3539327) (lf 5033287691) (lf 5033287691)) (node (lf 12550774955) (lf 100066027552796) (lf 12550774955) (lf 12550774955)) (node (lf 14161584277) (lf 1004418176631062564) (lf 14161584277) (lf 14161584277)) (node (lf 16577781943) (lf 8707908139066776682552) (lf 16577781943) (lf 16577781943))) (node (node (lf 114359947894926) (lf 13087719478) (lf 114359947894926) (lf 114359947894926)) (node (lf 102816619585683) (lf 9297969755648862617644) (lf 102816619585683) (lf 102816619585683)) (node (lf 876645) (lf 1099000918718709842) (lf 876645) (lf 876645)) (lf 1958111)) (node (node (lf 12550627467) (lf 92368640737296) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136297) (lf 12214796342) (lf 66524279136297) (lf 66524279136297)) (node (lf 13282196222757368004648) (lf 134149814779916) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3260711)) (node (node (lf 1351717) (lf 837761893560287256) (lf 1351717) (lf 1351717)) (node (lf 15638077637) (lf 1080977168320561230) (lf 15638077637) (lf 15638077637)) (node (lf 1958119) (lf 9003056033251550101540) (lf 1958119) (lf 1958119)) (lf 3293523))))))
set_option maxRecDepth 524288 in
private def p29829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e4120429183f60a42183c1fd060d0c2e0fe830a88e30f442384ee381a63b8a187c1fd061d0c260fe8308861b07f418643ef879a0fba20dc3cf083510761e7841c899713b426544c789da131a262c4ed0989132627684c89f630f347e94f9b8a923ec2291c1fb1f35146629185189f1707dc7c54fef87fa03ea7bac10505de3dd409b4fed82c23fae40e875190c21d423b2c76503793fa601e83d89fcf04dc7f2cf8107b13f8e0838aca9fc3145c3374fdf8f5a201e41188068f5721843d54fdd8bee18827edc65d07b23f663e988589faf0414565474b8e9621627eac5cf0baa1492160c7010582074a7e9c0650ad60fba7e8c1fd0d4a1a7c1874fcf81ae034c01443d987860f627e6c4e50e2e13da7e5c2cf05a2270a7e4c6a309ba1b5a7e3c0cf1e113f160fb85611ed200441204fc383b605ac0ca476183ba20940ca85f38f921d8227dc4e509f517c62f985f10a4928b640e885f90c2217a4feca2d1f8628041bd89fc9f870e4c1c08ac6945b0e541bf839114593f067e088a50726237a7e0c395072222ba7dfc5610b253ef66898d0b032234f27bfc54f1efd3eee3cc87ca95970f0c01e81351f020f62519cacb14653ee60ba80ad03453ede38c85d90da93ed64728919071e22ea7d9c3cf0b6e14927d8c0430562030228cc519003e09027d7c59d00f2142413d882d0f131eec3c44acb9f5e0e3c1bc8aca9f5f2b6c1be8b72946728cc504837714813eb61878fab80520a2c0bf83b49f5315a42b287009f4f09fc1d842ef83ea0bba7d2c6a507653e8e0fb85490182174c2924fa18aaa01542bf80711f3f20d439ac8170e693e7635283b49f3716dc04982909f331c1432b86be9f2f07ac05980fc844b07dc2a6833504493e566af82991af93e4e1628f918bfe17ec2924b538a5a0f625a4c0ed01de342250fcedf143e28a45a18393169128a61bc838116a5287e76f8a29143e0dec5104f8f808e051a7c6cbe717ea133c5f6427d83e6020c13e47d3902e1f4a7c5c54f0092088a7c4c54d0cdd1d2e40b874a9f0f010c10e4f85808608927c1c3c303220f6c7a18f818faa1d363dd874c9eff01240604ee98ad63ba27bec53d0ac21a827bdc70b077d1b7605980ad0dba017401443d7878614cc1eb4f7981d2273a796c0791e593dde77a876c9eeb1e643a24f73879a13bc1f74f71810609ea3ccc8670f313dbe59285c117e13afe0fb8337008e088a6f6cded0a7214d475f4ded9bda14c46f74f6d824611c21a9c3bd06a53dae39887cc9ed3150c0604f6780660f5a02fc3cd00be036c1f74f6586ae3ba27b1c0291dda0c0c1b34f618a863d7e1558f5d808603027adc08b08313d66225844513913d5e40d8f5590de1d6a350c6a10d3e1492110c4d1164503060fb8220817b02f400980c09ea7022c20d4ee983f23ba2011c5b30836105c01186a70a493d4629f8592887b13bc06d843c9e9f022c20e4f4d8d4e11ac2634f4b8a7a16b42f040fb819e03ea7a4c7c51043208c4104f4780823bf40144f458d3a05bc1d341ad89da1abc38041ab835606fc0d64f43863a041409b4f418a5e082279fc55900b60fa279ec06f1e771dbc398c8690e613ce62fb86249e6f1f2c1ec4f358d4a1c02799c83f0ee13cc640188770e9d3cbe12d82068b971aec2e54f2d805a03a40504f2b8d76197a794c1ef006e0a9c1054f278b36171a792c0b7033206740e94f2387ae172c790c7cf107f216c41f47859e421e12392c72510ae197a3f0c7e11e43219c3e543db8a6e00f41ed4f1f8c3218543804f1d820e04da78dc539064a082a78cc1dd037a13dc3b1887710313c5e1e4862f020e11a278ac1371e271dcc3a4c8470e913c460c880a69e1f05943468f0d8ea6208c4314f0b8386070416486fb06d13c262fb82c89e0f0ef40a5867506aa1a343d3887710b93c162a1821e9e07022405b45cd879e3c0a2e4c5cd09fe1722314cefd028d188e31186f10c513c0e2db809308353c0672e82651c2d3bfe280857c9dfb045408981d29df707dc19b826504393bde3cc886710a11de677b8778887b180421e4d5189de180422046dd8332067405681d30226354236dc6db0dda1b726a8c1f9017200a40cc819d1aa11e0e277843c8e5b1cb43c147dd902e1f72779cef30f091f5e43387e08e3f1c7c3eb4007800e00042ab822a9df31f5c77bc867105d3bd643387848ffb1c943fe48318aaa0f9a3ecc57f0e431c84418479d8e4a1e723cdc7210fb11dee3bd88690f351ca639487869de7219c41d47e390d21dea394c7290fc53bc643387789ddf07dc11247438aae15fa2f3c84d0e85178e2f3850d0bc53bb60aa815300513bae312853d0c4d3ba603282409dcf1ec443b886a9dcb0cc408b830a9dc71bc4770c281058d0dc61b8838706de0e0c56543719dc22dcc1b88ada9dc30dd41c58ac69dbf3b7c770838d06ea28b2770cedf16e60dcc5204edf870e0dbc1c28a329dbb0a9414b8e2c9db718443068e7e9db307040e381a89daf070c0e481a89d9f0d5c1cc420783de081a189c3131d9d3b4e6b18d57063635fa189ced31bc20c4c7234ed582ee0eca769c3170642370a768c1170052147c1864ecf9b8e38d418d8e5e9d9b18343088eb09d970e141c388ba9aa301840e94d1184ca0ae2683cd071a2200b40188d509a23341c68880371a09341e01780350076341a764c1e9077d) (ReplayFast.packedGroup 6 0x428e23884969fe31c247f850a1859208c411c839aa13f3f3c164509d87a20f3c26241b58bd206d284dc0db059142660bb81a6a12f19ec1a95095887a148c7fa50938036051a3f6c7630fd9423e37786f1211d17ce0b586990be6065a3b2c76503291d6e26a875a8f770ea425a87bb0f6d42460e484c88a131c84284508d845e0b1416186fb2119423e11782c9211b07341b44ff581b63fd2845c0a121131d043ea50878e421f32842c2270ade09ca841cfcb1fa542060e480fea0ff1764312507d83d6410283dc3ed087d41e63af87c4a0ef40b41ec50758e32176479c50738ade1012838c047044541be37b8872a0db200c40c84fa85ff08e417f8028a0d707ac05980f6a0d309fc7ce5067819e03da832c17302ea00a2831c22704e541860bb8f9c9fd713ec7f58166a0bf1bbc37a86d8a0bb1aa41d986458c8a1c0282dc0471ddd4166390876ea08f05dc82340a58072029282bc6ad0769415638e876d0415414e13f887303923e72828c16b032d413e0ec901d2095413638c85d90b223f72825c4d50e1213e2824c27f0dda1bc41da81c910e5411e13f8873208b1bdc1da504382d61a641d45041819e03fa6b0c2a11ac140fe0f4871709f540f6360903b908a1efa81cc56f1fb940de117900f86d2073478441b5818606d4807503589f63fac0b2483d8e4220f2819c22704e140c616182c90bf60a42817c16b032e3d5440d84f4a05b1ddc3ea502b816203ea814c3bf1ffa0592813ceed06d1409635784caa047164431350218bae149280fc0b1015600a280ec69902d6135438481dd1032206c3d88f55108a0ea40cb86c11e2201e42ce85c71076406e77a827aa00717ac8015019808202e2182c6a902f60c141db5017819e21ce13f82c68ecb3d543b245f38d8217cc43950158b22188a7cbc0cf1f2d3fc67f884f8a02705e4264501183061abc264500f875209dc163500d8f8a402e41084faa013033c1634f579eae065a803c0cf1fed40167a484f8a00703142194ffb8e2e3fea800c08b017d3ffe35184c89ffb1d4c3e24ffb871e1f227fcc0cf04fe3fde2fb82c69feb180416347fd8ffa1f42259c69709653fce7e98ff18d823f2e422881a9f831f4c3b347898f121da27dac0470a86088a7d7c82710313eb639588189f071c9c3b34f7d8a7a164a7bdc1bd10553dc62fa843e9ecf14dc7ed4f438a7a3efa7a0c7091e6f13547e94f038bfe164a05bcf03016e3cb606982c29e5711643114f258bee0b123dcc7b910493c8e091864b06193c6e2218f19812e03ea788c6bf0a621b02783c1fd1f591b7602086dc9da314dc79b4ec980823c925a9c1f31f5d28ce2728f1894530f0c79144f78e1e13da43fc0351e2121f62988f2a8b9714c42e5487b87023c1a43cc1fd1da121de1668fca90eb00cc5a9486f9f823ed2436c373145121a64fe8a3290cf07e47be486187723dea42dc3c31ecd215e01e8f82909b16947b8484b853e3cb2418c3c51061208e01d8f1a902f07bc7a04023879e008a407c03d1e85080e0f7820284f707cc13d44f989ca13e21f4c3c507d10d561de8354845b07c4116422983e208a2115c1f10455103e1e3840e86a30ef41a8434f877a0d3a1d2c3bb074908260f78208840b07bc102427983e609e2105c1ef04150bc60fa82f08f930ee476443bf87720efa1eac3c307a9119e1e4846687cf0f141f344638792118a232c3c908c912d627384b4886713ac21947638f921d8a3e3c7c90f8d1ee63e487b88f5f1f243d747558f921d520dec82303791d7e411875e8fd7208c3f547bb9046203a3a9c8230ea5003e3dd800e8f2f1eec3cb47778f761dda3a0c7bb0e811cde3dd87368f431eec3d04727902e1c9a3fac8170fe91cfe40b873e8fff205c3ff4847909a212a3f4c84d0fd11e36426878c8f4b21843d2480590c220122d3c86f0b4d2116437886c901b21bc40647b390de1eca3d1c86f0f45209e43b88268e5721dc395480b90ee202a401c87710051f9e43b87e68f6321dc3d847a790ee1e9a41cc84710ad204e423881282e3216c0b847f390b61fca3c9c85b0f251cee42d873a8bdf21a42f747f190d21fc23c8c8690f211dae433876a8e3b219c38e47f990ce1fe2375c87f0dd520b643c86ea905721f4375482990f61baa413c8750dd517be42285ee8b4f20e42d34509905214223b5c8270a111da641685088ecf20ac28441bd8ed206f23b1c76b03791d5e3b381bc8e571d8c0de41718eae05c2007c72b001d1c9e393800e8e471c8c007471d8e3a003a3adc1dd09ca13e440d886f0eb605ac0ca886d0d321afc40c88770f620c741d343a387760e8a1d3c3bb074d0ea61dd83a88967139c259449d89d21272250c4e90941127e274849e894713a4251443789d610da218c4eb086110d62758434881b0f1c2064411878e1042234c3c908d13f4e27284f689e7139427944f589ca13d27e6c1e91f993f161338fc49f6707ec7d94f658ad63d927c2c1f71f093e1e0fb8f8684fb169413e4f5b879e3d6a7b6c64b1ed93d3e1e78f4e87b70f0c1ed4f298a6a3ca27a2c3bb1e893c160fb8f049ea70f3c7a94f3f878a3cfa7a6c4ed1e993bee0238efa844707dc111421d83ee087210fc1f7043d11062778440898713b4261441f879e107a20cc3cf0831105e1e784169dcb07f4772443b89de10ea21cc4ef087110fe277843e8483)) (q (ReplayFast.packedGroup 6 0x3f4c40e88190ea2202c3958165096a01fc06f809ea40f28b434652058cbe47d60c291f4a40705340f187091fda3f4a392c7250fa145562859154a4032d6453d84d116ad47fe29b8acaa3fb0f648169194a3f713b42778419082e008428e8470a3f313b427780930b6e107a8fbc641061947d635984e09fcb126c24c842d08563dea099cfe50265032606380c90e3947ce42f868ca3e317ac0628f7aa3df40ec35e51ed8a9a3e128f5c4ed1ed947a62688a46a3cf123436b51e58df21bcc8f1c66b0dad296609a874b8e96197a529c4cf149d27be4f791e314a6135452c51e389a2134c52f51e18286069a8efc6f90de61b5a8eec4ed17b6133c5f151599eda125a39dc04722b11cce39d8732a3b714742f251d9823211c2419c8391065475e2a49070987f13b40808107020a312461f864b08e1475608b8f8e9edb0f447b651d3864a08228e8c7cd0e421f5439b855500aa15f416b806ea39f152482d51cd8b5a105a8e5cb25099e2c8a8e4c6af03060ed28e3c59b238b14cc79046378c6e1a6417851c388a610fa4fbca2d0d1127be4f789f713e13cd638c8f34a383421c2be51bf84c244f28dec05b0455429633a90a4a2e301ec8b851bb8f660e9a8dcc50508d146de09b87490e7946d678a8f288fff1ffc3cf51b388ce002c1f451b18d46130a8d7c5af0bc146b62d6841aa35716dc20e516d8a5245b48d4d059040d469e07480a6a34b039c03d80a0a34705e426551a18aae014c115519f80f6166c207519d8aaa01541f3519b86ae0902116c557045946662aa857ea32f0d5c1854f838b363e0a400c8010e9a04d2334c6690da9465601f820aa32700dc0188d0c850b0a140bf83ae8efb08ac17287930ef9464601080be8fc71f8c3b7518fa30e1a228c6c82710ba1a328c5c02101754626088863908d1461e3e38864a30b20e4420518385e21e843b4472d8e5a1f528c0c7d307b545fe778822aa2fb0574565517b8b3a171a8bcc019017545de00a802101713c861ec8f210b8d45d6343865ca2e70a9c1035171894e10428b7c55500aa15f4037844907cd3cce79985c6a2db1554304857ca2d715548b2516980de459e7cf857ca2cb18442be49d78aaa15f207ec62701fa184407689d6a2c7100c07f51619ed60f628afc03322bb0f647b5806ea0ef00fc83b47db8e4a1f6a3c4c5a50f1209f28a3c02d228d456e1c08393160145662a6833d1ddd455e2ca85e0a2ab14542f251538a2a17728a8c6030bc1453e08b830ea29b0534868914b9e1a05828a4c6030af944362d68f52956f443455b4f3b80aa01c212cc03b02ba096479d514781ce01ba8a2c51d0cdd41de83b8208a28701540ae8070a27f00f41ec913f0f99450603c80a0a27f1c8489ec60b0af944ee403882aa27316743b551378b4a103a89ac2651d7d44ce5269131a2622dfa805d00b0f5944c61bc8381175544be21189c892b325641bd895aa25b1c9c3ba4f1380760c7c0ae8f12a25716b47a75129803202e2893c0830b4a1042892c5550ed5448e091864b061d44862d685dca23f2f241c08b70a23b2c6c1bc8b0ca23714a430585c6a23315241588f84945314cc51451178e761dc27efcfdf21e53c4e09a8f13102d44562aa911380aa0fa2888c8390ee5443e318865ca21b44341bb837d144144364fd83791575442e2a682229ee3115c7b8510987761a6441351078f4e1ef2882c03f07aa40b4103464983f607e416246458c921912881c67505da0dd41a846c18d321b02880cd971cf20c946e44ee180523f3c77050ff8cc2199c7c850fd858e0b2414182330a4943ee37786fb0c4143e6339814d094542ae0f380c5215613ea79dc0711e760822839c673029a1c3c0f181610e9e1d443a98803103a218c25184fb0d1a0f842219072a1ef060c35784c6a14f1c2485340cb8196033401450f582d61a641d345e78cfe0daa078c1d91032207c39585e7030e03c2879c67b02a20d52878c4d5032d43be0a68673094143b63d587b4a1d7377c12a8d40a1d31ecc41650e78eee1da2872c2eb0c9e0d12871c53b07b143862678be89b9b438413082551b99438669a82571a291ebe27d90db0f5e20927a3c08903f63d1a86fc089017d437620182749eaf07740b684d11eae3f4a866c3812199436e1c0814b0cea0d527b7cf6f17d942ee0b58699217543663d5834ea1af0eec34c85eb104d1b0e2e086c293ef133c4fb50d58d2e3fc2869c1e302c943463398688a19f052c0a68b06a19b052c864412182e6068a08ec121023a074a865c14b029a2de2864c70f206b078c81a50c78b822ca2862c011003202fa861c1e10e160e141df507b82ee074a5ffc0d90bea41ea5fec17707691ab637686a90d5a3bac2924bd7888a2f5a4ecc9d91816278c2238bfe93b32764225844917f927664ef844513b1430630080db087d425e0a89096a17f0ccc82d50bd862242a418950bb8f620ea27d6cfad13a541a60bb8fa49f5b2fbc2258bf28ebb05dc834475981ae08e4164415f89ca05347d684fa81c705ac1dd81d901c6064c07080e70eae1d440af40e38eba1d643a8872b01c6057a85cc5450cdd08b6029822ca137180484d50b7858642d60e6836aa1670fdc22050b18d2e1b02857cbef09aa2a72856c6fb059142ae21987e98fd2207a7a2c2ed1e8942a608b8306a14f3f4c7e586bea14b0d4c375c7af0dd5) (ReplayFast.packedGroup 6 0x31a601e87ed0a5a0f643ea877718ea081c8e88c2698a311946288f9b19a531463f68c870ade15ec01e852d07b21f5439b8c510f9a1c844908243041a15f4301866b0bc6334a628c04318a215341119119048630d48a18cb698a3153419c8c6888cb321c2328c510a9a0ce40218c6984ca088a630c70f1ead31462468c5b007a14b41ec87cd0e42314412b8c7498a3248489e446588ca097c61ec261184511962968921091a44fc62d441189c613b427784a708ca2f942348bd10a0a18d42088a4717d202040f1870f1fc9306625391b922e1208e0f788231eee213260bccb5186630460179142980f3ddc13e449f9fbe127a12cc25b0a5e0c7c789800b04b1295e8a4845a926714bc12b865b20b20822490c5550aae1fb63f68cc0916309947c5487584b60822419c03d07b21f2c3cc810505de436c5654817a2220822409c7cf107e170a3f6c4ef1f62321a399c22b0d733bc4397469b8a3a143c2f2465d8dfe0744164465b8a5e095c8b245a7807e0f622cfc5090af915ee19e8c5a89e31974419857a896b3ec413944af83a2071407f433d890e0cf2256c6d509c112ae61e91f9188d10b60f9852922710cf637c86f3067a1b6419e8ccd0dfe1bcc3108ccb085a182c669449b870a10de0b08ffd077d10b62768f8c881b33cc2538cfc867b01fc62d840d067a10b2206c40d085b4464621440d98861bcc37c86d7081910ae284857a881b0ac42f1840d08b2050c05e440d8df21bcc19e86d718861bfc37982b10c4e178a03fc07f23f21bfc0e882c68737406c3e543898042051a0d8c2a70536325a0c7c117028d031e01b852f0542095c103407f818e121c03f414f8aae06c2087c52f1e5d042e297820681fb16bc148407f818e3184087807f18c6108c6318097199a1bfc0e886f3038a13bc07e407f829e317401c8ccd0a5a0f643e687210fa220e43ea874100f6042c26684ed09de12142398c6718ca18bc03f85790cb6180c359845b09c203740c2809e80ff317401c852d07b21f543a087cb0e3e01ec1e3810b1822138c3438685183a01548ce83e9085a126c1c4840d095e12b449088b1146601fa0a7c3fd18c6108c6318c1d012e07440e284ef0969043e62f810f07e63172087cccd18be00e429684ef1f62314408583d90f9a1c841278c1d00a6457c90e80e918c5031e0638c5a821713bc2ab855518a23ec462f40eb953a13445f740c7891632349088ccd0df21bcc23c8cbf078614b401c80c701d633c467a862f07b21f2c085876b03de07cc0fa8c7b192a328490c86d319e61aec499410b89de155c2aa8c891f62339a075c039199a14b41e1847909c613bc03d810f183233fc08588750f961f543e6871f1de21f5c39b87210822103c255826101d633ac7d891a1191503ae2aa8055085603ac1f4410f8072485c8b8410b88f230c2063c0c708f2331a075c57f00e21a0c342913b21dd031e2828501191a484465f8039199a14b427184ef07b21f2c3ea87f90e82053c60b8cf5185a031c234800d0016042c087920b0bda03ac6448fb10736063c21b80df22be028412d8263052631ec77d8cb0886f1fb4219418f8072063c072809e8737110c20240eb8f963bc407540c7807214b41ec87cb1de21c7c28084ef018e46746738fb1191206c602980eb84a208aa063c4a90d36305c01c852d07b21f343f887cb0faa141c1e184e3018e06c45ee84610736032403c80ea873713bc230840d001e339c0298fb1191103ae2f68c1709c62fbc3418685105620b43f581bd0b4e10cc075860908a106c63fc85050216119c0a68a48818f17b4254869b007214b41ec87d110721f543a087cb0ff21c7c28284cf0cb61a0c3428827105620643f580c7086e13c424d859e818f06c4063839b09f513c63f581bd09e210ca2cfc5050a0246ca206c46107ca1c721cdc03909a2111c04f414f991a484465f8039199a14b41ec87cb0ff21414280807b0b361694253920f08c611a4005814f1a0632646539219190a30dc3e687210faa1ddc39b80390a5a096c20688170afa1ccc038870d071a45320a7c505191a32fc01c8ccd0a5a0f643e587f9094e118c3e687210a02053c1cd8c27081b14b412d857e87371a1c1c4c4ed17ca41cc523414f991a32fc2828039199a14b41ec87cb0ff2129c2318469029e1f5c03d840d0f9a1c843e8881310721f543a0850107363f6c32d85790afe1ae42768c0714ae13542228389206a01b404f439b999a1a1434386830a0a129c2348101241e326c6368c1318de307c198859f048609441cd835718d1326e2768c9b1f1e061426b865716ad326e199833719352fee19b905a8b3f167c27185a31056201c41084a700f613b4277846308d2002c0a7810f09460f8420284430e6613ec7f28bfa8e67063c0728733013d33b627691d899c3045c1864c8da4223334680921b0916025c670852b07b21f343908c8d03a207142778c3304c215f467683f719f203e47ac8f7899db33349088d010a56323467083d90f9a1c846198ced080a015490ec4ef22be15f406e860308b5486e01c848b19c148662a482ad217d323627785570aaa32347d88ceca42f1f5c3e583d8a42b1d043ea83d8a42716bc2ef5211891a316a907c4a72311465629d9194a41b13b42778f5aa41713b42778bd08e671ccc037520980b615641f344b581f203a44e4407f83c6))) (q (q (ReplayFast.packedGroup 6 0x28643de81e110c1194e9078653085624ac6ef4f01857a09ba56dc2bd19d524ae37d85110a1e1bdc75a8e5d0d0e097c4938217042a2d7418b83231c8a369c08b8ce1061632647d5492795e60b5456d46538856377c2a68653042a249a329c54d0ca5249e75a8e5d0d0e20ce58d8b5d070a286a329ceb51cba1a1c12f8ab2885715bc4198f0122760a64215920b1b7116fe05d907d017d10ae41982431e0244ec2a7854d04ca085c10a85bf0dee1bc436a82a522e210ac8a690868b7f0a64152850d0b7e45c461e8d23227a38022dfce23187a35ba215c60b0a4e2fd4493892b16b616fc8b791931d1e383432986570aae10aa907c54d1bbd482e15e82709e033c0441951fd811202ea780cf011bbd47660df81c901ed470e16f8af6a29b143c37b86ff229a022405f80bb057e05dc07a83b320f60d6408d830aa29b0ed45fe817f017d3c062a7836d1e0120ce419860b229920ce4198ddea37f00cc8dcc053029e1ae403751b583d6068a8a6cae7164e0b345d448339066182c89d829915ce093c1308d1f057a348a89dc60b164d20ce10e854f0a4e3a346d3803d07b21f2c778914d0a9e3a3410e8da7007a149c2a68eb507b21f4441c87cb0f32334466785e9044e44ec89c8e450c620c740828832a36700f43188f66a34f053481a514da29a385a8c9c6110a4e001a8b7c5270a16383468f80ef1e5e00cc3e587d50f9a1c7c39b87210c0245bc0378e0f009a0fba8bac6571679001e2ab857d105e20d477887d3000e0f62419cf6705e20bbc32f86850cea20cc34c86eaa2e718c408282f0a277143c37b82bd22760ed41ab832f023e0c2a8b8cd6f1aba44f46854f0184863a34780913d1a8145968e083d8a27b155c89e51619aae0a946ef514d829e35028a4c32f0765087602383370439450e0f580f694db0414536513f85b22c6289ecf2f00a645fc3e550878a4e375c752854f04ca3a147088d3b0aae216c843906ca2771bdc15e83b0a273143c28583572336006c18746dd83f21b72768c3c31da1444601b91b4a1fb14b48be4789878e1e22770c6491dc143c67c890fc9fd7078c7f546ad8dee1ab20afc1e302bd428606b90a085ff07f417f4b53853e2d4a7b1c51f1ec543562959174893f054424f50ab805a469a836c529237d414626790d48d871c1c3614c9b83ba43c22adc55b19352efe0ee8bbe988314ec620419789a2065a43ac52f10e9412e01b9172a03714b47f4500180720f6227bc4e509ed3f7e387887a8b4f14ec2d34c9982aa3262087c031021d08b6128822c9fb717d48e14f79807e464a7bbc1dd209521360f9884c8f931c5c3e4433d824e0cf27b8c0d11ee12ffe2298bfe9e770a547134f2f8a5a216a78ac04520013c4e6e6825304be346a681cadf088e2b92680c4b7083933e62ad855d0e0133c633a835299d709b42a1827299cf022404282c6996f05e42634cb58df61bdc32685f0993716a429e8524993308d41b44c9784ba373264ac1eb019a074a115c5570455323627780d103a5322e0f08160977f13447e9495183b607940f08950975f07a40f08a5c950f2ebc2688a8d088a2a1a5d7cbaf088a2efa644c2ed065532062db809309ba1072634c5f90a49314606284490bd610d2620c03f23f930f6044829098670bcc1d981c706c5065e0b681dd032d308e0ed905098370b5416f8998982f1c3c8684a6f838a072c26f81a494db18c417746358e1e078c83690ee8aff0c9418e8c6c896313b42688bda89330abc05d44658c82465a208c6410cdd031e01d8f15041101fe2448cbf00fe031c1318c26818f01fc2b784110af6031c613441180fe4844296803d07b21f543bb846518e9031e01987ed0a5a45848a1407f818e01fc121825718ea0ce41cf40c7987a01fe03f803f082214b41ec87d50eee12640638c1a893301fc01f852d0fda0f643ea877712421f34390857d040e015416b915e80ff10443f6852d190e15bc03f8c3b188215ec19c8265007a306c1ec87cb0faa1f3438f87370e4231a203fcc510fda126461189210a5a15bc03f803507b21f34390857f0afa1c343ea87370f961fe43eb871f020e193c02a919d22de0fa48af85eb21a203142428863182e1fac60c843289331fb4490852d0ade01fc01a83d90f9a1c842bf857d0e1a1f5439b87cb0ff21c7c62881070c9e138c5368c13183e01548ce8f3b07d2457c2f5815902b6126486880c510ba21943b18827096218d42344a6d8fda2484296856f00fe00d41ec87cd0e4215fc2be870d0faa1d0439b87cb0ff21f5c38f8c51020e049c2088c87038a072c277854d0672099410f829318d2121461981a5032230645368a6f014e17ac22290aa98d324842bf857d0e1a049c32781c50396015479d916f07d2056c8688863090a20840d284fb14de04b45604c5188221fb429684770c9e24842b78c4900fe00d41ec87cb0faa1f3438f87370e423144634857f0afa1c3461880551e760fa487790d110062172634c47704c230c2628c56f00fe00d43f6852d07b21f5439b8c5104c630c2628c035228630c2232c31f041110463f68411242200f423b8c310a5a0f643e687210faa1cdc3e5871f12420154130916f243a33da208d21118a21194634841104ae320a208c03d0fda14b41ec87cb0ff21f5c0838c51191210442428c80882313b48958c7b18261042644cc5104ae) (ReplayFast.packedGroup 6 0x18042a38bb2966b284458b8b0116262c6c38984450f5d29de0ea8a77166a2cec2698861207642c292fd25f13ad49b602a926b9f3e275a8b7cefd02ad2b6e5e2916f16dd19b637f86fb06d60eac0e945138cea0e0434642178e262b6c27d40638a26085c03181ff0b1e09c413a822f07320f761ee866d0aa13ff638b903482c73ff40b15269823e074a787c67502963c3a933c44521994996018810f00aa3cf2931c73500dd49860b28f0d0d11497e4178ef123794976386887aa4b745fc3b6525985be264a4cacb1305be265292bc6f70de21b628dec5592379491e17583b2a27f2c0416f898e80c7018c10b913f23251ae635c814ea22f07ac833481f83b62182406c80d0f7d1cce2228aae8cd300dc8a09117040d018e8c98217043a018c3008295054638b415e80891c2e091457380dd0bd20b540d78ad714d21c4c0ee8d410cd2133427c80bf103e01144238e8d237e184a334c6f70de21b6475684d515b906be16a924680c708748c980cf042e0a54151851103d602a405781af015e07ac06780dd0a22143c28686f70dfe38b415e8c3d1c2e41ec0bb82450766046c783804d00c63a5c6a0855900621cca0d7c6ff1dda41ec0e9903102e608e401441678dee1bc4334416382ce06bc0b1419583660652874d0430d3243a289fc2a3054235f27e5c32518811b0e26a8f771f961b0a10ed20b043a2ac489f899aa4ab1c243ad52539f62017c1615251a482493e16a82d7138908ae778822aa0531c448144b47a49e2d745a38381144d493e927838d06ea28c2927cb8f06e62982926c9871302492e2228984a4933b6c73b860b1ce9491e569844515ad49169228d35049e3472922c261049a382a493c927059a0b445e4502983c240a2921c05b045549064f182d31791482e905887705aa0b5c4be4f6b9ed601d2917c061245d48fe2e08aeaa43f02ec883c0d3243d1de62ab814f0ef215f25d9cfb1080927de38881e1220d1fa64e8859f85a62ecc2238bc282e3155c2cf412f8cae27dc27d410385a62f0c5d98bc903ce0314223870f086a1fa427d40818cae1c1406284eb03be1a24431885d0ea61fac0de9109104e05840b284330206020434b812d025e01a40b88722a47b2d4416989a8a477078c33a814b0e1e48ea905d20b10ee261a91dc4fb103a48e63a887ab10be48e28dcc02f237148e66788161063a1a22399c73300dd48de38286570d1148d633a814b1ef548ce38781e309f548c61b68397167a2c2c50c87110cea07841df87c10f56217c86d822704e215bc3464f3f8d2e209a3eec7810fba3cfa917c35d048148b602a915ea20f436c88383bea4570dec507522987fa03fa913c0c910a14536387914ca3e70efc8f987c0a44b0784806522393f20b6c508522187260e54554521f81120b0a53bc1eb14ed48760968fed9fda13ea90dc5570af948660f4900ca387045c185498da38626328b8c1cd01ed45767e68f499e921f22806c717201a1f227cfcf9f00dd3ebe58d82db156530ce300845a95ff2c6c579c2df13392b6634e8fae959304b4839465388aa03fa215cb1d05be267a125c24f01ce46fa10bc6f70de210ac329821715e60a645648ddd1b8e36e429f86d5057a2bfc67582991b720af46d9824b15cd2b2614c82a50de2143437b854d0a861b547598e5b1af638ac61e82bd1c2a092c57f8ad9159208548b84ac99f0e249c1bd8c3315912b6656c821522752bfe675915c95e710ac329821715e62bfc58c8dc7167a0e4c50c514da40e13ea863c22f06d12cfe57b838d14212bfe6ee858f12552bce37886f70a9a1b545798b19167e2cf42a1854d1cb63eac1c88afd042a2ac2579c5431cb62bcc8a68b1d168208541c38afe95e7153449590c7162208547d58af8842f085c29f854d1bb9029e33a868c8147029c00180a2842f085c37b86f10daa3774579858f22ba485e5d4920f859a2b9a7e0cfc107b5482e16982cf15b1457616a85c105a22b728a6cab505b62c72579cb270c1a25de2018dd6843b08744c882db12ed24ae5798b10843b0b7416f8aa8842f153c2a1821d0486099410b8215229a3a2c70a8d3f00a600cc14c8e2b054a35ec293892b1d4603bc8ae514d8dee1bc436a914ca2eb28b427d514d8a863acc10e8215229a2cfc8ba8afca29b153c2a1821d04ca090c58882df1a7e3854029852722be3a2a495c50d229a30f210ec5430a9e143410e9193054a0a646bd8eb31d1636947158f87187a0c4419783a11c8618c4082892b05e1464e5888af3164d194e2158652a3030e54508516f8e1a19d4424c6130d1a217c4245087819e0b0a780c2d115a12bce16d8aaa95b7207c4238612925746043cf46539d62150c6ef442b8ade10ac329860b12560a6456d854d1b8e36e412f82bd04de2b9a56dc653085624ac14c860b0ade2b6c6f08dc71b721a1c12f8f0115e52b6e3059087042a2b6c8b79171a2e20e1c1c28a60a2e32d741c98a26a2df2f245a8838d147d2b6e843829915b6387289ec65717e544ee5e58bc90cae2d42843c60b210e097c56c8af30726281a843c2990c16387415e8e03049e2b9a495c60b163224ac2a68dc70a9a15bc12f8ab104de2cf41bd822f161524ae30586f116321bdc2f486d5167e2cf4305892b15623eac57e82151bc21a1c6e34fab8cae0e1c72f492b8e160ee4305825f1956397c34186b5104e)) (q (ReplayFast.packedGroup 6 0x31a2215c42b0bee2c9a582c2fb076529de1c2843691df11ac65b443783c210da218c397086123b642f84a10c9e4342218c22f086123ae0a581e306e6487221bc12d086d1d5623584c2885710ac50b80630eaa10ac58b871518362ce45988b170726078406786010bfe17ec47788ed11d617dc37b86fb161603fc07d81bf03822c3c5848f53160a18fc87f84cb1ede29da587c22f06d6421c1808c3c96172ce458b839303c20ee430085ff0bf623bc47688eb0bee17a437d84030bc22bfc5848b050c7e199487f848507322bec59d8b0f1ede43dc8e58e7c960b12843e083be95ff033c117827104e60e5c7c28eef01ee004c0e0903106020daa50ac67502960e4c43d8f01044e217481887a7248e0d4a3cec64f0c9910ae215879d0c02111450a479d94221e7450d88a786f648623ceca1100c617fc2fd88a70eaa1e7458149958dee1bc436a479d8df608bc50d921906da2cfc218c2f706c910ae38986010856239c2188611088a2c4c5978b05014e1dfe43285a38f8e1f22218c42b11ce10c490c8b1a8863078c586881d10be10ac86788e70eaa090c30085e90862037490c85a28863078c586881d10be1eac40288190e26239c7f684e5227e10c41de900b0cea48ec0538cf10c6a434425188270aea490c082862f0efe20e43ce86370cbd239e8ad911c88632bfc89f83810861222e7f68053103a00bc42f806f0d1a08ac397478fa01618b68dc80a68b471c4c1708b01166a1e3c3a980a71de24682218c1e30e26139457f8995227e19d49338445077a052c586900b1fda207440c81f10fba014c017885f0fce209c628843100de029c344862d0b46222c39785750ae21daa215c755045e018c37d88e7211a0d9478581fb057e2bdc215826d1f0a03da57bc2f705e63e44012903088572bfc59f842a91cf1d5411785fb0bfe180403186f706da0e5c21580cf210e2bdc221844501fe03ec47381bf252630f257bc39706da1c4c57b822f019e0e5c0f580ff01ee3e144544af783c62c2c0a68fed15ee04b490c8a7295ef486457b4b0ba4322c52215c7550c02018c57f8995088a48640f18b0d103a217c4c68713162a053431a867321a23fb422e868d0c9e195c093812d0ade10ac539827109be3bbc02484968c9707f41e8864b0a4923a68059085014d22a62018270914f229c454852491cf239c474852491df23ac476852490130bdc1b344a18cf6054437b86fb100a1eac25047558bee488450c8ab1166e2c643aa8b0b167a1c5c1c781e324fa1f047fd47558bee2ccc2fb8a19029a2c6438b8ab1071e078c031821d212e23bc7c885ff0dee1bec2c98b3d0ce6488c33282f70c9a1174877880910061d5442e816504c21a32911cb1914322ac41c7839f043e3732910d2230c024a5c16d8b171626078c3898445162a2c3440e885f163648842bb9290a52f488c3008aaf155a1114559922515514a561fb80fea5270c041d9509783f607e4843468f83c62cb440e88050ea219cc0a684a3219205841f2802f00dd1286250909708ba0bac326468b8d1e1b8434552918ce61a32947c5f7251b17ec789c0630bc1325e64b8f12a517207440d885f108a1a247ccc6e31f314a260f580bea107420c360528790be211435e52258726489235ec6570d7940d63849034967f2cfc1c9838714194a1622c858b0c4536de130824d04aa36da941c3852431452e28489d6a027137480950a5a2961a227f5c38d0e1e3faa596c70f09f52c3e1c68b3b0e0a2cb45878b0909d61a64176814b2149018e2fb8062a50311cc265527f82a2128293ec14b0ea2217c0b28261014d46e68dc8fec9fd7078c27d881b1eaa04b47f68feb0366039c0c947618ec213e293dc22f04dd43ce0f181df13091af635e86e30d111f763ee91bc8ea7052c38690cd21a618443a98863014d1bae1de867b0dd643ca93cc95f05a628fa93bc39306f22e3a798cf3102c949d626a915ca4e70e5c1a3520f888a3ebe0f182169e030dec053484f845e201e1cb826e80c7213c780880700c6483a780c063164d24ae1798fa4909f018c5d444f3829633c2031c80700c60b544954063900e3c04403860100c615142dd85e915523ebc5898b170aee1c342228613109e20842f186011626111437b86f109e6133436b526f93660b4c5b84807900e018c2a4853d04e208bc30085490a7a09c4113827506da151c7d8926ea4e31c5c802d0050f9149be20284432076498c90c8a5b13ee302a931cbc9147e2f0c918c70f201540ee5b88a31244a2e22805c1e30f5d2c3638984fa89e71c4c279475b8e261d6a424c70d1091201e031853d0a8e18042a4827104ea0db41178b0d05aa2ecc11382430732178c5b48bab05aa201c51d482989be1b5a403c6b30622110c16b82d5100e078c5d348078cea436c3d3885d0e1a1a243d583bd0a4e17a43d78bb109d620a4316814b21b61eb43a9816502c200bc33a87a710ba1c3434488070cbe2edc42c84a307ca498a586c063161a152429e8271045e09d458c923107312c3681d844300c6152429e8271045e18045864c8ba01643ca586d26f0a9214f4138822704ea151438a836d073249c459c8a1b175e2c3427d814b103a1d443d58c8b069e049c1758344a4e31c545098b2503c213ec40e87ab21b62c0a937c5490a7a09c41138b35962e28440f18b34a077018c2a4853d04e2) (ReplayFast.packedGroup 6 0x29521f1c5f70df6110c1f188a714610f8e2188a27070e48620cbc1af0206033c3bf85f70bf6180421586f70df60f8c5e489270c5a49dc34980ff01f606fc0f5809715461f243e2875f032e30242358f5309951a4e38b8f4903c6110c27d462d83c610c43cf8b5d08860e1480643e387c606bc3bf85f70df61a4c218862d070249dc5b8462d8df60f8c3bf86930862090c38781af0206033c2fb86f70c5a03fc07d81bf03d62ea45be86c3220e02fc50a821312791b0e11389f68c7f18fc08c83448c5b03742218b7d03c62cb440e885f0e1e052c3d7862d21991a562668f4c8d2710ac0d785f7242d167e14c8db887cb3b747ca43e3835e040c3bf85f70bf6018c37d83e507c6110c3cf80fb07323e1413a826d0ade089c7ef8b7c87c717dc1f18b47073223a481d43e38bf61bec1f143e5835e17dc0318f03073e087c64b8ae6835f10ac16a8bab08560b540d78a3a814f15bc05341af835e1c4c21582d50206033c3bf85f70c02078c1f284430c2211145b58381014e03fc43181bf03d620847e984cd1e9a2a1a1f2c1af07ca10ac16a857187022da21f2c1030c02037421582d105aa06bc1f2877f0bee018c3c7859f0ae210aa315c2fb1da915c618882d501ba18ac37b85e90d2615c45d681e3165a20743d588190e260b5427285c120a23ebc34a83bd0cea052c3a987af19e2209c7f6814f020a1dec31b469596da15d626d88ee8ae3078c596881d10be1eac40c871309ca29f446488c715220ef433a814b014e33c441391091fda15c42ba81050d2a460a349c1e3165a207438982d50d262dd44768bbc8d27078c596881b108a1c4c16a82d10bd2170436184d520a2193c36087dd0d261d4a3eec6f70df62db45b1846b05f619323c7c39911d22da21f2c1e3165a207442f871315a62b1c4fe926702961e3a0d7c42b05aa0b44081877f0bf6018c37d81af14020f8e57f84030f3d06be389842b05aa0b443bf84e50c021bdc2f486fb03c60f8c21882f7035e2cb440c83e506da0d9440482bd038e2b541db86730c6a2b34884845d15ba1e76331864c87cb10ac16886010df610c40d782f70e260b5456a81e3165a207442f86f70df618d43ce90d087c710ac16a81030efe17ec03186fb07c62bfc2b7879f08862d341c683e48f3f033c07f80fb03822c3a1f2c1e30e260b54596881d10be1a343398ba287c710ac16a82d10bee018c781839f15760e340318e5b0c162c2c72e41038bee10ac1f1924107c617dc215927907ca0f8c08185f70c0210ac905926f07021fa447444a38702078c38787dd0f821f221f2c3e30efe17dc21592790bee10ac37d920b086248f41c683e487c710ac927842b05ae0b544ad83e308560b5c16a81030bee180490589bd135a111421ac38111d10f8e21582d705aa256c21582d705aa0b443bf85f70c0217a437d920b08620f8c1c689a2820717dc2158435248210d43cf918f04860db43bf85f70c0210ac93781030945167e3318b1282071c3c2fb86010bd20b4c0f3859f24c62cb440e8f0102051f760a58675247110d6215924f0e2610ac16b82d50f3e463c121836d0efe18042f4895b135a22344de889103c6052c9338445165a1ebc7f68053103a206401787ab11da1f9c0378cf10fba10d4397810501911e7e2fb842b24a21bec8c7877f0862090c1b685f70c0210ac2f483e324f20f962fb842b247a18041f284a393861fa490c43e583c61c3c2fb86010856018c169859f165a3fac40e8a8d10be2ee4868913b16161e7a1f1c70f0c560b5416b895b111a26f44d1889103c61114596881d1032201442f87e7137e19cc0a686350d1e128c86890c91fda041c39783e307ca196401787f901921dac38e8469081610ca3bfc5f70856018c8dc8893212e3e443bf890d111624b416a837b120124b6457838111f9222e8dc8893121a1dfc03190971f22037412185f70c0210ac445892c921b018c44990971f2217dc486842a929b19ac36a488b8e1e0b5448588af11fa11140f18b2d0cea052c933888b20151dfe0318893212e3e4400b80cf0bee10ac37d822f121a1dfc1b2826d15ee3bba3bfc22f002e17dc300842b00c60db41cb8eef0efe24f62b78270921b246416a894c8eff1c3c4868915127a19cc3bf868c921b1c3c16a890b115e243422281e3113f2cb43399206912717dc2158063113e3e4421585f71125227e44f889d05a6244a44fc2d505ae223a449c893122a0b4c44f489385aa0b5c44951b98bee10ac031918f212e3e448dc8915059a238a8dcc2d105aa237a8d0c4cd092d463e2fb821ca16f07ec0fc81fd216d456e0ed83bea27f1b442f2511d83f207dc13650cf83ce111c27d4195825a075c1df87c10f8a1d443af8194a10b0e145ae4ffb8dee1bc436b4fc39eba03ea634c709025a31a27aac1cd01fd28b61c990c30cae463a474c1e3165a28b4474479d88ba1e72780c8ed0fb923a638788e896631c140ee8b308f3f1bdc37884df0cc21b4a349c1e309ca19d40a583bd0e1a2cc426a8fd3103a20643a887ab2212209c0b08cf121b61a4c094802f05e2014c03787350f3d31a626a8b3298a301040a34c1b8b52177a59dc17705e60eca59ac1f903fa0d92589c6f70de22c4a599c1d71fa6207440d87511eaa06560ca81609663135432b8b2fa5163f4a58ac7c50ebe3f0a589c6d5161716a42f045fd8bfa)))) (q (q (q (ReplayFast.packedGroup 6 0x184458a82c3165a0ac470e8d2b1caa396c6e3884d00621e1c77a87350eda01bc10380550a76394c1fa8e50965b18341218edb1cde34dc7108267109a373c3c38ef500621cd43b6806f040e015429d8e6b07ea399a58ac2bd055609b2449c4f9143e2d740678baf0bee040c37b8b150586089c59680cf058608c484b8f9d1f4e224c8ec4b2da43229746058b8b173e2ccc0a582ed21b21f0258ac4f9143e0e645ae8baf0bee040c15e827f11d2495c2669271154229746058b9f025a2c5459948e9855a09b227cc0cf212e17fc081820d11d213e4221902b01f602ac5b982af058608c45964b738dee1bc44a648e98206083406790970bfe0db447488911a92198c1a082fd16c20b0c1598231203d2d8615e826c89f313e45f74b2d92622c3e37b86fb0052352433182fd068a2a3e08c864c91231bdc37886d502ce198c7c844f98e2e2ebc37b86f10f921f1441084f9099a478a3adc6010bee040c448822f0eb627145e28bcd17922ed40679087088a09dc13f8b930f7241ac54747b99eee1ee4821475b912218042fb8baf0eb6290480289df13b2255c8064a51819e41aa3adcbaf112218042fb810314821d6c4f189d912ae1c545c2475b96ba08bc843827704fe2c3c1c28a6114a22974222875a961f2ebc5fb90af161e3c6c5b04a41845e040c106839704d9224630085f7020622445ae8a1f165a27145208bc516e62f245da80cf088a41ac5e28bcd0e1223ac5474b2d8c0217dc59689df13b24862596cb2d200b033c8358102965b2ebc30085f717ee1c2c43090af0f8a20848288bee912318042fb889116593cee13f8bfc970b277c5c29004912322445d580cf212e040c10686010bee1bdc8358d4f0a2214f479d8275057a08c41b682b3012e407c587817b0769224630085f711222cb64e289df13b2256490c4ad582fa2b52481c55916592246081820d1122240c79d4b0f975e2fdc38590af10c21f14410875f161e414627c8bd797ae2fca587caa118462e7a448cbab02060834448826d12070af415a48e9920622ea448c1030bee1804067836d04d2421c13f9163037e41ac13b8baf0dee173420180fb012e22445f988e90c1a2c3a5b0c70b10c21f143de88210f6213e45509043173d224690c889115422e7c6078b61166540ee2a28410825f1c3c09750338e1e45d460b5015934e26ac4b392751345402e6788feb83660e9a7d7c6572186461c3454b49969235a40738d309f3307ec0fb82b281030e34339814d0101201e10686f70dfe1bc41cb8a391a92156c7d488069f2b050c0d54f378e0a3cda7abc12d02960e04176816b01c613cc37391bb0f511d4e3a990429eab198c1a24f498e9a20da79dc27104e608341cc4b758e222dd2780c08905693b9e13a835d04e13b7632b870503ca0e1c430918721a13b567cc923692db07840eb896c90bb217491b4d4f8b521772544c4cf1511352e6ca8e350632371a6a4c5a91917176c2924c098e1e40cc805489f8e1e227a601d17718a1255e4ab8c03138a0e344ad4c03870a0e1c4b0495796ba268c1c98956978319d41bd8a90936b112c5d44959936a25641c98381135926d64e2896106f226d2386c7110e1a270a5dec2f70c9911fe23f864c977718447ef4b89802244a25c2c9df13ca13544b94b838352121c0d14b758e0a2f1a481c91906f2240a403c20d100d2cb602d877c8b47078c59690cd104a168c5b84b6d89aa420a5b5c2f30509298e2a285dc9473198c17b834093eb1bfc08d92688eb72d7452e89f514c61d6c51c4b63841a0ae25b0d0bb0f792cce38a83be965f1c441df4b0f978a303c5cf8aa1161e1c2c2f94b1389a22e92474cbab11d22a72587d0af181d2c366eb8e3d06363a9a57fc6f70de213648f1434f82960d3a57bc4050ac60fba56ecea50c163a8a56ccef104592b5623684ca959b2b34308860b1a952b366a4860d1a9d2a8e068843a95231c448f940cd819a019a518ca3106f628fa546d277223d2a2e1c68b30950f19cc33a8b8494fb07a40ee81e313d5296e3898b32944f07048b8401d803a006400882351dda019a50ace5f1b2a0c7471a4a07952213445e049fd8f461efa4dfc6631f6d26f664c8f62928f07f42928303203d24b60e08f54924f28f40eb8a8a886f053421b490d856203ea480cba9174e11145d048ef97922f145dd8a8f16e61c4c0ee8c8a91db19d45c148e98e2e45747ab84cd09922fa2464c4d317c9231e299915e914f076c8ad90790325224e08f901f0a3e0c2a448cc0b24322f22446c5b10835222e043808503a5218e681897e8fd3066405f47dd88b240523d7c1bf21011e7e24186d68f1f3cec6eb477f890a11cc65a477b83c60e3434a47539dce1b02361c4e515b22efa329c0d10ca51af62678b568d2b195c3878b2e8c5b13440b68a32820717dc08186950c5a296a34ac6c30d7a18b40818063212e17dc4a386948d8718b408185f708562f0c16989dc8d7b18b408185f70856018c6058947128a30345e187051f220b341c981e115e20efc3e087bf108a3dbc42f87050bee1bec35e8b6108622e244768c028d2b43fc58946938bee2c2a316c42b02060f8e16a8ba6835f13ac884419783ba05ac58687b90745040e2fb85fb08561bec3bf8103019e06bc0cb8a610e1e28fc1668a0707c61e7c07f80fb146206fc0f5809706f627cc7ab915d0d2a) (ReplayFast.packedGroup 6 0x4242737c18320491aae35386ab0a4938862fa8782887f034421f44638a6e118a6ffc5150bc12fe619190d489cf13ac27484e517f1118e1ec87fd0c5e139c27484629beb021404587828fef01bc39b87f68c7318e41774c8b8092153c7774bcb83d249c25e4c5d120412ef62d785e49727024c8d54b8f80c63baa5bac01523152a1e2fb8f09150e0b1257fc64506112bf606b82408c8f1734563841a8c87191c321870095bf46b42e68ac781a60b1a543c0d305212a0631e863b0e0128ae09d81411f9d280609c813f1f9d278e3e087c5100a208487c90cf13ae3be441849d9841a0d1a4dfc5d3191526361f090c080eb083413a40739e9204da000c075000201ca4b6c5ad083d159e2b38700929b07e41654919931a2bf248ac9e305a62cf2477cb1b249e2f22476c5b3082d23963e087bd0f561ec47f5835291c7137c36d48e18dee1bb431048df8b0a162c35048db8dee1bb431248bf899a13da457c5870b1a1a8203fc07f1999229602a860b0a52098493548938a8e177243ac7130e122f2a437c5bb150121263878b7483bf077c4b6480986664752403c69f137d10c633e843089e70e04279479d806221d2399c535209515d635385748c571aa431546a38d46404a368c4eb1fc91b0e36883468b632ef436185b117551b0e1c88395147516c61c78a4c8b472c7c5928445164d15de2d884168acb14f42f045198a7641da27cc733156113d62a480c089432b7c5734197832e224c160c45901f5065e37b86f1129a224c08181970aca086451380fb0886115437b82ad114a0b0427c81f70bb61bc425084cd0dae198c28c44a189f2040c0cb85db0aca07dc156889301f611544528219144e20248ec84430dee0ed416086f1019e146484380f720d6198c11381d50dae2bfc239879d05d615dc16d8bed09ea128440e45778b7623bc4ec8577109112863d5866307720b6c38b84a10b4629841a78b8e8b4716ec2f48849150e201c13086c306a2168c51542c189f220242dd85e910de0b02452c1030aca224c07d84550886289c0fb85db0b76065c27c85e90df60db419c832f11da0e741b5823908e62e4c437c86f05b648645f6486f923222bc2bb89148acb13e408185db1e06065c44982b3057a09220cbc6f10dee065c4a642c18df615920cbc4f90206065c10c88a51126289c404866b0581202637d886910de159640483690aca3e8a160c6f70de2040c36b84cd1126065c07d82ad23b222942218a270b52086c0fb84f90dfe1bec2ff90870582089c0ea88bf090e0d0c17588db0a4a202457284f5103a1eac1a79219158d236e47288df244a2382452c103032e086c0fb889309f20ce419788ed01f6289c4524519a10e14647c848bf940a486450048a588861bec1ce836b047211cc5c988e511be238491288a4832f19ac37b86f10dae224408188930572224c08182b3057a3e648ec85db09f237d419891b505d609dc07d844304fe0e7417b8f9111c622fc46d819711c137d64498a2709f21bec1b5839c9b8314bc02a8b069b6f2aa44fc839315652ab62a18f028e671ccc5564adf95ca111456f4d49810644da604d02d2329224e2fb866b132a19ac60484f91f361bdc37888929a6337d44268dc098134a3415790870cd613e437b86f10dae3e6c6044c0b84720e72604c487175f2ebc1ce4c01820e47fa5e6c5371bfd1e7e37b86f10f3d2ef65018ae907262b425dcc2af210d2ed61a38baf86ae0d125c9c6f70df615941208bbd1f212e2e0198f66970f09448df4b0f848e2c3a5c2c01523212dce41c8b2d8c5e197a124cdb71a7e345c1248d1e82cf1bdc37886d502ce198c2f84b159cea38241288d308bf317e47a78aa2961f014c583c0311e7a082256dc85b00663daa550c03d1ecd0a6e29c829a950314cc6f64a7d9a823ac46ef8e8d122300cc797902d10e913e637884f90dee25323c3c787122129561c98a4891cf239c5084a4183ba40ba4f8c1f7042600a2493c8e72456286a488ca7d124d242e3398b06915f242c4578915241e2442476c6f70de20ce436b479d8dee1bec3ce44f98b5217dc27c88a9841a08542f044f989f24a3c15982bd115203ea424c5f70bd22124476889f042e2ee2476cadb178521262fb85e913e2085c424867311d927c65438a9091ff14ec88248fd86f60e4c51744f9a12e17fc06e928f041a02c405582af210e089c1178231161e27c4221840304ea0db427c88ff115e244460488fc91ff19ac37b86f10dae1334243834505d624947e6881d0f5623fc4f9c67506a127c628f802707960f3410687af080a3e74134830f0cd60d024ecd26316e1228633588938dae22462438346894330045c38a5506f21282334c6e307510a6e14d8668893b19cc24e480793e613cc540478794fa07840ed89f08eb709fc15a44f99756040c27c8a5113a513e63ad86010bee040c27c87871142277c4ec880712ae4862403c6fb216e201c4484787845e1bec85b85f702061bdc37880cf210e09fc52088930f0e110c49680fb17e60dac1578ecd0daa163c32091f7004e43c2449c103045e421c067836d1e162c5407b4787820608bc843827f14822d7413b86fb175e17dc90c8aa114ba302c5cf812d0e2a2ccc0b587bd114e1ec404b83a305d6289c1b544f993a61d6c30085fb0bee040c1498243019e13e41cc8a1f1126110c07d8bf31ea6)) (q (ReplayFast.packedGroup 6 0x9c28f8511004a19bc0a388bb12121c2c00b4147804e1c1432b8909123a19cc8688a2d0e91009e01288ab121200945ae888516e60e4c47b9275004e230440e8821084e1d44402885f11ea1a5c26788f309ca1c141e08673029a305c90190ef252220ac86986550ca21022013cfcd099e49d447a84271181005e86187c51042005c46b84271292250c2678fcc802f009c1e5801707a206140ca814723411d2643287c70f9222e235fc0cf211518ce91b88cc8bdb0e4493a442789b642720ddd1d9236900960128924836f0e4c40f4025803e24d40db890924ea0e4c498401f804e007c0128017116506de013801f004a005c459893103c624d438486bf09ca0f2c1e683cf07a206dc3a78751100620749198fd30886133424b8143103623447378edb118a2334884842721f2233a0dbc9350d7e0c441e583d1214e18cc0a18497099a136c0db8673123906de443870903c63f4c40e885f0d121954328868d100a0f040db81bb21a6058420490ef123910260178553020e3c743a2871f0ff21dac23385ed233a43e20ddc14d123906de38481e31fa6207442f868d0d1220644058805104213940db87e7081205940dd814d0e911f9e0f187091fa620642728161240606ec3a4cf3f127506de877893b0d2e12cc0db882a881300bc328881d100a20841e083cb079e041c78e87450e921c7c3fc87d11f46119c797869721f220ac02a919d19b2102438e463383c61c241e083cb079a0f44441881b119e05348698161024e00bc24b84cd1fa6207440c880510be1f9c87c90ef0c661a24346855500aa041c32a8f1d0ade1d14202871f0ff21dac38e844310623e8c20580c90bda10ca319c6330ca21a22451c81d0ea2429c0b04825829a24fa35fc9350c9e1afc2428909104a232c1e783d124ea135445183930d221a5c26188b6904b0f3c1e888d709aa228c34886970986250a40dc673119d1afe3278485213a3dac013801f004a005c459870903c63f4c41287c71036211484e926912121afc4a1526983c62424873c393165d429e1c989089ed7133c48f48a39ed6429c0f188a28d7f1a5c38586be96e70ee448447e1884640043f0919e90832dcc420505582ee0eba29ac1ef006e01ec82a420b83de14d42cd90e704153cce01885351e66081a933c1972011499630d85e0a4c714cc42d51b1879a0f3c8d85237879a0f3c91b51b188aa2a8a85dc4d9236141060f584592081424685d9090a4b70d7c12052518df60b12927c18509c1491e0f18694a3630f3c1e891b0a4871a647f84941888e1ee2468c8d109a613544a048d191a6133c4684f399e72100c7ee52419dae3fda91ec143092d48ee30083cd079e036c2205239838e07040d352378bea10e284ec1792139354606d8d50a45714dc7f551d5a3aa2b92911cee9213548864e782d9174d1ff63fe8468a43b2b9c56882d51555458e8b18ae6a42f369c6ef83251d69483e36786c90e01481e2a291aaa3e737741278db2a3ab29ac93a8aeaa397115c3114ff189aa07747f851bf897e125a2d4c5a90b561c028ddc14b0702434a8a9c50b22a5458e3018af305be25fa4d1c103220924562fb916285bb0b745a8891513510b768dd89a305ba2aea8ddc2db05be25e28dccaab05a62b428d6c27f056546ae7c885250b5e0b1a8c3c9c513120b344ce433b86760e7a55ac5a90b5e4022532caaf1552299493a8ab49587426c4468ac2a28b0b6c16c89d095e726ec8c38ad095e314348a24aef95de111c5784ac38b9a0b1248ac2d9158523be4778915249e2bca8c8d09b0b992b767668adca31f113421085cca3172b542705141852e00e40769140a1b3147486c488f92260b74447518785ba2ea28c1cce70175001e2968006a2eb00e4296855722c945c6311916f820617948b1c7190c4d44ee5558b1105b2264a89bcce7017d3c0678082b8a2531bbc37d8626981303f404682c889ff14642d382d1181109ee01c807901421ce43a08ef50faa09ec27f83d8a23f3fd47d84f31829a3cc487c5105819e0b225a1c5af055e30f21bfc37f168543661418f92a01700b480550cf8b6612ec20e50cd97263fd420c48ed897623b2864c24100ba0b1a85dc31b064a364a848cda90632391a845c22f05913c4612d92649937123c0d34b538c8a0c3a33cc50f0bb919de3d884d50d3205ac82191090d823c4464d86770cf22d4a1d2c27707494216106875aa10708bc1cf417d82fa11b4262508183d6069a530ca8d14c11d8e1de814b0ec541e637183a6960b1aa45825077a1da0d5245ac331073d22ce45a88b3005141468289085149941461c38393144518e60888638a09716b420e437394762da41b98b4c924f45bc0e948e7924e239a763c5330a5a14dc7634bcd8a5a2f3281ec53d0bba40be28a850d0b2525360fd894ca05b0bd41b15025a0ca068a810c5f10c41404e29a8f330e65278e3e0885f100a1d441c982df0e1e43e40a69291182e0b64869852b00aa278a806c1f300f21c72805c0e711494016845885a9fd740047ec8b2c902f14e440b8b2c9fcb1c2c1c388610f824a1c3df4fa38c5e11a27ccc5472241217692d820686eb0dd417686750d3221743d387b120153dae26a81dd214d3d260f580b303513be62f886268303060477c4f3d89d213945ee4f1b83061abc1d94ef982fa00a2775d03d077d3b6e21c843b0dee) (ReplayFast.packedGroup 6 0x7140e585450bc2069c28a851d0b5e2e1486284711ee6063403f82270595063627684ef1eb6330c66084cd038a072c0d38945084606324a2c4ed09de2f445e984d1152506360c6840318c5063626681c50396069c0c6894389da2f9410bc4a7198d06362b7818d080633da0c6c4ed09de129c5f38a9717a217ac0c68216927f100c66e493d8a8e178249dc053127301543f64937802245e249ac62f0c62337c8f58c9e896312c454a44bb897646fa498c38d1f5d24ae0f088031782089c49e49298e3241fa218c84f045e10c41098215110e249645988f08cf719ec93f491f96522eac16a8bf291f3150c47c4467820e119a48ec5370d761c941eb491ba3920c3a35ec6bd16b117d62fa84532045245e0a6849a8967134c259481f91961b62406c2271f52158403f47578eae378206cc0d9005112ce0b684b3101a207a489c449249512660448498921f095c2978031121301540778f9f22d523ee15188fe91f309ac75f451b8a3615842af8067005123de1cb86288fd3021c3f445839ea639ba2c0c61101de000439b88370acf160c27e85808ac7158c2b34017802e46aa47ac017240d23ce00b89be91e3005c84f48df802e4362355c0170d55237600b90208303005c0c048d7802e409246ac0171df1234e00b8a2a91a3005c83248af802e22ba467c0171401233600b90269197005c46f48c5802e2f220b3c01702cd230e00b89f0803b005c00e48c1802e251a2fec0170bf91dfe00b877e917f005c65a455b802e156a45ec01721fd22ee00b8ee08197005c06548b9802e43c245bc0171e8d22ce00b8f908d5b005c35642ff802e0bfa456c017203d22ae00b8fd48be3005c2f848a3802e3c1a44ec0171f251b7600b86dc90cf005c43346a1802e1a8244dc0171dd900a600b80288a4b005c29247498f821ef43d587b10e91226644c82951ac122666de82971ab115de2e690cd0aee2b1a44ac60d238d21fe0a68ffc8e7b1aec2e445cb90fe1aec39e87411072210c32f85050b95223e37b862691030774440482b8e161b023f0c5330fc110de38884368a43148441548198a422062446c5f72115222629d8bcc910f054c81648758e2e21d2442c017014e3f3a441c3bd24690df61be927c8ec307743b048818e122db2418c03f1da117e62fc843e886f0e4c21b482b8cfa26f2412c70b145906561c281948dd713a4375481b872640a23c4c1f30f11206633e8f629027096c6e0480b83ae3cda401c37913ed1a267fa925281a303443c14381a4660e04344881c8fcf44b43ce472b8cd61b6a053c81b014e425c40187e7088e204c44e40a7814e425c44a434d8d3207a41de84e502d63ddc26a881917961ec4395834d074d029e412880b11ba209432486fb216e23ec40d882503f607e479289130e2644740fb81f906da22b448b9233103a09c442f80a6904b0b7c40989288fcf1f9c0fc81fb1e4a24e240dc813128a425c44d82df121d204e0fc81fb1e49202e0fc81fb1e4a425c405889d05b2244a405d09705b6223a401c7e71016200c44d480b8fce112c22489369007111444c47e781b618044a6459f8b3e377a3edcd57052e36e23e3c2950542357a3bec4f321da43d23abc31d1b851d2683c83528d1f38646f082471a851a368c890868d1319d40a587510f56217c0b084f30d12049c87246558c022232328cbd717dd18ce02a8559049a1df2316c2990ef9147e28088128a23185c30e8a80826700f409944f78896264a254c1c30392069a230cd751d4206446cf41d983ba076c0ec89c088bf2bcc8a29162887714f42ee44278a6e0f621e8c2411f8d0f3e1568ff6879b083413643cb8caa19447e043c18d4a3eda0a3c6f50dad04ae0cb862480af065c8824017802e24c2013c1e31fd9005e00b891c804b137c24b401f83d20e1c8194017803e005c01290bb123d009649280170a2219ac0a68427028e19cc35983cb079a0f4438781e3004a03748d88027214e05940b08127092e133427b881d100a217c87790f90d121a3422f80550ade14ac28f84050cbe110c42c873504c21a3a013c1e30e1e0534274874f0ea2200c40e90ef21f213dc9198bbf09522dcc46684290ead00962888427028e005c0f1870f029a009c0938025214e3fb2012c057004a222202bc1e30e1e05344518bbe804f078c387866b029a13a41e583d1092e133427b881d100a43e4095802700ae110c1e683cf018610a421d891a825720743d5881911122dcc095872b018a48ec466412b82d205bc4628fa512560bac27988c2804f078c1e5866b07a2125c26684f7103a2014877846108be1c3c0a6802700af2dcc316402783c60f2c33583d1092e133427b881d100a43e435986331102429c02b81e3029a19cc1e080272066227c095852b0a3e489c32f463383c613dc40e880521f2015c35980c5214e40cc44f851f8a561f6c4184511828e23c2213c147002e23c426f83cb07a219ac91e4147803e05341c68673002e24243888437028d10262018624828f0784388838d07960f441df849b0f821f14093885f10421a243278497099a137c7e688d2804f0f2c1e8870f03c642940b0864f0ea2125c40e88be804b110c22584470c66235200bc025002e23e44a788bd071a209428f85110cde0f2c1e889090e2207841df849b0f8a049c4108497099a3f344a54017804e005c7658908802f))) (q (q (ReplayFast.packedGroup 6 0x330a38bc4a7042e316a253c4a719591b4e0108290836306c418e866e83630bac0d846bd8022424a26bc01f090e332a0d8c4a7195a316c90881b118ea23e42bd44a786da073c37e84a706ce3b7a253c4a709ae1af42a183110dfe07443698267043e088c00a887323ed1b4e0e7836d0dfa1b4a253c36d0dfa073c25382270da70da476f44a789ae0c4435e8cd50646316c2538c868d7b135c2bd83230cdf15fc66a44d789ae15fe00f84851995135e63a832119a912c618e8fd680e3098c01780711822280224dccb90936319a255c7d70ff23062253c54304ce41c224dc15d186d1036206803d00663072206cc5d005e30a21bdc4ef0abe0fba14ec2a304aa3cca0d8c1b119a9085e47c833c83630c6c64e41a58c5e18c40d28c7e835318c448e41a5a3d631b20b0c3f70ad903ae0f08916803f007c27681a90362126a00fc4cd0352058437c86f30dae193c00f86d90bb213b40d281c50396085c24681a7128a12c44de894713ee03aa10bc4ed09de2f6c5e88b5717ce111438b41b1899a07140e581a70df21bcc8f381618352069400f84cd038a072c27684ef0b82477435e8f49034e049c4a681e3029a06c40b087510f8220741f190c3207e2f6422389d4836313b40d4894d034a135c35e41a9853a06c42768be5099a07140e584ef042e06a214ec949036213b45f284cd0df21bcc2778cc70db2129c100d1cd198506c65d391eb101a2e5c5ee83b903622fbc339871104021ef41df822583c22922100c4ed17ca05bc34e84ef17a6074427187b1104e0ea42f582771fee2fb20d8cbef039e1bf41b6837b06ce2dea0d2c4cd038a072c8f281a4803f080400f8b59099a1be437991e30402007c5ac84cd038a072c0d2d1e11291007e276820117ca13342778311003e3db440881a50e7647b4112881b00262a6420c892312710696276801f1eda19bc14e401f8cde0c44276820117ca2c9426684ef081a007c0d2857f1eb606c20d2cc8b092e416c2a1833c803f19bc37986f9099a103436989490622007c0e281cb23f615fc25581a520b6143c67644ab8dfe1bcc7c285430c41103623b84cd0622209440d866f09da0a761008be5164a12ac0d8c29d081a47e40d88c83053e31aa206c40d054e2052255c4ed04022f9427782179eb6085c661429d989630ec624829d094e12aa49ccc47094e3122491c19118b5209633786f90de6133436c8948903707140e5873b23da0692337c201003e20442a2881b101a19bc28e86610bc919be18889230cde20945bd480d8df2072c1d9466f8a8a1be40e786f30dfa0dac40688ab0cdd20965cb82ed1939206e2768f6d09da13bc8e682011286330a40acc7b094e31fa2bfc4ed040215fc5f24811840229244df8bf117ba2fbc5d38673104915fe408857f08f220542538cf50636328240accff06363292408cc7b094e31fc8f584790afd1c5e32789f717d10806100894509da126c2588811137a13440a681d1038a1c5c1c28a772432110c22380ff12dd20461008949099a4792268cb131509126e8f489ec840313b4100849b129a0f8c1c984d089af0e141f144a3a0a22eac51d838d1699080624d84ed0402134224dc4cd0df21bcc0e281cb0dae12340d34201899a07140e591e1139a080400f81d109da126c8ee894d07c61af433984a3104a22345c0449b8d661c3c0c284ed09de27c45ed8bd1148e135c5d28b570ce605340f18811102a128c90c881b09363bc439b8a91088e00bc116893900dd27c637f81d10de613b42778ff7111a15dc1cc8cb1094e32cc2c891eb08f218848348b4314dd2736100801f09de2b4490c89f110c5133e4ea84cf1399080600f8201059a0b644c989f188b212ba100c243099a13b458883e323ca2d341cf820113e231ba500c0530fd927c60e281cb1e0a3e1c19e81a490eb455412044d1a1c22fda1f1cba5099e2eb203fcaeb099e2b8a00fc3e3003e13b426889f0803f007c09384ed00fe28047c68a2b10ea253451681430d7928b68ee814d09da13bc5168bd9175a11149414a2d83c6133c24d8ba49457178c7b78cd293e32f9c4f88b229403007c24689bf899a477a1f1c3e317d9009e0a68026929b294c523407f94ea2a6c16a8a84803f133437c86f3038a072c276807f034a25144a489bf128e253436b84b11292193c33589bd153a007c54249f783c60e34819494d80fe253462d49bf899a072c0e2807f034a316c54c894d8322310a4a4c4ed09a717045f88be509a62a622e0c94f153e133c54b407f80fe13b426685c1129a3e344a483e387c62c924a4c4ed099a01fc2e0894d1f1a13b44a484ed129e13344df84cf13e30b545d249bf838a072c0d38a9e929f134426a8bea8d7b13b435e8b5e929b1be437984770da5170603f84ed09de3d6c26686f90de6253c67986d909da13bc7ad8f6f1f1a25242e08bd9088a2534677494f80fe253c26681c5039613b427784a717ce2f945e88445137e2fac26a81a7152d26fe2768be517b6133437c86f30da6193c3358b5717d2007c5d2494f899a1be43798cfd0db2253a4dec4ed2401253e27684ef1ede3e344a485c117b2111467b894d8c16252e2018ccc92932c8c2678b2a80ff133437c86f30bc601fc36b457f8afe319c627831b18a515fe2bf8ca7063232124a3c445153613445f3418d8a3a143c2f0407f8b7613b426686ff03a2) (ReplayFast.packedGroup 6 0x1fe43a6883918d6119c2348f1d165a47e4201816d0d2e1c1463d8c7d01f201ec36880e9112e1c720f7c4d7189e0f4c016837a8397309c0e5801f199607bc2438c5a83df309c01881ef03e201c40d8801f199613b4277833d239a07cc6228cdb078e01ec242847319ca337c29c81070696333449d87e6869713bc27691cd19b60f1c0d883fb19ae01541508534867b06c400f8ccb09da12142418473188a338c6728ded19be3ca449a81070ee6444441c920483e307c461342178fa6438a0f8c217003e332c241807103620d2c66681f119ba244463e41f180e2085c19e834b199a24ec490801f1996120c0d884d7081a316c1bd81ef0a5e1e740f8876d0eea1ddc3fc83c7003e332c242847319ca337c49a810708d21da4205872686f706c400f8ccb09da31dc296848508e63cbc6428c7f0faa1f440d281070e9a20e432f91f5026d0d2e1bd801f1996120c49f853b09ae06c4204834b0806318c23e806d0a3111f60d8801f19963f8c67b847d23d633ec2588ca288130fec02a840319d10d2e0d8853b04aa2c1a19ed20d003e332c2418071185a336c63d8cef129607c629d81b11276096c58380dd03e1085e38b8443003e332c24180710dfe1bcc27782170c4e10147d8824904e2128210bc01f1996120c65f83fb00e206c410b8c1f185614ec01f842307b214643ea87cd0eee1fc48ca84ff059e113210bc071042e03bc1fd84ef039644bc63c4217888612ba0f8c53b036213bc490825b0f3a1dbc3908a56839f0d241ce41cb8362095428c407180e2007c2398cca80e3072c0388cb3003e332c27681b10afe072c0388cb90c5e120c6578537090e103421387d11072197c35984e318a901c61a5801f1996120c19e81f10afe073c666857b04c601c450487370d0e1f547978ce4839f07c40e586ff039e1bcc37e85430806085c7cd862510d23efc1b442178afe007c665848308e6121c1a58409067a07c40e881c501f2085c0748953085f25841c8895a842f06c461c8c45189a30fc10b44098362318c67d8cf7180233721a5c01f1996121c241840d08e60cf42bf81cb0362057424d857b18ba31941fd85370c5e317c02a8f67072a457c20180ef18c50cf62bf8c370696333419e86870afe30dc00f8ccb090611cc2068c310c5e19ba1a5c57f186e07c40d8801f199607440e284ef090611cc243840d185230c460e8537020e18bc2018acb0cde03fc6178395072625f456b844715a5085e29b917c83e307c4133865c83e315fc0d8801f199633342bd81f10d0e120c239821683e315fc66a81cb0af607c40ae802f199a090c2958fa120c61fb20f8cccd124215ec2bf8409042a083412181b1186e14ac0f887ed078a0d2c61081f50c622fe427888510c06182c3b5915718690d2e666857f186e14ac490857b04860bac253862f17f21f6442941f1999a15fc61b852b124215ec37e81cb0812085410682430362073c11381f106d2239c1a584a7079218bc5fc84f110a21dac2ca85bd22a230d21a5c631069629b477b8bf88813007c6658473090615fc0e581b1039e1bf45ae8a1f06d2099c666857b0d0e085e61b8ce519fe041c87e4201960a14920e5c1cb03a21bfc10041cb8396007c6658483197d072e0e58ccd0af610bc10b801f199611cc296803d12420f643e687210812041c618906d19f91026666852d0af600f437986f90086102436a83d90faa1d340d8801f199613b425644e3820e1f543a684ada49e04da10bc217085e007c6658485095910be0e5857b199a085c0d8801f1996138c27684ef0b7647347cd8483081a310c65f83c30a5a12142398c2712763cbc3e587d50fae1fe43a68c1519863354663807b0c5e041c7f58f1d1f46119c8ff8aa10e3a1c1434b81d7030e42c40ac86730a0e07c4438886b104e103c3f6842f0379102619c910a8397102419783390a86085c0fb876700863e6c7b08f5d0de61be436a801f19961bfc0e881cf038a072c37e84ed09de3d6c27085b91f7211cc32681250ea11d9e20481c5042e072c0d1832f0672150c0fb8766896314dc2584767803e332c37f86f9039e1bcc37e84ed073a100c239836b0c9a15847df85250c4a173c27044ad803e332c27681c50396068c37986f909591d4628d85248cdf06c46148f67186d10260e886ff059207442a18f050dfe1bcc16382ad08123efa2d2c2611211129e2768c211eda30c21bdc40318f906c62bf8cd5036231d419284d718b507ce00f8483199506c633785a518860dec64981f303610dee25383110dfe07441558f870403099416441b189da06c47b6837b0af616946218cc7020e18bc1e48ccd0a5624841008769184e00bc49d800f01061c5e9068cc28b4b13b40d88f6d06f615ec66381070c5e0f24666852b124200d438b8c9303e601e410087670e4e24ec613420189da13bc2ce85a50402334a38bc4ed094e06c47b6837b0af600d466381070c5e0f24666852b12420c448fc8cc300f61c5c65f8c8b11620ab46438cd3184e07c40298f828e2f13b40d88f6d06f615ec8fc8cc300f600d4666852b1fd2309c49d87cb09da129c0d88f6d06f615ec663810707920c4438e81f11d9e321a0d8c1b119390dee1888543094e09ac111801106f6010c7828293042e3e2c2068717198e309c65f8c4319820f24083853700aa0f643e587d50e82403464991f9234a)) (q (ReplayFast.packedGroup 6 0x169a406ce5f064a36522d3c5a70a321f3418887f1101a037422684a31d9e395a406cb75232e09d42aed1b912fd085e21e8fb0807f001c2fb87c70b5e0a840538293007e3f1c5438f092136357414581c9048a085c29e86190c3620340f885250aba157c0d6896d103626041698ad2842f0a8401f8d5d048a001c6bd852f0c061de4685403f800e17dc3e385af0542029c149803f0a7a18642b08525081a0d2c2338d7f1da635dc2f286b31a1600c412a8816807f001c01f845901f600fe1508d7b000e00fc48a82a11a160a840038603042e0ff46b748318baa1c6427186c5101d085e018852f04ae0a8410b403f854235ec12b87c70576001c2d78293007e20c444682750bca151c48885191add00fe2978257000e180c3e385af05420a4c2f285471ade00fc10bc3f71ae2275c10b883490630a846bd82571aea342c077897e800f001c06787c70b5e0a4c4188f13059120c63e385af052615943e38007019e03742d7829312462d0c49c823104ea24ec07a85e109e206342a2854710623a2c69c8e8f1b320c94409894387ee3a02418c243127e0eac0d2811b106124fe8488518927708cc12180891686033c2d780a70f5e03fc0f585e30d663e940c685e1017e2e1432188f50a4e00ac8cb831104121dcc41c85191d0a3a2c74789330a06197a49cc293126a487239ec73d1d4d24d612b82551a7d248e00382a11af603ec2978257000e03743e385af05420a4c2f085471ade342c1fb922d1ae1244628785451afe244476940078f8e16bc1498565000d21de365840c800f0a4c00387c70112245c5a185af1246178c2f0821d10ee063405e8b7523fa41a4293827504e200ac8cb831104121dbc39085191d1634e41fb8e8113ae0b5c40949279902110422d49238526001c3e38089122e248c7458e8504ae14bc3088d3901de1de44c38e0d045e26cc4af89c3125623ba491c92304e2482a491c293000e1f1c905827504862d0c2f1818d017a2dd48348831a32e20be1888518800f1f1c2d782930aca1f1c2d782a1052620bc00382a11af61f1c2d782930bc215146bf8d0b07ee35c4418871f233a108422d400785421f1c2d782931aea001c417c93d1add001e6bd861104ae20bc0038d5c92230c947728d52905f08741178d7b04ae1464188839904e91f1e14a87c7052620bc48886030bee1644803861b19ce1e3c48b8e230a76169c3ea87971a460954077851905ce461c56d831107260e7c70e4911905e14f4149891112432ad42f04911905e14f43e38ff5052a0a4c4908e2308b62442490c9171616339a488c78f105e0a5429d8d2304aa03bc8af805507f63892417c7c7052a0a4c41785f7200e339c48b8e23052a244248bc0450175244679286031c56095c7fa803f112e15547d88e24905f0a4c4178ab51e264022417cff508b60a4c10e8ff5105e3ec4138490f83e214942ae837b0bc923ee1fd88b091ef01148fe48b78a1614548b848b19baa108c6e948978a5a4592445c26110d714b43bc48418a5a4704800482f852a1e3c7158d23121e3892413c0530aae45a2412c3fb1d2d206e6b98d71084635d240ac3231bc120463438d7e901f074c292480d814e161c29e86190fef07c429247ed85f211a401447e78302131a3ecc2d305ae2d423cec6ab09851e2637786fb0c491da608d81568ecf0c7c1918df88eaf2a345188a608ea314e401d91d28e8700d48db80a28e7b0c946cf473186960c2a38bc62f0f111c0635584c88dff14c435d88410e7912ae0838191006a12ac3a281368dfb3c8c8088f6c8df30cbc15c46f382f600a236ec25511f51b460ae825d15b51a5e34390d504be214c39085668ce30de41c98b7e8817102c862466f842a08342f2415382a6049232ec6710dde40e48a64645a1221d5c6c2417f851605fc82282c68c87151c00b422b910a0b2a09ace5d0e763ad4343831106663914318813517163a3209ac1350916369a09ac6431d6a14ac7bf8243026a39741328e171a82014c2ab822b105e19141fe8ea48c8b15bc766857c8c87322c39d83391cba04d46d3405d80c201740d246298a560f620e7c799039e29b22dec2ab23d9098e6d38d411d2e098c39b87d5026a406c74641359a8216f409a832309123ad22dec7470e6210041f98eb11d2e098e1318c10826b00bc0ae8475026a041c75445b38a561d0a2d4c3ab034915fe90b85188af70c745364563901e3e04213455986de1f2229ac66511e9144606d8fda8a0f1c3c2898f0d237513fe3068b268833106c20c85b3098d13c607a81f2895f069446884ae89df0dc455b401f803e23da276c01f0ac5138e00f851089af007c57f44af803e18a2256c01f0b51129e00f920e8937007c493447d803e2d4a234c01f1115119e00f8642881b007c540440b803e3252204c01f19f10dee00f8f348697007c322433d803e41ea0f9c01f116d047600f811c83e3007c82e41ef803e3b220e9c01f1f51074600f86dc8397007c78f41c5803e3bf20d8c01f0e01069600f81d28333007c0cc862882db108c02a87f708990286306829c800b003400280a081f3112c57640718ab21daa00fc0710396007c0f98c76803f01c40e58c1f03e230ec0f78ccd07f631e402a84d7189e0f0c0168c130362007c66581d1038a13bc2428473190a31fc29b81a5084e041c7f18aa10f961f543e8900d02b6) (q (ReplayFast.packedGroup 6 0x2ad494685e119ce0b1c293853d0a8a09dc68b8dd11bba0aa46f0803304c21e343e182ff24da374c94a81d503d602fc0208d85123e2ea43688b2e85ff001c68b8261006618446eb83f71ba6474431440af819e02bc0bb9069067a0bfc02e876882db05b41fe816d08060a4c02d816d000e103c16b82cf054247f401584f19ba237741fb8dd30aaa225a207c40f000e377c6ee860b13a111960038d84881f0a4c02d8b75017a05b422180a70bc64a340c6821d19ce08cc11780bb00820a8415d8b4311ea05dc3529069061623bc1fb89270dae069c0ea840f0e060b4c16b8b7117860e0451f440f8e1a103c16a89ad12b60e044e0440f93ba26cc1c0895e82db016c149816d008a0a8a1f3c9d105aa26ea0b6c29300b602f40038d170526016c1f38ddf053236e415d816d1b0a00bc6eb860d01de374429983d70da21f346e387f1089a10845d9826924150f9e02d83e7168616bc13b82930b76089c04b80071a2e375c15480ef0f161eac05e85e30bc241a429e82eb043a377411782750c220db44d9834f12bd0f9e3c78ff5000e345c07789d11eb2273a184c7671b150a8e081918285433fd422d4295811216dc2918583083d092e5d7839e83130be4014411180de457c39784fd22fd016e003916100b614f43ed85af052604442f081578a7a029c2fb8f090c322a1c2c281c90fed016e00381111b6647cc6ab91610fb616bc1498ddd02ae06246e991bd00b61e0439a91471a2d06261f88dd10496345a0abcddd0aae375c3088841052a3742088c0070fb645842d78293031214f493280071a2e062415180071bae355c01680e70fb6374c8608055022201bc397871f0fae055c28085cd1baa22c403d840e82af374c0ab83e68223001c6e98055078a355c01680e722c21f6c2d7853d014e158429282bd04860b44150834b08ce370c6ec85cd03ea04446ea88b100f611343f9872285470fec0c442a18a7a18647df4189800e1f6c6ab91610b5e029c1498ddd1a2e0984073802d031237442a382950bc2180c2878de10a5649b41f88dd28313345c0738ddd04c20a840c48dd2854314b4916418998e631c402883f71bad0146296802d01ce0984308900115b6457c3ea87cd0012014402787410f2e1c843f8809f05ce159c22881db07262cbc8ae87c5031206f214ac547041345bc2f041578b9a22c2003c465019e055c1518295000e38b41508d7d01120a4c1848e8d008a0ffc1044309a1d6350429d80dd061111960ab82a3052a001c71682a11afa0a4c20190eb1a823a9423288f71d191196077853b0613457c02a882482af0a4c0ab89a306110c6608182c88613001c15181571c2e3ac414a8e2d054235f414988f71d1a35040f7c88b05ae2e1a0abc1ef05460a540038e2d05760a846be80890526055c74683fd008a082694480fe82af350415d8eb104ae055c104425980820c220abc0f50112055c0578259061313c43f4805c84b3369c2bf825906220c7c18c8e5d1c8a0d5c32083090616046c19e4157817e2e140208da70afe055c12cc0dd10264a5474b420981ba3ac412b8ea50c220f4c6a08eb114fa3cbc18887d50f9a1e5c39082e70ace0e1c72e81f3a1060e620f7c2a3000e0a4c1508d7d052a38b447b8e8d05763ac412b80bd16ea05b46d3857f0a32055e188815682db02240f7819d00c207ca0abc31f063239742328e44807f055c0d24007814e0a4c3e385af000e17dc01f8b4302da14f430c82091e12072448742098c36186429e8b430bee16bc05385610a4a07c43d78177017905b63e3803f01122d0c00385af052605b449a844f04b23f1c78480bd16ea47f40e481c3005601040d38503041238347458d391d1e36640a787e30ea1082614985af1e1207240e181a70412140e2a2913e84133c2449a82930a0618742fb81c903e2180c2d780a704120c442be909106161794292867f06f515f629d861d0bee07240f886030a1624fc1d681b106160d6c02f83d90f9a1c844eb85671d321a1c72942098a7608243b7872107ee275c2be85571c1d113e22c891684b30a4c05387c70b5e001c0b6803f0a1e24d412c8e8b1d1e180c22c91fd0082113c6cc450f8a8a20c42f2444f8a5e1d443b7872113ae250a12cc2930f8e00fc044816d126a001c30e8b430bee16bc05382590bca20c41bd85690a4a0d2c83480bf008224fa12cc44f04b1140e75988171b49113e003845902d909662a280070a1e1f1c149803f02da24d430e85f716ea47f40208b43127e0eb40d88361105e0c2a0b6c7c7007e02245a180070bee180c2d78293122a189c37786ed02da3f1c784909b122e07240e683b30bca149c287824904e2113c12c8e0d0ef234e2227c8631d4509665ba851906220c2c1cf836882db001c2fb86270dda24543e3803f1686180c2d782930bca143c2a3893504b234fc7458ea301de169c69f80311d463a7410b816d1d29096648a85af0bca151c15d89350a8a149c301881b1d0a34e401889091d023ec42108e851a7203bc0188e8f0112244407f81eb017e01046cc832504b21d4458389330eea1dcc3b8800b0a061fd441c8793018e113c32f927505cd24467478d39017a47f40c280411b320c94063800b160d206e48a85af0bca151c20289150b5e17945a185f70c4e24d428786ed0c06085c2d3d10d2256060c2d383b2902f0c9428c45a78842) (ReplayFast.packedGroup 6 0x3dfc030854909ea087c0088015008e0b3c43a823b081e0a5c04e85e50b5e096407b8e2b04be254a207c3110a9235ec6b28d0b1ade354c20783351ac6041487e440f9aca354c0ae8d7b04c2029c1a182ff0546160430e8d74859f17dc05385cf122a1c642878343069614942b4823b06f611f2028c03f00160a4c0308051042a35ec68582610ab90856152809d1a823ac4130897e80a3001c1498efb007e002c90585f71efe01842a484f5043e0044009831106720cbc10081cf052e01442f284a706f603f47178e1b1c46363c42b8e2880a316bc2568e231a46323c7158c910c3a0144713409d85a60b3c04e8a68839f35ec6858d6f1aa635fc6b18f2f039e1f2a100c56924b505de38c816d820618820b3c2a501ce350201fc03f02ce08bc50f4167800e0a4c01f8c8b04ca090c0308d651a56396c6558ca91ca2039c296805122be395c02a83f71ca504d6053871902ce188201fc29300c208540038265051a113c3118135000e018410a8265051a08cc11883e50576103c1498523089e3f7438c86ed045e002c685800703da05b4461808f007d05b656a918b038a35e40bb8d52826b0a946a0813501ce08041f8816c889f002c0308007045e085413282a985520a32207c17f00b6230a10ac233000e084c132806100160a4c207844f0c0617dc229861d09822b7c16382590392073444284f10cde16ac56a918b042a0a5c6918e2901ce17044e742159af6085468544f1814e22ac233834b027a049210ac007042a0c44149866f0b562b548c58d7913de05746a9873b217e35fc6b186310d2d113e0038215089d103e1178007042a0994030800b052608242d7825912b2103c14b80e71a45130630e85f70466085413280a7057616bc00b85e50a1e0d2c35086d7090e0d0a227c0a70526063400b841f81b6116a207cd0b1aea03bc4ac42e785ce230a19ec2431af635f46858d6f0c1600cc44b855507ee35c217fc8111af50b9e07e805b82f6016a16ac063230504d66a081351d610b3616682d524f10b364ad82d7147d0aa63ab82d712b10a8e1a58361052b12b429240618526001c00580430545002e003829300c2002a146cd65054a3972131cd0b02ba354a12ccd65052e3872120c4e10d564a02100c2631d6103de691815d1b1d002e0038293001603ec22c80f7000e0a4c0998241054a35ec1008d0a84833504758820184c2487207bc293000e002c07d84590266033c06e824304ca08bc07b81eb07fa110c0038293040235047588e5d1d1a05b45a3852d05aa183c5d38adb150a2da44758b4c84030a946bd8d650c161d5a0b6cd411d62397474681350a5a1b446d3400b819e029c021820101ea002c132822f0462040c6739009017e096446881a50ed205b46458c9b068505b61178231019e029c02180bf11a206943b481a704ca05b41178231019e029c02180bf11a206943b481850466099402d91ed143e34ac7288e5f1c6a365401985628403010c081907d226d05de0ae89ee80c3150c13384031f85002e02180cf1eba142c286806319ce402405f82910016018419e416d987a14347c28485068504ce2a4892080bf040c804405b851a029c10a820080170904468889b0349001e02d829302da17dc673800b1f8e245c02f84030016001c68b8dd11b660b346eb405f80be05b40058f25000e0a4c2d781571a2e37446d981ef1bb9002e0b6805b0526002c02285f719ce113c2df400b8016017c201816d001604cc02f85610b16016c2fb8ce70c06001c14988db1a2e377c6e88dd701de00cc1eb87cd0fe2113421088fb0b6e107c14a84c10b6e148c14a864b076504ce003859e80bf016c149816d0bee339c3118459017600ac30180071a2e377413084f08017016c0b68293001614f430d85610c32017c05e813301b60aec886878f07f6001c68b88b101de2722099c5f7014e3fdc00b8b4302ee07c202fc0a7019e0bfc00b400b80b605b42fb8ce70c06001c149840f017601040058d171ba237746c2852d04c20fdc6e989d7106a1f4c80d400b8526016c20780bd030a05b42fb8ce70176010401585bb0c06025c00388b70c4e1014381805f1fee09dc2d78d171ba2375c6ee82a91b0a45c4077852d04c21e342a287c31bc2109c8af87d50f9a002c3a687970e4204dc09982e70ace0e340ad83be881f16ec02d816d0bee339c3018097000e029c14980dd019e401c22c8ab50f5e03fc13b8b43116e189c202917103aa07ac35687030a8a02fc1d9802b0082103c68b8dd1055237846c2878d084e1f0c3ea87370f2e0004173815d077d103e1218f65192d0bfe2fb90070f5e07c45a1416d80b60a4c0b69107081e011405d80bf019e0bfa232c2d1122d103e0b680071a2e37446d981ef059a25dc6ee42cd849a03bc088c03300a604420b6c05b000e0a4c0b680dd019e0b3402282d11a2e377c14c8db9011202fc0f580ff04b20ffc1f884651bba374c01788a485ff07ac91442d1956a24f2166c16d01ba001c17f8d171bbe374416882cd0886498c5f687d50f9a1cdc3cb8721081e100c6ee440f84c2159c000922505cd0b360b680dd000e0bfc6ef8dd105a214cc68b80331bae0f5c5d487cd059a1fc48af844d00aa10847d88dd285a314cc0038d170c1a0b44305915f1bae377402a83f91ba5096607a825885ff05b406780dd00b6025c00382930b76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2e94084c88e770e541c88a2086ff4754568437186e20dfa39bce8b1d66390c8d98da48e6b350c69c8d1323663492397c89b073913be128882686ff13bc5ae839106fd1c8e11b86b88e1b446407d46d1881a0d2c1a246b98b9e1754350844e82571c6409546ad8e32065c3134697949e28d41ba8a2e8003459c00040cb8196450a131d13304c623f451d426384c644c2184c3090ece0c846d74687839e0d9a33fd0b51e1119f60e7836a8ce32dec5bb8b8116ca29fc4a089ae85a7103416946298b721492307c255049a36d22efc46b09c116fe2048f508b4f150c7ae459f895a17822c1c4670b0301043f4457f827a00a22b3c6f50acd12ae6cb8e711ad239b42558e728afb13545444571823a11c22b3c5b9039d157689184968a771c6431045038a8a2bc42ef44fd88d202fa278c40d217113465a68a3b248e2eaa260c6ed111d123e2068f8888cf03d407981a4889f073c0d8440f89c211cc73743e7970a31421f2c1ed073a0d740d2434d824a00a219ec5ab0d52149217fc4d514f50b9e2238ba085af11640f642d593a625744dd8803135d0b4e2338496859f1a2420242cd8aaa452a154c04323f90a365b48435174d098e338857083df15248d741cf8cfe19f429241bb8522147418741678a1a30f20aecc090589055e2d785248223049444240f793ca277c6348972816f2eec918409d8a922ad42f2408d84c2225a037c8af0db1002e0058d7480c71d2c09b4061806614b4936405b8bca1a7c292400b9d423a6c6cf84ab1d3d001e003829300b63dfc0058f87043e3c142a480b680170a4c005808d00b6001c0378063241602740308111049a157204ecf250b5e055a046c00b00b60a4c003806f00c6482c7928f09011a07247bf80a7016e152407b80fd0b5e2c14292815d065e0bcc4348167013a396c7018d2b170e39420b3cd091ab635ac0f78d6680c7029c06782c900c622cc060801320624764582406f80b6001c14980431eba002c03182c9019e0b5202dc263039e016c037800b000e0a4c16685430b22416c0dd816705520a32166c06f001609ca131c00b00de073c149800719d63e1210ac1390195073e10a80070426016c00582930206029c0e7813911e10856003821300160a4c10a921e80df016c0058007052609ac1318c8b00de02dc0b3c54901ee0b247848b0a80df0a4c0038263191609ac00580431f0a4464031816700dd098e00582930206098c16242a58dae1bd42b686a0853312b425385e482c3058435042978d02129a131c2930206001c19b821300b6002c0b381cf814e0b244788121838604820b3d10523f902de005811100c2098c1528eb103de3a32037c00b039e059c03781ef1c560a64758405b8016001c149805b0a8609ac2c885890206085405b82c5052e0aa48d7828c85530b3414988ef12ae0e343ec42978526040c16480d7058a023400388c305ce221c1544209880603ea0b3cd410532348a037ce2305323a3202dc21500b6090c005827304120a4c0038c8b001602dc030811100de059c13141119a820a94685406f80de04440168d6e816f010c05b42639af607bc6b74209800e1524149800b014e0824792818d1139082600382930a923bbc00a8013001616bc07e82090bc2179430e86171e120dec0e48fa506b61cc212cc2971ae901be029811100de1ae4745405b801609cc02d800704260a4c1cb832f020609643ee81350c46114c14980bd07ca173431086ed0886002c0538f0911e2030c0e48ad523160ecc14980bd04c60b4c0b38ba709a235e2131c9b7135e26ec4b789cf069a275212cc21507ce0b4c16b8ba8842b0a4c081800b2209073e70082991c2d01866ae82a51c2d016e00580611e4a002c0308007052616bc10980a70bee23c454382f90426029c7928f0911e230240e4805b02bb3e948aa4061800e084c00580a70526040c16488f103920b140288c0905f23e9201fc6810959002e003803f0a860a4c1338f5d0016073c003803f04ce002c14985430182011c0158f0506223f141a48f5d1efe0ce4197815d054a369c7468eb500c239120aecd531ade35fc6b1806194da3eec213400b800e00fc13385610526150c06080471eba3c147e2800b014e482c30a8619054601841a1840d11ea0aec2d8825880c3001c01f85430526099c005920b0c3203040088201039612b443385e4807f05740308215007e0e7c251828c807f018410a815d007e073e2d8828c807f0c440308215000e0a4c0ae803f030a3bec19c832f000e0a4c7bf81cf054a369c7468eb51c8a00d42b14215800e0a4c0ae803f00c2002c2a484f501ee087c0088013002a011c0d5826324163fdc10a82cf01fa1bd459d887484c713d400885490402087410ac5f71fee129c5de415d80c2001c1328215051a08bc50f815d042a188c0308007045e0994146803f0016103c0d5895902ce0cf424782ff04c629320aec00700c2099410a828d0016103c1668263054a369c0ae8d40881f050c01f4215800e152401f8061014e0a4c11980f7002e08542fb840f0e321a8443b8828881f018401f80070466029c2a4829301ee476c00b429781da039c69d4215814e001c2a4829301ee063400b40f7814e07240e181a3119e473a028c549242500fe01f80610016014407b828d042a0a4c6bd825f0ab903de028803f0016482c2fb80070526) (ReplayFast.packedGroup 6 0x240a181c30306d524e65788a62926b2b144408a6692673d644e8844717a9248e5aa8b5b088a2d62490c103094d247e29791a8922f46bc3c7444b96b626942258b589227173491190c092233efc882490f832e129a485c2bd0361137626e81aa91730a0c45c49099fea148c6a84903939e2f4c2248bec89ef2c9c27b8b24920311ac3ce48fb9aa2116a47bcbed05b62e9a47ad15d120123c65e18817181923ae15985af087503e69268aef249a244c07c48df91660b2246ccab52012065c2ee48d78eb222ea466ca9b17522fb493a8bf48b3f1514365859e9183142c6ff48b984761492458c1cf1149227653185af056519e628e8678912b1bec1b54879800e464a43ac3570696192a394c84d0e52449a321c0a70c8504ce04e813288630e5c2184017814e005a420c0a711e920c605388d688af0ccc22b4563807a158a324c64911e11ffe28688de8fc7001c88d47d9814e22e23c7c0a711390b8600382e085d3001c17442e5800e0b92171c00705c51aa6354887485530aac15441dd83ba3d02028c2ad00a105fe069817e8f1b1124801477980664012319c0070c650a9e15390128e7709443bc4687800e44ea31fc0070c7d192e2eb80a7118a17c42b64647872a271231fc78d1b6d18a60a19018850f448c143864a88b336146ea8ddf1bae00f444a4383814e18a2184c30922010cee5018ad115d22b84535843715790c06180838507062812180ca25071e2b02160c9351a2e09846ee409d858202743c784590f123cac2c292850f5e236c3f186470602027416080b1015618fc1cf80a7200e21042fb875911760aac19d85248c7346243ff86388ca72eb426a8a848c7f0d9c59a889a87171a1c0fc8362867718fc326833b02a504fe329838b070e04fc574438b95a20e2c5d546538e762af22e2d1850b89115e0238878860302741808f710c8e1f648e584570f1220c4329884100ca157c46082c08ca70da40e0865290630d5c84d430188b202740fe82c10c8e0c0417a88ad016202ac44d87d911621e2411c83688603191c3ec82c1106202740fe80b10fc616142c58223119a0c0429288cf850e0ad2466c647013a0b0405581fd0162226c45887d908b21e241b487e31062162c11187af11b602cc0c78f23056a173415e84cb125213842088401092d23062c588c0918716c41bf43d587aa42248a048b79b9223fc73148b18c8e0d5c7e348af9a7a098475548ab90920652268d15d09a1229659a88cc8fbb132c23d87008c8f191c2c887dc8fd339844818e048fbb191c3f487dc8d2f1a5c52647e9813a191c3f482c1056209d2447cdcb0a323992323c647013a116483a464790d211644188fc70f5e02747fc82c1200e2d0c46d85f710823ba47b886470ac20aac84b80b30fd24a1420087230e02223c2e0888b15c9223e7328dcb1cfa1b74699488b9b8e095469548879a560934701487585f60ec2433cbab0cae2eb23dcca49146a293c3dc89ec908302741419006906b2b9490c8ad0906734cc1308e7a90631f64795482f9cb60984695462d80a6155c316482997de48645d548278b9a0aca412c17b1159206e52f8a3d146e1a6440bc70b1dd520465c6892b181d1fde38591ef10c11fce355864c8fd30e743f1c7d90fb915762ae83448fb30274160878f855e401a25ec4bd09c118a62f886288eab078c51d411d823a22b2391d28109c11ae612a8dfa8c4b1d5c7f881e313d910ae26687550b8102763128591013904ae45781b0813b116404e80070d722a9c46c86250256161421546b9800e02744fc8ab315520784312856f17811ab659f88328c4b04ac22c80070e321f62095cfc7013a001c09588e7045e36da095c12b013a001c22c85910c4904ae7e380cf212e027400384591e562ad434d91550bca190c095822f0c4904ae795854908b23f1c095840504ea3ba2095c45902550dde38c81f90e4504ae7e3800706ee1c6409582690fb104ae7e3837703f20e7c356812b07390dde7e381f31f8e0db400386b904ca0e5c83e87c70f1e0db400383768d730db404e80070c4b41f4532442b88561c6435c86248257065c38c84590b0a1ae409547c7942e284450e927513d11e3e58b8b3912562c22122c2451a2a09346d843d18e321b62122c24504aa094c68e409d87a202742fb84590e32189c3128585014e1ae23c5c2f5073d0f4622c800720fa0f42307c60f1a42091468c450796522c94509863516410f465948b2516222cac2f68a7486fb3e6c07d437796222cac93a8a74813b0ddc2b7809d000e28445808b1b162e3f7c126850686ef040c04e800708b2189c58b8a1116022c6c381871903c62c741be9041103a202c539409d88b2090c04e89150b0a03ec3d7892d08160f4204ec7c720821e1c0038377013a15bc8ae878b0f1e13545a0409d800e0ddc121839d1e5602746e647db8a923f0a3ecc42b0c4d0dde1c78377141d1f1e0038a1716722c2440182271f8d1e4e266872a827f0e0c1c88b5c827304e409f80288f1f076c5488bc11215091e6898d8d048e36123c6c78d16360e3c50d478d872246023c5ca79178229c2105c3c704151dd65098b1116422ca40f08f308ee734e41288e0c8ee3376c69e825b1d551d9e0e3809511351d2e7298d2b1b8e204c72d46af8d5e1d2a3abc7091fe51d465018ae915ca41cc570473b8e762d72268c4d11759)) (q (ReplayFast.packedGroup 6 0x8f615082ad047a1014220846b04e2117a235c66b0bb60ab42b58fb1057a0aec21e801710e62e4c26c869e88830a8415687f6847b176c15085af03f6116c369846b21360fdc22d82af055a08f40258a2b068a2ed40f6839d082b07ec15d8231050224fa11ec5db03f60cc40a2813d090e11e406a8ffb028e11045298b93082a08f4014446b83f616bc2ed86d308b60abc1568399073e073c13882371d9e1a84479864d08f211bc239846b009603547fd8b9314590a861509087105619ec1509153016602c440d82b10f860b3c07980f50cf2454c80488410dee0d145da898113ea246c2b8805c8f8720ac8a982cf0cf60a8405380f301ea0714456823118150a8641582a122a60b3a150c2a10f8520ae2ed882b0a2f145c202482b8f86176c40d88d905430a8452a481b8cf60ac43fbc1f30fed15c60e481bf0ae120466288c030226045423347f784e20e7a3e1cff5210e116a33dca4714620acc2a488d88c2748643c3871516661f043de87bf0f86201442288470c2619ec40d88111056295c5cf467b899a125c22e867b215e1fdc51b8a5792562d9a3fbc69922121a0c3fb4a55a23e101228bd11f0f1e145c3444a5391e61a843264a4794620acc106839d043215247fa8303047628f2142c285133928fe1178270947b116c1674a318566152450b4a2da166116a515c4df035526460239135132128964048f8f02260daa50ed03b15e219f41cc4111858607240e68110834707240e181a2942f0e7c1cc820f04ca0c0e9288302819704ec0a080ca941b384c69e8e89170e3aaa4c8c2c50f1e0b0c37d86f7110a045c547495b910a0b1a181c78f0586073418188848e5b37746208e8a845b28344c88ddd1b66374468b822d0e5a256a4c8cf790a72285a238d1c908e1262e03d87788d1f1a3c4c540d9961a264206ac0d501b1286e0538f490282234250bc20711fe1db47458e0d15b234e2507ceb911fe37da369c6610cd6116c3698398941b355c47f8d6e8d3f1a7c0a38a0d12be1572506c47906621932500d159068927c6378856c828f1bbc0a349dd83a623ca357c6af1a3521762ab885c881310247be49bf9d0a23fc6eb499d91360daa29cc8890a7214bc75e49919bae3104742498b9bc223fc74747718ee225ee6ed88ff1d1105e60bc84c492672f1c5d88b6f178624cc5db4965814e1aa41d788b3137d256e4449000917b15142e988bd12b51b4e2fe895a89db198436284ed11e519ee5c6867b18091abe6208d448b6b2d7457d8af5086a2832209c5b5075a1b4c23e4183a39217340c186ae8647104c0e743179a56039c6b24315862a0c8c18b8d92862b36a418a8e4690d734e40738d6e8fd300f40198d1284b3096431fc0ed01de342a277c34b06810e3e1c789dc80df029c037438d87ee192a165c3ad059507c605381f1071a13bc13988690c7e17442eb81cf201d18fe0f884ef04e621a487d900e89df16442d881f0871b13bc139838c89df07c42c8863e871b18fc0f8c60303e24914435838d12ca0a4c1fb897b09de34b43f48d6689df14b42778d1d24be34ba277c52d09de039c39d8d5a89df00cc296806109de381a4bdcd351c1635ac73480e70c6525960f8924504e626421c6d24504e60e32435cf2503e209cc435809d055e1a1a0f8c5910b0a07c47924245930a25944c5888112f507c643586190a7a185430d80a70b5e14944ce8b49013a07c4156824512fd267630c8615055e07c660481f103923c22443c1a1203121ae44392450c0621aa3f4c0e70fd1221e201888714011fa64f887e89323001c555438d813a180c50b838d12fd25565728aeb14d622045674767839a1d9a44bc991133a0e4c4aa438d912e0e340748d2d22ea34721c6cd091ace00cc1c68d5a912f34d40748d6a871b155c1c64785869610341a1438d9ad6225c6b3427d8f0a09f21c3ca0f071a0e1c51e438d871a0e145e24a17962a39d47318e0922ea35a214fcd6f1c460a7c7464a11974e29545f741c183822e0a223cb25163e111c4c945a98ed216a2507cb5d169e0e4c5124387870e2972435ce5b1a5639444358e02941711b465b451f87b2147c44b4a09890e12141a346678cc2199c2924647816a02b4452442f83da11a405c438f885e0e3c3234a058bee235a144c2890171280672b8e031a56394472e805301de231a2dcc341229e0d1a144c08b051216e24ffc13b117527de2fb864893e334b41268e0493df394447f8dc693d33ecc0f88522859716d4358428f851e0b2a0eed01d03b9279e204852493bf073c1b449dd92a626241c9897c8ac3158486449cd836213b434049c5839e0d924e1c52d0a6639fa4dfc1c9059526f62a18fbe8aff05142bf430186022b5a406c80d1b8d1bce08d830c876748fc57343b18bfa10e2145c3b107660a2c379457189c215c424b49b396d61bcc1d7473d8e7a375a4b9c9731bd511264dd8449174126b66f48ebb063639224c0c11b114525de4d28b4d05b22af24b9cebd1d6e38cc4118dac92bf0bdc7aa495b8d961b1422749598e3612b24a6c1810995252e456811b0689159e37d85669293142c7f04947807a3f9a4a2c6fb2209250615788d8927f046c014493b813a178a257c1f906ba12ba08fc11f140924d655c89351581047e4f389fb13fe4954505411b823e046c0d249338e0e17ac3754253800e094c47f49039266) (ReplayFast.packedGroup 6 0x151c2f085ad031a029c1fe83f30f161cf20cecd670a323552091c1170632005c08b8645063e3b3c1cc831f0c8a0d6c1ac818d0bc607b4091819d094e125c8c886fc833b0afc33686f2824719140c6819d092e3c8c0918470833b0c7c322835b1242178a00bc1170632005c0e88041022e06342f18499223241846708313033a01045ba80bb010a06847fd8937073212bc11541d1822e087400b811703a24464322831883a32dd488c818d0bc60c2c186906103a246ba2dac4df21450c2627d8b16802f045c10e81170b6a0c2400b85ff0631205613a880d947e0e622ffc5e3028e3b648e78313073208bc1b545b5822e178c00b818d19c2418410e8117235e14f40c691c30897473c51f4319800e2462184c11709be178a0e8c53d147d005e08b818d034607442a485e10a2a005a0e8c1d10732074408b821d063e112c08b80070b6907460e8839f022e068c1178318860f08bc16141d1822e087408b908d235e14f493d4117807e045c183814303a10b762c4826f846609ba0e8c117060e0d1c1588a2b022e27641a382190a920d0c05385fe822f00fc474844105ba0c2433c83070626338408b91c304fe0acc5fe81d10dea191a190cddb06423aba16ec30912c60c7c22582dd10460abc475431f901a0c7c40a8d84861300fc18488e9855a3fd44b1845b1206395a184c44106120c1c3ae90bd11d2117a4b3c2af12b302d4423430992c60c242258823055e25624b1c13f11d2287a4acca2b060d0c2618383091fea0abc515493f87f609ca450ce571d4e0c846eb45ff8cf217fc17a88a0860f0c1c22f491b992e230a3a8cc970ea1228645988d6860f00fc47488a1007e0c1c1568ff508b6240c50f8e56860f07b4450803f12360c4c49f83091fea036c13f83068613116c4818308927f300c8d690bc9237228450f8243007e0a4c22590dd123622da411c29305663fd4886845b1cda365c6e48e1f104639e248dc40104e90c7e18f83211b51228601f88e9041a00fc45089d912b20d02450c20d007e029c4508a3911e6162448d48a1807e27641068341022e3f4445081450de207b44b0893f056525865c48769085d256610688eb0cf2045c4999018927f1054324467b850219ea475c8eb04e90c5618a8a14926705fc187487790ee274a48dc23704dd23a6846822f11d10c1e08d8306919323245f8490192ea271c4b1843713c911262248ba88efb2da45428bad0efa2e42192cda31bb60c94757409582ea025247dc9d5175a0b7c5fa400b8e7a002a423cce7058e12a405c45ff8bba454c33c87ff15fa005a20ec021024a11b420e403f81f2100401f423f8d5226cc11f8524860703542fe8782845b17fc480403f81f20c0c01f839d0a8e17742d78d4f058a0d7c116479f87fa03e2181c0f9007e0e74053839f108e151c2e981cf07be23ec156832f060608ec3cf48fb976a257c1a288bb91660bd4324479f88ea294a116c9590bb900fe07c8547045a28fc1cc86af046208cc1cc80f90a8e08b442383df0f3e177433c871b007d1e7e1a280a711e60bf43cf88ba91e30d1420a82b291130b7c5424885880203e2440c231117521de16f8bf290e704ec0e84847891603e2420cffb1a9d206e053867922421e2e1d889028a7314e44448def0a5637aa235d09b08d51956140869e88d711ac32a472f8a323a1235cc1c3059113b636584ec860b1e3c182869e8d5f0834138455f8b5e0b1229ac535134e26ac4b38881134114d607b85350d7225d44b4837512d50446357811081f3211c40d80f9108202ac05880a71e863df4397855f019a22b41ce878b0bcd211e07c826910362ee4420c0f90412206e40d845e9057257451d82df1495206e07c826b04d2090c1498403137e426c48147f7a136116a3e1ca6715822b149218ab88da713ac8f846b99662276c56489628d5f1e3c237869f910a0b0a07bc0f712c119ee11880288c4b15748088a0084af189413082571a31189635c86ae8703078c1c04613844e02da303d121145914d64f089b106ea26e2273cb9706ea2fc225dcd8101ce351a13ec2af0096105210bc2170809081613e8d871b2236ac603820484fb23fc1ec8d8304fa3622235c5cd1e590a867fa8b931aa108f6300844e845b0ab41068a1681f30a8407c823d09760a0413f81fb055e16bc156829314c617741ce8349073e11ac124822c88d744e423544bb8bb609fc2d782ad03f60e7445e81cf073e243c0cb869f11724412065d1d9019646d211ec0f905420abc07d8455047a16bc53182ad04e2110c8ec85bb14a209fc1408231045e1e1c2e68271044e07ec149836d07320c442bf855d09ce133439186910e5a12ec47889330c0e184a25dc62524322eb211ec2a1055a09c407c82bd0bb60ab413881fb019e405c1408231045e1f6411e839888d70d14605857e847b21dc2bf869f0d9e1b4207cc46b05420ab411e82bd049209c430080f9052626fa235cc33047b08f4235871b080a0a8415681fb052609fc14084bb07d60fb421e80db213607cc29a857f0da22ed42ae90cf139912ee7d88271049203e44df446b854211ac11e85af14c6024c89082ad03f609fc56184bb22720e743ac81f30afe0d1225dc2a108d6024c5618b93047a16bc531867922a607ec118822f073215fc38d8681097606c22b8c14113fd11ae1fb88fa88832d6c4d282df1699))) (q (q (ReplayFast.packedGroup 6 0x21e30a86190916175c11b834103e206fc23e401f80c2050c0a2819d2032021c0428b8903da0c2400f83e50492230a00fc01f09350c2613a891a833b01840a1813d028a0acc030800b014e067448d8237940a0e720cec67b0d5d045646b8115117103b60d8856d0d5503565a68bcb16b1018603085bb073e04fc06a80ed033a2d241588c03063e25da0cec5bb001603540768061027e0e7c149861b07fa08dc18b40d580c204fc1cf800b014e067406a82b1055e02d405683090916100418f8c9716ba25e44fd8abb157e2b1456090f313c62182184c1f1223e10142c286150ac2231411c881881ab04fc1cf8b4901a90676030813f073e002c149861b07fa067411bc2b1192e27ba0cec3fd0016186c2218061027e0e7c0ce81ab024e475c3a8419d827e0e7c24381a3079e0c7c64b89fb15762afc4bc8ac1033a039c43f40ed92ae03da06ac9a51376274c7d589d480c3002c2c8806107fa1304894847507e60f7c24584830c0616ec06a836d073203b407b825905623b9c21740f78f0e405407b82371fca27043298694846f24044ed40ed8016180c2c880610906122c1ef83f307fa11d489484c101aa0e640d582b1147d03561218275056206ac06a8b491aca396c6958e5f1ca600b4295926c81ab029c50f8957070e326407687e70b81018606a800b0b22029c24c82b1089601841b68265073208dc12c901501ee25bc4ae89d51516273a11bc5d70ba2073c30e861707ee0ebc2b6864b07160b4a030c49905620ab4107800b0b22090c301802300c20fdc72b8e511aca397c1848e1c80c30c5c7288e5b1a56018472940238b2209cc2e885d7014e287c4ab823704b2187430b8453089e06fc01181d08897126415882ad01aa11c400543af8c3a185c1fb8874871713842ef87f2830313840c0824082a702d405688d100520456237815281ab002c2eb8499055a264406a40ed81da12ea089c44b1a79035624c82b1055a121c00585d10bae16ec9208f8f10120454089838b075e287c06a44998016164440a447183463fda225c0e71af1096e6898da504b6361221cc713004d10c643189be86430c8472c44138cc21b1436589dc85eb093417a440b881624da1fcd0bd063d0fb64a788c887ab029c46f43cb814e10c21d8c4db14150a3e069828e8713029c3ff415783f6055a1b3c7090ced0d8e25184d0866307e428740af815202ba18cc3c307950c2629b83d486071aac3ee42f58c1618b2151c1fd0fd906fe0fe82a2833306fc0cc408d8066023215fc2fb0515019e1fc806685431624202856b04e108ae01286f7057e27d44514117822e085a0c4c3450096062210eceb90a3237da0e8c1cf03a10706164815d03923e920a3c0130711048e0a0813b0051045e291809321ee25b401483ed218103b607780ed1a1d03661fd827481ab0c5c29a401d8716071c0e0401783920072005c117043a048c0058017022e036445485ad0a9246bc19b8213217e122c18885e30d6606340538143017a11e4243814703a20354481813d060507463b3836681ab098c06a40d9822e074405e8123031a029c06c853d0ab63d2c1fd91af0872240c44c81d59622496459340d98486005c4278007022e002c2458123002e13dc47388b7066203620e8c0170286002a091c117043a100c08b845b024615248d78ff48247045c00b83f708b6002c13a833105423c6c484400b822e002c10e4025882606c2005c025022e06340e88025022e06341b18017068a00941cb81171182178c0c680a70246151c1f983fd0bc246bc2d683b11206075405e864303923e74891800a83ab0d14830830f16ea28aa005c4830015048e00b8345004a0e5c1b68117031a178c0918271044e0bd42028065057a0aec11581471f6210f484a8b930b5206b40ea8703068a0bac00388ef09ee0c22185c9b513750bd608b8017068a00941cb818d0bc60fdc22d82f5017a07b402582bb04622424352898085eb116c1fb8443044e16bc00b834505d600941cb836d022e178c17a8c3d0576180415089271f92426438181d511de0c26003831906160c2218cc0070632266416f8b36863313ec40e87ab13e62c0a185c81d0f5627cc0038b0085eb1374150422b8d9e1b244e64123822e23047fa8a3c804b045c10e8117002e0d1c2a491af031a0094133878e804b045c00b83470a9217842d680a70bc646bc188818d004a120c23a83f307fa051c1d88903024602f425582630426029c3b390c682472304109818d1f2a02ec042864281ab39c473c8e63245635a2012c017068e045c1a18025042615242f085ad161606340f680d508b612d420240d581aa036c08d40d5814e0c0c06a8a2c804b045c2f18017068e15248d790610686048c8918024824715242f085ad0bc61a8c0c682f50b69005e08b821d022e0c6408b8123002e08ac185818d06c714f413489168617045c00b81230456112c1cc422b88f2121c8e7818d014e0c4c670818f21ee004c82582750a7a100c1fd878b114107462a48265122d048e08b821d022e0c6408b81230a923bbc00a818d03a2287c1cc830b1429074608b81230a9246bc0c681d104ca1e3a0e8c117024615242f185e10b5a3bbc00a91af161606341158f9d061a08bc1b181cd03a108ae08b81230a9217842d68b0b0392074651687831206395c00386ac8247048c08b8319022e) (ReplayFast.packedGroup 6 0x1b5c13880a704661a82063c4870d92074c0ce40bd82a6007c38c866b0baa164400e80a70426099419780870dae1dfc16480d70359021e37a86f702c2130200fc1530b22007c30e84050dde00740438399147e1a6c8aa854904ca17940ab8eef0b5a004400a83ef1c4207240e6836b20ae0c32043c01f0c3a054c2c8801d014e021c23c8487004a051409e8271022e0362043c153072e164400f861d080a0f84376801d0d364554121836d010e09c406c822700ca085c07685af01260a445c98007017a136c65b845d018e26fc0778774818f263c24f8996817b029c05e8188810f007434d915502a615241098265065e055c088401f803a1a6c0a98591014e007c5c788d4803f054c2c8801d0bea0fdc00f802504e2089c0f9800708860db41cb814300961f1a012c54917f5007e30b801f073228fc34d91550a920994043401f803e455434d83970d02185c0128271095a06c419884970c4a12fc20b404b96522c0c9188b24804b12b4337401f88e612148aa869b072e1a04188861704860db4003823f0a7209c425681b111da007c0c284db0d620e841a28025009624dc0cf8769054600ac102810112e6031c1158dee818f080c063876d001a041c77a82791c6108ae6f18de71bca36ec2aa8716820314641ec87cb0faa3bd43a681371e3a003413c8dbe80970d1417c804b12b5007e8aa869b0d02185c0d88691000e133418885bb017a0b5c25e878709c2341c025805d094a0d14115895b02020924435801e8493001c28c83d90f963bd43fc8d311f46376211fc549053108d620c84c483db001c55241cb89821b5a0d6c28b02b903b62a280ec833b1b443408294803f007c4cf4179803a178a0a9c01d0d0d03de4a889ea81b30a8416740239a32353418d8d28803f1d5c40b89c0803b029c00f801d004603642e985450cce104c33082dd055a1e3a06cc01d003e1b2c36285d9081200742ec801f014e104c27687f70339008e00e801f014e19ac45e8398803b008c00f801d1271018616f895c8047007c011801d0a8a122423b848d090a018407b8243041a03640a982af0526029c8a98d4f2242206c3ce8179141d054e106889c81ef007c03084890cca00742a29153207a03b60ab82ce81231bbc4f8408782ae0b12030c01f003a15146a7841f0c0d008e00f801d091203e200ec01f0912007c246848500c200742c8801f217202442dd8275055a0ac410781ab004603dc2718b48803b007c03090b90c7a18ec2a28411129202442e885bb03e2072c271819d1f4e0b3c77482af055a007464b895480c3007c04880a70cca23142c28061041a09ba030c0a7003e199446285850a8a17c41888485091a11dc04885d10b7607c42b58569080a187422981d301da018419f8c9702a60abc04382f3035a21a4447817992b2134a043c1f1010e05e4184415385663e541d6895481db029c00f8665118a161424285d10a8a16ec15683351f3608647ca80ed1e3608fc0f640ed847603b2048c01f091a092400f8545082242e4048859104b216ec0538489090a0e641428153143a071c91c8f4d09a5054e121836d0526029c132823502a603dc4df80ef1a7223fc68b42858a8a090c1b682930b76029c1428a1d247203dc750897b056218fa142c29304ca1dc20a9c15303550966124801f0c3a185c27842498122164435780a7003e199446282330121091690c8652812302441cf41d19a7e093470a4091803e029c04885850c32185420688c48123024400f8339003e0a4c0538665118a06742b583eb04920fcc218419d89121012048c01f0ba215140538665073a073c1c6801f0cca029c11d88c480c33d4c413401f803e1764005401f814e002c0488585118a185420083fb0c32018400f82190ba219bc7cd82ad0bae067422782f70d4e09140e885110aed0916053800b0bae174422786a700c20ab43378f9b066e0b4c23884e0833b1584792409180c2007c10c800b0ba219bc15685d7014e02440ce86a90be247240f6905505f2256a0f6c869073a230c27084d310650676048800b0ba2018400f866f1f3616ec0ce80ed873a21a4417831704890246030801f04320ab400585d10bae029c0e7809105e608fc142409180c2002c00f82190ba219bc7cd85bb014e0674076895503da130445782fb08ea02442e083ed04b1024626387e7098602445ff841a85f7175c156851684b309644b841ed80161744030801f0bae0ab410c80ed03da029c0e7861d0c2e0ff41fb82d3118a08ec32540ed8016175c2e8801f055a0674241851709c2029c0e7861d0c2e0fdc22780ed04761aaa0f6c0a7066611e409e88bf12b50676030800b0ba2007c3378f9b055a050c238401f80c2002c053801f068e0d140ce85910b0a231417b839c833b0674030801f068a0d1c00585d10bae0a4c053839d039e2ed417b83af0492192c46283f307d610c20cec061003e0d1400586af24e6067424183df05f607b44b088f085f706ac157827d8bee211a11bc4cf139d0676030801f0d5e0d14005819d03da08dc20282a104fa1a2211bc0a70c3a185c3688236833b0184357800b014e06743158237846623120ced2730d5e157426d8087080a0a8410b8b930d11021e2e8861d0c2e1b4446286b103a5007e030800b0ba2175c053801f0b22161430c8615118a051409e8087067a0bec227839d0681)) (q (ReplayFast.packedGroup 6 0x51c2c0805d0935051e13880f301ea071405382311159008e0a3809d01ba121c20083fb046a080c2698022803f007c104801f013a071c0fb8205956a15920fbc09d1109071e00f82691346007c13481c7040a007c0fb826b056a09a48c8840104d616242c782430f5e02cc053809d07f6090455187010406134c1924205803e09ac1348397038e0ad42c4858f068a0a1c059840108061ebc882846b0dee132c2708496840702f4491821c83fb076c0eb8a2083ef100c00f41a383fa37420cfc79705d1007e0cf8a3f0732023c83e808f01f6068c0fb83970622023c0cf801f040602740c68b85048624cc2328007137e1cb43088b26840702742ed8940803f068c047819f0db6120c06c84d909062e4c00f41fd9c1a2c3c69c41a383ee023c0cf809d04e203ec3d7907d04661c6c0fe85e3040a02742f182030345081621e8ff50c023c542a889e88407027400385a283fb03ec138823120fa033c0fe836d013a22b417e87d903f2027456e88cc83f3151c07c41f7833e0d120c4c4830809023e0cf8a3f0732067c10181f9032e0e5c0fb808f04e202740c68345014e033c118900901fa24cc187818901ea16a207ec02105f203f2101c1f7011e027416841f983ee24ec04741f7811e06ee04e879e811f07e40dd81f7033e0d1407a80f302060e5c0cf827104624024047876908cd07e60fb81bb01ea03cc0cf827103f208c44a541f7833e06ec0f9c39704e2344400382270886012a0ddc19f1019068e0038add0345067e13289a3033e0aac1329086833f03ec1fe819f013a03e4099419f9fde067a0d8c34b059606c20cfc1f3092e1b6c22e826506da1a344d1820d03ee032c07d84430422067c5d38a9917e212cc88288b3045a2f920cfc2451796067c0dd80d483e709944d1820d03ee099426680cb018e071e4ca910483772a140968a3a835b0c8c2b341a3813a286459b8b3d244a2c620cfc09d24322a145d48a5b147506760c688c1052d066e33c85b88307179c1f7418185b62a120bbc4a110690476053835704720474326416d964a457458841619d8a351c76088131bed055e3978dd682a7200478b406583f20194014411b964e0b6c588408f811e046c1d581ba817b2d7c17f8b58804702f40118055135a008c47f915f10de37f2089c6ef0dea417c24986d4820314dc39240bd9c9637cc18d8ec2810f14c42e54017802e040405e8591010e0e6476780a704e22024469888c820302f42c88087073228fc2c8801104ca43ec33f40bd810e0e7a00bc017010e00443118591073d005e0438403002e02f45ba839f073217dc0f98a3f0086192205ec0110806005c0bb80bd0022100c87d8087073e0e640f9888d0cfe3db424b81a309c102f622981830022021c00b8403073205b437890fb11c207cc543828f0cfe14745618ad5061900ae0218222802f100c0438017073e0e642fb81f3147e0aac1624017810e005c1cf83990346223200bc403002223847db80170806021c1cf8399017a004430180870526100c1fb8399073e238400b802b092e43ec37e81f30cfd00ae5c480a708e600ac05ec08b0172010c51f402b89c21294121894d0056010c29c827106ae19143968101017a3a3c3188e36802f004420188e11f6e004420190fb11c2005c2fb81b0818f0d8c5ac8a9917de2e9c4558a48802f0044201808721f623841fb84530886005c24b845d073e0e6415b8d110b9a1bf4063836b038e13242698112802f0e7c1cc80a7056e0ae468885cd0422083c0488723002e0602043c0870b22054a090c57d140d021e04380110c45021e2018153024209c411383970886021c003804a82a7021c3434121810e048402182a9017602160428ff68243021c09083970d0d04860088403066e110c043839d04ca084c09091911e490486090845d000e141a090c8e1026a125c4fb8f090242462a0a2c0391a09045e1e282cc820314641ec87cb0f9a1fe439089d71b8a46246f840878022021c2c888e11f6e188c22986af041a0e5c15c82b51e02040431482770b9a189408b80b5033e105208bc2eb00221644311845308860e5c1b6840f0f7219c4414892b0ef902f66e88e831d023a342aa820a810f0044043858b0b0a02f4053839d02020bdc15a82830a49040615c8f010c520d1205ec011010e100c2c5858507f61444197821911f20e7408b8497017a0aac13e40bd814e040405e8524822f1e2446d80a708e61dfc326852502020aac144838309b63d6a080c283056d021e008862307ee029c04382b90aa23c043148345175e0e7417b88dd012203b61c48524810f0cbc87d80870cfe0e72043c32f0432238487d839d010e193405ec46f1409021e1ae832f066e086410d80a70be2021c45c8847056d021e0538473010e22e415b4087814e10bc0cf819b08d201741a64011803a004404380bd0a060e6407686c50d9615140804111845e426a080c0a70206157c22740ed86be167a043c0bd0cd6021a05ec0110015021e0088178803f085c1384011817a054c00f87190bea164400882711f62101430b83770731004605e8153003e1c642fa85d50b2200747778011010e185c57b408782a6007c38c80bd0baa029c2c88265010e173c2278398818f272c4ae89cf0c6a274a025c04b142502f60a98397003e1c642fa85d50b22029c33580bd04e23ec42028617018e) (q (ReplayFast.packedGroup 6 0x3ec40d08183063e1d2a0d0c2b3057a0d2c189874a832f065c2774199814e1b24367814503a6063c479829302e60ac41569267090e067422184cd033203520ceca1f045e04fa0ccc1990df6289c06e8483033a431c09f811a833b037450f811a83330d2c18a418f8d9e05cc0a286c903a602742438199161606740df8343031e08bc10f418f8686063a0ccc5490d86063e18f800715f105ce0a2801f02e6243c1cf417386be0e720a2c9a3028a0ab484341458d921b3c0b9818f0bb6029c2e98199028a03744488bb9027e289c15989df04fe0fe43a54199813a10220c7c09d090603e20b9c01f04e609b41e684030e1905160a2893f028a063c1fb8172831f0fec0a284df027e491419d417386fa28220a2c09d028a065c00f890f07ee0fcc24380f9033a0d6c3ed8344828b007c1cf41418b5a24f2097c31506862be208dcd651c3a09ec728410fa0de3e9a07ec82f04be097469f405b80b61b5c2f2405b8b56016a076c007123e196a05ac2b100e502b604e801c8017007c132820d00150236019808c814712dc5c9408d8c1614a4003808d0a023c8201cc3d910b60512015c0ed0c9e02d40568173008e006414980fd1cce39fc4e180390166046c05187771a6e3cbc08787cb0f9a373c38f87210a9a00ac121812f08860fdc735855500aa46641f489d722be40cc16f8ba6825f39dc311924901ff03bc4e840a38faa3cbc69b403982e6011c05a80fd1cce35b401c8019138648540b980fd016a06146b682930146039c69b40fd816a011c72880ed016a02b40b98019138603fc09780fd031e325c05680b501da00640b989c3025e03f432782930d6623fc0a0418f8c9e1acc0ff854d0056090c0a0c60b16b62fb45d4851f007a0cb44fe87c8825f02d400c8e5a81ff137c076848d035503b60b988e2816b02b450f80ad02e6137c82f813f045e191c76c8368815b137c0b9872a808f011c00e80b3015a12448ec8f48815b011c00e80b31455011e24488e28033011c47180ad09be3b5c0239257003202d413382c8816b011c15c80ad81fe00640a080a70a7e162402384df016a02b482f812f133a0e6433180ec8283006402384df0282083407f92570b7a0b120a0c0ff04da0062097c0ff014e14fc00c85890c8203b207fc019008e099c15a80a70b120a0c3334047803a02cc1044019803202cc00e88e3091a04bc00c80b511c614fc05680a7205e3c0c2c98fbf02ba48e407f86b9034d006600c853d0a860ae200cc12f09be28ac76b8ed9028204ec0238a1b0032146c2c940479456137c7ca8fb5008d05ce528801c82bb1b34363840d13cd04be38c85d9014e232c26f86d881ff07240b9851a81fb17dc26f853b0e32029c40f40898c123c82001c62f001a000c3fe83d8802f027400b4047803a0ae2005c54900161a4c0ae400b811201240238549014e03f40f8800b12ca0d0c909866311660702005c089009203f40f88335001503f62a4832f01fe2592044c549060a16bc04485f70bc102262a483050b5e13d4324817b01fa3e9433740738a92029c7cd9119008604bc0398b430b5e0224352818f00ae02ea0c7c23104660afc292412f808615240978ce70bc6027405d412f8bee306a039c043223215249338b750d26256a035c2272209009e0a6818f0e12078c27d881d100a43e442f86350ce6469c44f8027182e04bc035852b13ae041c039418f80da0e5481a40638c62041403141838342204208ec9f915622abc27c84388237046c1128ba6823707a43aa411986f20e145a24115813a260c04e85f70c46110c3108953013a25f40f086030e0626144c4838f207e009c44f903310fe2074017852b100a49b487c4037806e081a089c31d22e503fe15680ff02263dfc04e801082270ab40f740ff855a15248d7826504d616bc156809d1e122a1c0e480ff01d613048a440ff813a0ab4645801081e726bc4ae892b13a503ae1fe801081b31c3c1c040cd87662aaa02ec00700ba007c22180cd013a046a066caa9156627e49128aae81972ed44d1406586be242a02ec05d01960ae410d8219144e476415b86f900c9032e00f839c80cb029c141806481530744130824f1a3d017600f839d07fa033c05380b101ea02a410d82ab210e40241af86f700b902a605383450aa22ed417b88ba80cb073c1b582bd0229017608e88b280471c54075401f803e008c104401f814e0174011801f0732019413280cb128a2892032c80d00bb008c07d800700ba06ec221809d0bc6065c1cb9105044e012a02ec01f00460cdc0f94023803e029c02e80cd00ca1ebc496802303ee0f9c20580a90245008e032801f00ba0364066806504d2007c02e8243008202cc6288119031e23e415a9191052624b43d7839906d61bec08980d10045033602e801f00ca0364066801f013a07e407c82af0922210480440cd80ca017400f80cd01b341f41f340cd80ca017400f80b3101a099410882ab028e01040c786bd125a029c06e8399144a060c08981ad09c2134c1f98a0c80cb0174053801f008203cc07a881103320694054889b073101760328269134601740328269003e02ac49680a70afe0fec0664065803e019402e8337014e010407f81eb017e022424580d881ff010449680ff042a13f2032c05d003e010405586af027a01940a3c48b08090176201801f01e603d419b839704e2) (ReplayFast.packedGroup 6 0x34e42b18d24812704042134003866e000c6d3800b81260ce400540938126004400e8f7e8127027404980a581f2020a049cf9b1fdd020e012805e80f30aac0b3407184d63d82006c2a9003e3d7a001c00706720cdc6d4832f0622364c3188003001a36740388da500f23664041860b01121aec2418da2811314c42e2865e80f3344c6c9863103ea1fa403c80838b2a16747a78d8f1e360aac61e40798a6201e40448d9e80f30f0c29882610c160fdc6cd85550a1204ea038c003066e001c1358f611b1e16742008d990fd200b401cc4031b3d00b630691c4801b0cdc6898003067236a400385310b36003410682ab1b1e00b401c8d9907fe367c30685c710761f5c6a4842307ea366a01cc3370006344c00682ab1b1e020c2cd80070736498a016cda5005a02346cc402d87fa369430582610b76188c573400d8b360f1c0018339066e36a41978d930c6207d40038531001a090c132826b1b1a36943058170801b166c1e38d13008614c47bf8f691b3236943f49263238a28a43e586030d661dac2b980cc800b0f140384003866e000c0068d9880070cdc6a980031b1e01e468983391b52001c29880e70ef1000e19b8d531a2600346cc800506720cdc6d4832f1b26001c298831101ce000c4c58d9c8007039c318802d123a368c13b8531080e16dc04980cb1a0236840018778801b0ce419b8da90906368c2dd86db0d76354c68980e713aa03ec1ff83f11b4a402c6cd4005866e354c689802d067236a41978d930c62315c62c80070a620c4448e80390f961f543cc874105e200340848005021a029406f80e50ec9058632f8fd91e5d05762229232828f168c04e8446827f04143188a5881971a7406540038a6e000a09dc52d13ad04ce2eb81f8804b02740124121800e116208fc4e506cd03ae0fd88b881a3027415c8025056501be2c685d9078201bc467815c815f189c075862080a302740c680d10b450096012807500a100960038103023e16bc099856502c200943ac839d02410096028811f026605842d78565004a476406781030592001c0578121992e2aaa057c8c10206001c057836d0402466c2538fa50a463ffc09d816c804b0094028411f80a203ec012c13f004901462f182af01f616bc2f1889301f2014409f827f023e066c09f8051023e0d1c1579067050207ec78582390afd047e15791d920ce09fc2d788930886014400380af027e16ec0a38f0b045e100c64b8935023e0c4c18f848719c227bc1908f4d06020e14090414784fe16bc2218051015e04fc2dd83f9028e1f0c1b8888a82c304fc00f90dc828f10ec13a414183f21772057c141027e051c88b81eb168602bc7fd9104828f137c0a0ca510bc504fe2a291af0a8a16bc0fd8a630cc2104c06783d48237001c0ea407580ea046c2ec80f9003a3fbc0a0839e823700742ec80f90912007a03ac13f223a01d408d81470799046e00e807502360abc104411b803a04fc03a84a3223a046c158826d028f007420981888237037414980fb07fe046a03ac01d027e090c06e829300ea09d415880fb094634ac72d8d6500120ff4728413f828e04fc00e85d90bb6236415785b1105e058209fc5d9027e396c4178ad115ce280c5748611244a2b920b0c0fb08aa05da0a3c01d0bb2176c781891082830074335802481a3151c0a085fd01a1051606787d8825f04bc38a870b17e904be5d48707175903fe30680fe801314b48af80090ef1016e29786091dfe0a9a00ac5cf0baa17642c89171002a1c642e7809d014e17540a280110bb2185c0f8812f0466016a097c487028d005638c85f50b9e02742ea8145002217642c881611dde416c00a81f11f62101430b833106ee1cc4003812e82c3175404e8591028a004486e85cf0bb245c20a3c6c90f0a203a0a2c48909060ff438c8591039504ee53a82211649016e053866700b5021624a847e808302141068c0300820aac439813b0d3d0216042845e823b391435d8e40810b021415588731e49021615580852031032e0b787ba817f0a0415e86fb16c2083c45240b1933a0dac0588a2681231454285801d013a1772047c3fd092d01ce00f88b4804b06240398091030602fc012808f1f3502fe04e809103062304039801f134648bc2c1824a812301cc0a28189013a007c7cd80bf01f2176c7fd80a7073a0fcc245839f176a257c152809111e502fe49687af03120274460840b017e0fbc04e82d1080902fe49687af00e6007c7cd81451ff632346fa81eb017e0e741cf8041019501ce0a28ffb031202740c1811d0f5e24b40398275192e23042058147191a37d40f580bf0082063a0a3c189028a027406e910d09420fbc7ff88a1028e05841a39081240101ce0c18072823b060c0c4814500e611547fd8275192e065c020811d028644da08ec127013a04fc57080070239065e13a818f868e0c7c0f64183828a060a0c4c145031208240c1c2af1ff640220b9c5370cbd05160a28173031e100c0c1418f8d921b3c04e82690811060e0b981830313027410241838d9e05cc29e81450d92074c05384d9013a0a4c4798fbf0486099c815819701f61ebc15780ab1f3a148450f83f907f617e44918483116d05ce0a280a70d9e1b240b9818f0ba6176c0c181890332243413a41999f6208f47744183814e1b24367814503a6063c479817301ba11540cc8197033a))))) (q (q (q (ReplayFast.packedGroup 6 0x7d419c856f04d6150c1fd8e81078a01542018e8500921f7c3d0800f0af601dc07240498ade32f42708473002e12947438fbf0c72383407284292411001600f83110006023c01a800b01be010c051832f06720cdc002910f10a61c84024873704d60fec20180171d0a2ab47d6843f0ca10126001808f0f3215ec1a4871f00861ad435b8311006a007c00580df014618c40fa836d009238340b88e81078a44542aa876b0b2e1baa024c2510b650016001808f0f3215ec1a48ef1003e0c4401a800d0016037c02180a30d6a1adc0c3818b197a18c4017810503ea001474580491d0205c40a78e0c80931c7c1e2919d0aaa03243b5859711050016001808f0f3215ec33a801f062200d400580df0086028c35a86b7197632f431881f506da15bc1fd887b231a3a042cb80048087007c0068035011e002c00183111d1a215c74683c3199e334406f8631005e04141ed91ff128e1f2c0ad81591542024c3cc8705031a044a00fc00d012e000c01a808f020a002c188801f09060ff40b38ea5000e062200fc3fd0a62003404b8003006a00bc04783370622007c2418461021a3a8200fc401001a00d4005833901d2010c00f862315ba2742021c48300060034188803501d2153c02480c10526021c200816d022d003601a800b00060034021804f08023ac2027c02f0a560ff41f98ea50b4a3a5a021c00b001a35f46678cd1011e18c40018035005e04140fa83111d1a037c1e180631d620584797856309622a8438287cb030a056c0ac86830f32010c08986371c5a05ac0278f7b0b42154c18c4063801600347468d7d19a200d40478003062215bc0388e2d078618c4017810503ea158c25883db1542024c0ad87cb0e0a1e64027857b022605ac072400d801a100c1888003011e00d40068f3d00c61004006854304d60472006c00d030a0c4403e80cb08ea120c1f98117011235d40038d771af2182437f408980160ce436d808f0c62000c01a802f0622010c3118add0262389c750859d011104c629881310b4a3a4a098c6bb17e9045e00583390db63aac35d862315ba2fd2065c3fd00fb00340c28531011e18c401a80030622028c745807d01963a1403e859d030600d2065c59d0195028e318802f123a018c664846308e6331203ecd6f0086388a031c5310c6200bc04983db15421adc35a87cb00fa1f32006c3110006023c01a802f001a167408b813100c6028c298863107e63a2c7428609026f000c01a802f011e04141888f75026e0d243a381710e4238343b9921a80c714c4318810503ea10142418063026e1aec7558745027644947494131880204c209dc3c507923a4c23d8e908263150c13581170146047601a833907f63a14077860d1d0218cc70680171f7d045e20183fd0a6200342ce80a3011e18c406541078aaa250a065ce8b006a023c0fa82610c160fdc08b8e808147023c2b18002801b023c00185630a62000c01a802f011e04141888063026e1aec3a2879902260e8405180cb001a120c6bc40cb890638a2051cd6f001a388a01ec3fb1d1500d60058d41011e000c1978339066e0c446a186310a6200f40518d3d0d7621f4428879902260e8401a800d1a461674098860d0c1634ec1ff8d3e806b342c7de803500c5028e241803d8672350c298808f0c623094001832f066e0c441b68d3901961cd41ed84b1007a1f2c3e887cd03ae1adc3cc88390af604ec2b78f0e807b00f4049404380860aac86f400d8672003203cc5010af1003603c800c811f0cbc692808f0802028c1978e368147023c1fd80a28203005c22d40a3831e061419783391c8e000c01781730a620f643e888390f961fe400583111c72028c71f81071f462cb425286b309c20472051c32f0672391c001802f02e614c41ec87d50e820f4c047800b062206640808d631c82100c71e87e1109638ec0518e1a8333023c1978003005e05cc1358198831f0cbc19c8e47000605cc2988311005e0f643ea874d1e3a023c135800b066e063c0ccc5a700e20a4c70d859d005a100c71e418f9c7e11cc72386db0356390435d8a9e82e70cbc0058e44811f05cc0c7832f0672391c00583370db6047404741978c1645ec41e906c811f110c047845d17ee2fc4527863517c5063e19c832f02e6002c7238e451c8638f408e800b06721b6c304862317e905ce0b9832f090638da0b9c32f0672391c001800b1d8e00f418883db0f961f543e887f90e9a20e40b984731c9a393c0468d2682e7041c5968fa31e3a1acc252924e827718c40b986b5221e1c143cc857b0cea12c40a5856303ae044c0b583c300fa34fc0c7816507521d3c09d842c80fb158c25881d70f32044c0b5857b0c6204140fa803d0786063c1d4859d0ed6013c07285531105013e027807d0e39063e33a83bd029604140fa803d07861ed43db87b310be06f441685130192154c30285970bdd06360b586c10be61d4c438900d009e06f20c4c0e90e85060e304826101de1f8c421879705c905b61f9816c82e3099477440898d7602220b6d00b1d25059e6be81911d5904c669e8d250d7618c4044c0070111027e8058e8080d31d343a08131001e01a404f4153a0ee410a09dc553221104060c881011ade35fc6be81a91ac5043635d80628213041c0a94101806a00bc01e8d0c81cb1d8c432851281bf14c429b8e8c819b0b644db40cb9a86) (ReplayFast.packedGroup 6 0x1bc1bf9267004a1e4c8ae402780ee01e42d8809d0d0e016c04e807b004e412403840278e322eb404e92210c06001c01381dd1509009e0c28719175a02744dd8603147601b45d181e7004e3cc4221898d05cd01ee04e92210e321bb40f4839105b227542f6896f22ba2cbc26682370f8232dc402845d139643bc4ae407980b616c4572809d12fe079c38c8ad10dda0dfc8ae8835165e133403f8d030f8232dc288880508ba2b841f0849c80ef0274343801d1e7101c60668b9080d301bc02e806309aa01a202ec05d14d501be47b8ae480d32fd416d8aea80c7194c5d3405f953a2e6c8278bf680b72ba402d89d305b22eaa02dcae9013a016c5f9405d83022a6a02dc2db17550156019802c80a304b453b92190366110c78c88a6809f110c00440498bb243ec0164039841a02742ec8719005a201c09a8b630dea0f44780806f003245dc443833f079a0d841874033813a164400e90fa805b176438c812b0c41007e26484d2801300743114005803e0d12000c0011b4a00b42008d98800300042b7825b1b0a00246d380051b3e00cc6a9805b20b21cca019c0051b3e00042b7825b0012369c0198d9d1a263614018802d1b320124022808b01760a4c8b6804e806700246d386090002344c6c2859b053900060168d9900aa00046cf8005805a0142000c0011b1a00246d3860b0a521cec6894001801215bc22186231b4e182c2948007005a36640248d1304c203bc002899b04ca08346ca89a907e6366c2aa916b000220dc1c2819e805b344c0048da7005a02346d2402d807200246d38033000e00b42cd8d9d0b3a363c077853310b61f343f8860d231d012668980491b3201746c280090dba369a02ec0491b3200246d3805d1b4a0234689405d9a26150c04e805d1b1a014c1268d130092366406e8009118e369a02ec2671f7d0126024805588023692024cd1300aa367c07d80091b4e182413080491b0a0284018850101d9012604e804904c22b9c0598a9b149600246d3852905260374155820d1b1e2d6c17a917b1b1a210c1328797005e0ba202ac0091b4e14a4024829300aa0fc46cd85551a2601746a982ab032e363a02ec3f11b36344c004900b1b4d0156024829301ba36146898f1107e2366a028c3fd1b31012668980511b3201246cf80091b4e023402e4051800e01246cf809d0012369c1ff8b270c163692024c09d0012369c00384fe80130024041805e8013001c68980511b4a09840248d99003a23fc06e8d8500120152028c0511b3e186c29e80750bba2ad400e405180923664221801d013a03e46ca8253121a3612024c483000e029c6d180631b3e01242a3805f013a1ebc840805100ea02447cc830309a5017e0318d9f1a26007400380ef13250126689805f003a001c0318d9f01de012444b8d9480bf36640248d9504a63614031802501f60ac402f406387fa36640248d9504a6361400380b51aa6344c12e80e7001201762018da480ab0ac46a9404f87e6366a024c011013a0292017c12d005d010e067827f060d00f613f82c7058608c437b8029104a0ed201ac27f060900a6053827f02fe0ed4159817b041e00a4118869e805f0e146ca401f80060d0a007d0491fb900362fb8c32801707640ef80f6800b04544c34003800a0ce40018eb3001a3a3c0058eb5011a00d2001c00700160ce40028eb5001a3a3c2998003006a00bc047810506220db41fd8e9900aa003c3e587cd0f9e1c7c3cc87f1107e100c753802d0c1a03bc22885c922be140428285970b321c2412691130dd60bba007c3d71d1d00360058339000a3ad41f9800d0a521004759400d8672001474c803506720014001802f08020ff475985a51d4d00161888003011e00d400f80430146003c74583fb0622000c0478035001a007c005804301463a0401e800f1d16001401781050092173420190c0809301541e28097053e388c80687392156012201ec3110006023c01a800d003e010c051800f1d160014017810503ea3a0c1e3807b00d21f948cf803d1d02108c024c4031d0900f600f83110006023c01a8043014600f4007c0050622000c0478035001a007c00580df0086028c318802f001e3a1430485a5026e3a02007c3f7013d001600f83110006023c01a800d0016037c02180a30c6200bc08281f5000a197c42888590f321cfc2bd8349001e3a2c13583fb08063a0474283c500aa212c38e8e2300f6244c741400f800a002c00f80df011e18c41888003001e197c42a883f10a61c8442c87f50e7e214401a800d0086028c0ac8191030e013c74286090092170c3428078809f1c7c1888003011e00d4006801f0086028c0178105009e3a0c1fb8e81078a01548ce900d08421734711404f8622000c0478035003e002c06f8043014618c40fa83c70b36041c3b5400f800a007c1888003011e00d400580df005e04fa002c0050d66007c1888003011e00d40068043014606447448185005e138423984a502123a1a002c0430d6e1acc00f83110006023c01a800d0016028c0c88e89030e061419c833702b2001439c87ef001e3a2c0248e8500ba13842398101094a3a1c21091890ff61e6c8ce8942809332ec0748609109611442268e231466108421285cd1d05003e001800b003e037c188808f000a21448878035001a010c05186b70d66064474481870316061465e802f020a)) (q (ReplayFast.packedGroup 6 0x1c0449219244a0db42518a3503ba00e4527408b8016009c1218a3b150a24144838b9113762e9c17183bb02d62904272870f1fa61e543b0809901ce038404d81290e4e0524078408993da2a141c9915c801f009c00e8591001d020e02a800880cb139c5ac40558b22009a028c01d1fb900de0148a9e806b0994108820f006900b6359831110ce195c03282df13a500a6013805500a200b482986a502fe00a42fb80b9005e083c02280f90eb500b602880550622128c01b8027014e2e445cd89b703b60b7c5cc85f70bb224a401684430cba2e5a028c311094600dc013803d17222e6c51a8b970e22014202ac037004e2e745fb827f010623ec8438055045e2e02041c27f175a009c7928227045e2e044018a4e80ab09fc5d6836f03b6027480b908717ea04bc52786f7044e2ccc09687c10f560d3c17583b702d2476404b88a6808301cc4d7403781060104011c311004e029c251808b00462dfc1cc803700aa00ba01bcb690e222da40288b7a80470c4425180270222021c01b812d01122fcc0118be08113075c21b8b2f17be2f3c3e2882102ba2f7201bc027045e04b40eb83110946090c0538007175602344dd82e1210e44143c8827705021bec3b7808902d60e8c3da87b70f4a1d7c19583270326196401b408d804e04445d084eb025a038c0a68ba2811728ec0428311094605ac01380a7145e29341178b2f0f7a1ec4043882b210e441413b82810df60e8c044c2eb0161021e1178389014e17dc024802d0b1a073a020c3110692021c042804106de0dca042c1db14750106043808505da05ac0038089008228ec4e9867519e22cbc88188e503721f143de82270dca1a743f587b121360e8c4e482770e5210cc7928902810b0274042404182d6021c04482ed000e037404587c50f7a1d243f587b103720e8c7a283a704ee1ca437186e51fea0d441138f25011a0b7c020408d97aa240c219408b810e28ec2ac8b2f17dd022617687a90f4e1ecc3de83a70dbe0efc51d408785da05ac18880270486075c096814b10da1d2404487a9010e1ecc07186e7074d0226678835317561b848ad408785da05ac3d687a90ebe1e8c3d9819319120c9c14d83a2810b0bb40b58a3b1496076c1b78b330f821ef43d587b107460e9c13b86e3210e089c1a8408397ee2eb4527843717c501562fb8054807b033c053803c80ff2df44018bf280fb423411780bf220901ee017802714a2040c03cc6bf000e040c5938a1316062c945948613220901de5bd89cf15322fbc7ab8b9680c3007415a402f805e110408d802700ee01844dd811b004e00bc220820d01e5018601784410236009c0308077845e0f32039cb6905be2df2030c06116fa20ac5d4811b004e00bc2208071841a01be4958bf280c320ac08d8027005e110410682df16d20f3413a82270ade49745d540418f1a2e82017c11b008220ac4dd838513a21c54188811b003600ac8ad802f0f7a300c3d88061004e029c13b827f050626dc0b583a305d60bb44d7822f19d62712020c3110036010460184a3062d018600e82b6808320ac00d802b025a0002015ca9b111225ba00dc027005601bc00d804100c2294410689d9067e09d4320853f0fb20aec0bc82b480c329440378027008208bc0308227003600ac0388d2b1cae03bc16a407180c2110438d845b001a3fd413f84d71a96123c18a4041804e0f340158ceb071201bc2ee827314a2128c6958e5d01fe100c72b401b80de00ac52880270486029c03883cd04da33ac1c4820f0082177401a8073050222c48548077009a006c02d89250df61bdc04284a3062e34ac72e88c71ca101de053812280e7029c46982c280e301bc528807080c32d1c1b9811900c101c6013822f0462029c46981430ae2048c439904708821bdc30082bd02ea02542bb857509b6131c459848104220fe2037c5f70c06294401380070b22007401982751fba238481b820f1dc6098c02d83b1219a01bc1558e1d1cba396c72a884d0a523bcc793406f804e16445288273006640dc11382d504c60c5a036c6971445017e4e9805f17dd01a65cb8a9920862fc2033c0210ca9019689e8b5a80bb10ec15c405b91021922013c02710f20174221805b00ca2b4420180fc80cb16c4013921900dd017602d802708be16c407d8e5700ba00941558e5d11161834573405d8b62009c22f805b1fea421c02e80fd137a222a02ec5b102ed016e013887908be033c1cf839d00da029c033823b0472016c00180d1115a03d40e28bb51ea20b0202dc02710f2117c1cf839d00ce0d5c11c835d014e03ec3d780ab115a016c7fa843d050615fc20e405b80b6009c22f839d00ce08e4053887901f622b404b80cf20d60e7c1ab810f00de0174001806d06da019493380250b9a43ac034860d11ea3184266817d17cd01a669d82551bad0196013845f073e000c067887900ca0b1c15a81331a9d0196013887908be033c835871b00d20e740338239014e03ec45687af073e01b415e8065027a0a0c11d835706ba000c18880070da204945da80eb0d6212e47a8854b04ad019e013845f073e000c1888879019e41ac1ce80dd00da029c0038057220a1a3484380a900d21c6c37d86f7004a0a042df8f030c1e02c4293854123160d6403986f903461a3c4568067048e3f2c090406d800e2aac1b6802708be0e7c56880cf20d6) (ReplayFast.packedGroup 6 0x8c4134800506da000404e800b0dda3cec00f804f2431007e5f7806516f500161b680010bee027400580a7015e0b543818ee303ca0efc09c87c10f5600140f283bf0f8a20842fb809d09f64574221863f099a259c311400597de292486d8b7a8003002c013807b14a220ac43b8001000a0e5c4018040800b0004013800b00f629441cc8111045e116c4818e108003009c005807b14a200141cb8041000221dc41581e117810016000800b00f6294443b882b03c20db422090e70f82217c34589310c9e23ec01f88e28003002c03d8a5110ee1c4441581e106da0004002803b0062058c87340018ade089c01386af004e002c03d8a51044e155c00b887710560784121839908820d2411490e70f021f043df87d30f4a217c422800106da029c0938123064e42840aa82eb112900060058a512136000480d801f11f6011c22d89031d09007e005807b14a20db4016832905d6007c91c84a9215a0daa00fc4cd1da9005e0098066800b155c013800b00f62944415836d0486029c00381ff002e042c026805900a61db4778822906920e640308281027219d40b292610e9e193c3d3800505d613ca00bc52f10b9003e13f80350569002e00f801700160274007812f00460eec01281d702d600a45b48b8116fe432c5bc8699036e13a433987c50f7a06f488487b1036900a600f800b013a003c00b8023004a075c0978027022208bc88285e900521ec43d987bd00562eac1df836d00f900ae1dd90e7175a2e845d1869909d619cc41640298016009c11791050df6421c13b8023013a003c00b801f004a05ac82183a3006e0bac5af839706c90096097802715362a1454f8a7f153a2a540f0811107262cbc27486731526435c3de4023802e002c01380231506010c53f4023803e002c0138023045e421c882827f17222e6c5ca843716960e5c05f4023802e002c013803d16c9007e00b800b013a003c097802713da292c51d8a2f149e0ee4088822f1486421c52684eb0bd609dc13f8a350d32410c3d9882d0ce6291200bc00b002e27b4042800f149e28ec04e812f004e00f451a8a4d013a292c1a4867511fa007c3de8b32803f1ec482182771fea402452185e9035d005e1de800b013a003c0978017150a2eb40128bab044e19d484d9087220a2e8413b827f0bd213ac8748b90802f0de40f0800b013a003c09783bf0f8a1ef441087b1002e426c843910504ee09fc2f4801f0cea008c0148a83035e2a4a014c80b20862e5a011c09d17b22fd40ae8068803f2a745fb90431735005e1bc800b02960274007812f03c20efc3e087ab0f7e21143e2875f0f7a089c401834f06aa2a745fb82eb0dd224bc067810f1736047c5f7400f8016009c01e800f002e499c02b8277044e007c4f68a8510062a7200fc34904c602740118a4b147628d40428b3302d6007c0a88a4480470d24131809d03ae052c012880300462e6c0b5801e804b02745d48bab016e2e9a011cb3300fd007e3e087bd0f561ec43348354802f003c013800b007a1acc00b802914462d3400f822710062d7200fcb4d0692288c08c81fd013a2d6c38a83bf0f8a208484d8b55003e2d7200bc349013a27b454d8a85150629ec0f0811902962ccc17687c10f7a1eac3d8834f06a6089c37183a5210d003e013800b013a003c00b81110946008c4f68a9b150a2a7454981e116661f14410815d1531008e0058027002e003c25181110d6602740148b5b16ba288c5a68b5503fa2ccc3e28821003f05745ac4017801e009c005803d16ca29fc0118b44801f009c005803d041a499c02b80d1004a08bc04b826316ca29fc5b48b7f03b62cbc3e2875f0f26308a005c027001e00bc015800b0d6600a422083970082002c007802b0d6600a42208027005e0e5c1068017003e0b7c079401f804e01c441540178016003c01586b300521104013820d000e2ea403a82b91e0202e402280390e5a182c53e400b801e005c0058399005d002e00f8017001e009c415800b135e274c4dd8803044e1aba005c00f004e20ac005820d002e00ac039805d00de2ea202ec027005e20ac0a583bd025e23ec1b682df175619d40bc9085172205ac34c86d317423fd484d8277044e054a00fc00f005e007c0138269071210ec01cc00f004e00bc134909b04d6090c78082b90172011418884031206055a00fc00f005e0e6400bc00f005600bc013822f072e0e244158441025a005c51f805d22ee31440004017845e0e241cb80a70422073c5128000801f009c05385f7001e020c01c84cd002e04441178087111a0e24792919103920734069805f0796018c2eb88e1003d018e266867d1e4608d4269405f8b0e163430f8701039e06c433e401780ee098c01c84cd0106110c007800b0bee180c01380a7000e413402f884900c6134c03683bf003a164422987bd1fba23843d88ee307ba022c0e480d7011208d42bf846d068e016c1ef80168117009c7fb87d904ee173421580688113072423b823480db001c03640778072020c221800f0bee180c01380a7000e1644106804900db01b402f8063017a489403b40398bee009c05380390b22083402480c68073020c221800f0c06009c00380391756017c5f7808704c62f2a01cc603001e020c221808b0e22009c01c8a99149228440ca892b01aa2dec1cb822f04d900e60418443001e17dc3018027014e))) (q (q (ReplayFast.packedGroup 4 0x40028bad0016009c0048013175229440a089bb001a2da400bc00f1722005c5d3400d801a00040028bad120e24140138111045e0f2c5d082c514762d342f5827f003f2e441dd80811745004e0048027001a004c0008005175a002c05690fb11c22e9c79d8b91002e2da4088822f079619fc20d8a3b169a3c8c3bd91a307c5005e1ba8b4d041a036451d40098016110c7cb80090002002c2218f97137603bc0028ba902822b32006c005001617dc2fd807b0282002c2fb8a51001a000456e8ba8800b00040058027008e2e9c002807b01f20db452889bb0616079c00b89950c9e2eac8198ba2802f009c002800100162e9c528830b1752005c5b48013003e2eaa009c0130042016a00fc00100162e9c52889bb03ce007c11392311475007e000800b174e1c4c3ae8b9109ca426c56182c917421a8c06185eb174a05bc34e88831475005e01380050002002c5d38a51061626ec5d487130eba2e441dd8111045e2e8400b8ac3105603143518ba502de057c5d14005814e17dc02440018016009c05380010bee001400c8048800b00042fb809d0016009c002822f111a1d647928017038609fc00f80330cfe09c410782a908ae20c2002c00b000a006a00fc0270b220002002c001000a0e6401380550d5d0016000809d004e09a40288227004e) (ReplayFast.packedGroup 3 0x40818027000a01e401740058002001c0138055000a2c0c1178272800b00040038b2914262c441c9809d1326009c59284350886051c07790c107c21dd2000c02700160014000859100f50006000800921360e24013800b000a294400c8bad175600345b4800f0282112400b400f80aa0012006c027000a1644000800b000a00640138397169a28ec5d68bab0012426c5d0838914a226ec48389051752050422485eb001e007a004c0050016009c134801a800b00045d5800b000a01ec04e801d0002001451d800b00f6009c7ee8623211e110c1464005800a009c004850d0a3a0e240a2826505060ad42e881788013)) (q (ReplayFast.packedGroup 2 0x9c2004c001004e08bc4d1811b0b2200040818027045e0b240e6800906d60bac00289a30236001c5098b1103c20e5c57c8b2906da002c59588610cae1f043d2832903fe28fa005c2c50e320dec6048fdc801300040028027045e268c08d800713262ca4588839715f21bbc5908edd1656164400a8fdc800b) (q (ReplayFast.packedGroup 1 0xe0008007000a000c1138009009500160138003046601540038001013a001422189150c461a6c0a380db0c860042001c055000a002401383990006) (ReplayFast.packedGroup 0 0x40038b2900060024581810314262c4408d806b1005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29829 : (runProg 6 (evenMask 217) (s29829,get4 s29829 0) p29829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h30 h38 h68 h87 h88 h94 h96 h100 h102 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s29829 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z875,(R (R Z4926 u76 76) u96 96),Z875,Z875⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5854 u107 107),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R (R Z7296 u30 30) u94 94),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3894,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u87 Z1052 87),Z5124,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R u106 Z2172 106),Z6220,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7688 u30 30) u94 94),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z406,Z4460,Z406,Z406⟩,⟨Z1274,(R Z5341 u96 96),Z1274,Z1274⟩,⟨(R u49 Z2514 49),Z6700,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u79 Z659 79),Z4776,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1404,(R (R Z5624 u38 38) u102 102),Z1404,Z1404⟩,⟨(R Z2672 u36 36),Z7018,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z913,(R (R Z4968 u76 76) u96 96),Z913,Z913⟩,⟨Z1977,(R Z5980 u68 68),Z1977,Z1977⟩,⟨(R Z2907 u88 88),Z7432,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4044 u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1088 24),(R (R Z5188 u112 112) u124 124),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2212 u44 44),Z6420,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3152 127),(R (R Z7714 u30 30) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4605 u38 38) u102 102) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1303,(R (R (R Z5384 u38 38) u102 102) u107 107),Z1303,Z1303⟩,⟨(R u113 Z2538 113),(R Z6775 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3320⟩,⟨⟨Z715,Z4814,Z715,Z715⟩,⟨Z1447,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2713 49),(R (R Z7122 u30 30) u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3814,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z967,(R (R (R Z5010 u76 76) u96 96) u124 124),Z967,Z967⟩,⟨Z2029,Z6056,Z2029,Z2029⟩,⟨(R u113 Z2947 113),(R (R Z7584 u30 30) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4136,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u87 Z1174 87),(R Z5231 u112 112),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2339,(R (R Z6500 u30 30) u94 94),Z2339,Z2339⟩,⟨(R Z3201 u30 30),Z7778,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4696 u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1336 u94 94),(R Z5417 u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2570 113),(R (R (R Z6837 u30 30) u68 68) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3380⟩,⟨⟨(R u79 Z743 79),(R (R Z4855 u96 96) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,(R Z5746 u96 96),Z1659,Z1659⟩,⟨Z2768,Z7201,Z2768,Z2768⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z989 24),(R (R Z5054 u76 76) u124 124),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2096,Z6140,Z2096,Z2096⟩,⟨(R u106 Z2997 106),Z7643,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4240 u112 112),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 (R Z1203 u23 23) 24),(R (R (R Z5279 u38 38) u102 102) u107 107),(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6556,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z588 u44 44),(R (R Z4749 u76 76) u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1382,(R Z5581 u112 112),Z1382,Z1382⟩,⟨(R u113 Z2624 113),Z6939,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3458⟩,⟨⟨(R u15 Z764 15),(R Z4900 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1765,(R (R (R (R Z5805 u38 38) u102 102) u107 107) u124 124),Z1765,Z1765⟩,⟨(R Z2802 u102 102),(R (R Z7247 u30 30) u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z888,(R (R Z4935 u76 76) u124 124),Z888,Z888⟩,⟨Z1886,(R Z5866 u124 124),Z1886,Z1886⟩,⟨Z2871,Z7336,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z226 65),Z3980,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1059,(R Z5143 u96 96),Z1059,Z1059⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6264,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3094 u44 44),(R (R Z7693 u30 30) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1283,(R Z5348 u112 112),Z1283,Z1283⟩,⟨(R u49 Z2524 49),(R Z6719 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3267 63)⟩,⟨⟨Z680,(R Z4782 u124 124),Z680,Z680⟩,⟨Z1408,(R Z5647 u112 112),Z1408,Z1408⟩,⟨(R u100 Z2683 100),Z7045,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z939 u23 23),(R (R Z4977 u76 76) u124 124),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z1984,(R Z5992 u68 68),Z1984,Z1984⟩,⟨(R Z2911 u88 88),(R (R Z7440 u30 30) u94 94),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z275,(R Z4060 u76 76),Z275,Z275⟩,⟨(R Z1101 u30 30),(R Z5197 u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2302,(R (R Z6449 u30 30) u94 94),Z2302,Z2302⟩,⟨(R u127 Z3163 127),(R (R Z7721 u30 30) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z460,(R (R Z4610 u38 38) u102 102),Z460,Z460⟩,⟨(R Z1310 u30 30),(R (R (R Z5388 u38 38) u102 102) u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u49 Z2542 49),(R Z6814 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3326⟩,⟨⟨(R Z721 u94 94),Z4823,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1471 u30 30),(R (R (R Z5722 u38 38) u96 96) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2727 113),(R (R Z7127 u30 30) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z974,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z974,Z974⟩,⟨Z2040,Z6080,Z2040,Z2040⟩,⟨(R u113 Z2956 113),Z7593,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4147 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5244,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2345,(R (R Z6519 u30 30) u94 94),Z2345,Z2345⟩,Z3211⟩,⟨⟨(R u15 Z517 15),(R (R Z4716 u112 112) u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1341,(R Z5519 u124 124),Z1341,Z1341⟩,⟨(R u113 Z2574 113),(R Z6866 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3417⟩,⟨⟨(R u79 Z748 79),(R (R Z4868 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5750 u96 96) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2777 u38 38),Z7231,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨Z146,Z3868,Z146,Z146⟩,⟨Z1005,(R Z5062 u96 96),Z1005,Z1005⟩,⟨(R Z2108 u42 42),Z6172,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3009,Z7657,Z3009,Z3009⟩⟩,⟨⟨Z366,Z4284,Z366,Z366⟩,⟨(R u24 Z1208 24),(R (R (R Z5283 u38 38) u102 102) u124 124),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6576,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3241 63)⟩,⟨⟨Z618,Z4755,Z618,Z618⟩,⟨(R Z1392 u95 95),(R (R (R Z5599 u38 38) u96 96) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2635 113),Z6975,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3465⟩,⟨⟨(R u15 Z768 15),(R Z4905 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),(R (R (R Z5809 u38 38) u102 102) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2806,Z7253,Z2806,Z2806⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z903,(R (R Z4941 u76 76) u96 96),Z903,Z903⟩,⟨(R Z1896 u38 38),Z5882,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u24 Z2878 24),(R (R Z7346 u30 30) u94 94),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4007 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1074,(R Z5147 u96 96),Z1074,Z1074⟩,⟨(R u106 Z2180 106),(R (R Z6307 u30 30) u94 94),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3124,(R (R Z7699 u30 30) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4540 u96 96) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1288,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1288,Z1288⟩,⟨(R u113 Z2528 113),(R Z6731 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3271 63)⟩,⟨⟨Z689,(R Z4788 u96 96),Z689,Z689⟩,⟨Z1412,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1412,Z1412⟩,⟨(R u100 Z2692 100),Z7072,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z949 87),(R Z4988 u76 76),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1998,(R Z6008 u68 68),Z1998,Z1998⟩,⟨(R u49 Z2921 49),Z7447,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z285,(R (R (R Z4085 u38 38) u76 76) u102 102),Z285,Z285⟩,⟨Z1121,Z5205,Z1121,Z1121⟩,⟨Z2314,Z6464,Z2314,Z2314⟩,⟨Z3175,(R (R Z7730 u30 30) u94 94),Z3175,Z3175⟩⟩,⟨⟨Z480,(R (R (R Z4616 u38 38) u102 102) u124 124),Z480,Z480⟩,⟨Z1317,(R (R Z5404 u107 107) u112 112),Z1317,Z1317⟩,⟨(R u49 Z2546 49),(R Z6822 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3352⟩,⟨⟨(R u15 Z728 15),(R Z4834 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5728 u96 96) u112 112),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2738 113),Z7176,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3842,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,(R (R Z5034 u76 76) u124 124),Z980,Z980⟩,⟨(R (R Z2056 u36 36) u38 38),Z6108,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2966,(R (R Z7633 u30 30) u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),Z4172,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1195 24),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2352,(R (R Z6527 u30 30) u94 94),Z2352,Z2352⟩,Z3220⟩,⟨⟨(R u15 Z531 15),(R Z4733 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1363,(R Z5539 u96 96),Z1363,Z1363⟩,⟨Z2593,Z6884,Z2593,Z2593⟩,Z3434⟩,⟨⟨(R u79 Z755 79),(R (R Z4873 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5791 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2783,(R (R Z7238 u30 30) u94 94),Z2783,Z2783⟩,Z3637⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3878,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1019 u68 68) u88 88),Z5075,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R Z2135 u107 107),(R (R Z6189 u30 30) u94 94),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3018,Z7667,Z3018,Z3018⟩⟩,⟨⟨Z375,(R (R Z4388 u38 38) u102 102),Z375,Z375⟩,⟨Z1260,(R Z5307 u112 112),Z1260,Z1260⟩,⟨Z2469,Z6608,Z2469,Z2469⟩,(R u127 Z3250 127)⟩,⟨⟨Z643,(R Z4764 u112 112),Z643,Z643⟩,⟨Z1396,(R Z5605 u96 96),Z1396,Z1396⟩,⟨Z2652,(R (R Z6983 u30 30) u94 94),Z2652,Z2652⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4917 u76 76) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1845 100),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2834 127),Z7259,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z907,(R Z4949 u76 76),Z907,Z907⟩,⟨(R Z1919 u102 102),Z5930,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2896,(R (R Z7352 u30 30) u94 94),Z2896,Z2896⟩⟩,⟨⟨Z249,Z4018,Z249,Z249⟩,⟨(R u24 Z1080 24),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2203,Z6348,Z2203,Z2203⟩,⟨(R u63 Z3128 63),(R (R Z7704 u30 30) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4548 u96 96) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1296,(R Z5370 u96 96),Z1296,Z1296⟩,⟨(R u113 Z2532 113),(R Z6760 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z702,(R Z4795 u112 112),Z702,Z702⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z5677 u38 38) u102 102),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2705 49),(R (R Z7118 u30 30) u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z960 87),(R (R Z5000 u76 76) u124 124),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2024,Z6032,Z2024,Z2024⟩,⟨(R u49 Z2932 49),(R (R Z7579 u30 30) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4108 u76 76) u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5223,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2327,Z6492,Z2327,Z2327⟩,⟨Z3189,Z7750,Z3189,Z3189⟩⟩,⟨⟨Z491,Z4638,Z491,Z491⟩,⟨Z1329,(R (R Z5413 u112 112) u124 124),Z1329,Z1329⟩,⟨(R u49 Z2550 49),(R (R (R Z6829 u30 30) u68 68) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3372⟩,⟨⟨(R u15 Z735 15),(R Z4845 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5740 u96 96) u107 107),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2750,(R (R Z7191 u30 30) u94 94),Z2750,Z2750⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3848,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z984,(R Z5050 u76 76),Z984,Z984⟩,⟨(R u100 Z2075 100),(R (R Z6127 u30 30) u94 94),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2980,(R (R Z7639 u30 30) u94 94),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z344 79),Z4190,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1199 24),(R Z5265 u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u106 Z2380 106),Z6537,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R Z3227 u94 94)⟩,⟨⟨Z567,(R Z4738 u76 76),Z567,Z567⟩,⟨Z1370,(R (R (R Z5555 u38 38) u102 102) u112 112),Z1370,Z1370⟩,⟨(R u49 Z2610 49),Z6910,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3451⟩,⟨⟨(R u15 Z760 15),(R Z4881 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5795 u38 38) u102 102),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2794,(R (R Z7242 u30 30) u94 94),Z2794,Z2794⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1044 u23 23),(R Z5086 u124 124),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6200,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3036 63),Z7672,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z401 u68 68),Z4420,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1267,(R (R Z5331 u38 38) u102 102),Z1267,Z1267⟩,⟨Z2478,Z6640,Z2478,Z2478⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z648 79),Z4770,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1400,(R (R (R Z5619 u38 38) u102 102) u107 107),Z1400,Z1400⟩,⟨(R Z2668 u36 36),(R (R Z6988 u30 30) u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4921 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1850 100),(R (R Z5824 u107 107) u112 112),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u127 Z2846 127),Z7277,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z885,(R (R (R Z4928 u38 38) u76 76) u102 102),Z885,Z885⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5857 u107 107) u112 112),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2859,(R (R Z7332 u30 30) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z213 1),Z3902,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1053 87),(R (R Z5129 u38 38) u102 102),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6228,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3073,(R (R Z7689 u30 30) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z411 1),(R Z4464 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1277,(R (R Z5343 u38 38) u102 102),Z1277,Z1277⟩,⟨(R u49 Z2515 49),Z6712,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3264⟩,⟨⟨(R u79 Z660 79),(R Z4778 u107 107),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1405,(R (R Z5639 u107 107) u112 112),Z1405,Z1405⟩,⟨(R Z2673 u36 36),Z7038,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z914,(R (R (R Z4970 u38 38) u76 76) u102 102),Z914,Z914⟩,⟨Z1978,(R Z5984 u68 68),Z1978,Z1978⟩,⟨(R Z2908 u88 88),(R (R Z7434 u30 30) u94 94),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4052 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1089 24),(R Z5190 u124 124),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2214 u44 44),Z6424,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z7715 u30 30) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4606 u38 38) u102 102) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1304,(R (R Z5385 u38 38) u102 102),Z1304,Z1304⟩,⟨(R u113 Z2539 113),(R (R (R Z6782 u30 30) u68 68) u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3321⟩,⟨⟨(R Z718 u94 94),(R Z4815 u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1468 u30 30),(R (R (R (R Z5719 u38 38) u96 96) u102 102) u107 107),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2717 49),(R (R Z7124 u30 30) u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,(R (R (R Z5021 u38 38) u76 76) u102 102),Z970,Z970⟩,⟨Z2030,(R (R Z6060 u30 30) u94 94),Z2030,Z2030⟩,⟨(R u113 Z2952 113),(R (R Z7585 u30 30) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z4140,Z300,Z300⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5232,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2342,(R (R Z6504 u30 30) u94 94),Z2342,Z2342⟩,⟨(R Z3203 u30 30),Z7793,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4704 u124 124),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1337 u94 94),(R Z5510 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2571 113),(R (R (R Z6838 u30 30) u68 68) u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3395⟩,⟨⟨(R u79 Z744 79),(R Z4856 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5747 u96 96) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2774 u38 38),(R (R Z7216 u30 30) u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z990,(R (R Z5056 u76 76) u124 124),Z990,Z990⟩,⟨(R Z2104 u42 42),Z6144,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2998,Z7645,Z2998,Z2998⟩⟩,⟨⟨(R u24 Z359 24),Z4244,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 (R Z1204 u23 23) 24),(R (R Z5280 u38 38) u102 102),(R u24 (R Z1204 u23 23) 24),(R u24 (R Z1204 u23 23) 24)⟩,⟨Z2401,Z6564,Z2401,Z2401⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z589 u44 44),(R Z4750 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1388 u95 95),(R Z5587 u96 96),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2632 113),(R (R Z6960 u30 30) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3460⟩,⟨⟨(R u15 Z765 15),(R Z4901 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1782,(R (R (R Z5806 u38 38) u102 102) u107 107),Z1782,Z1782⟩,⟨(R Z2803 u102 102),Z7248,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z889,(R Z4936 u76 76),Z889,Z889⟩,⟨Z1891,(R (R Z5869 u112 112) u124 124),Z1891,Z1891⟩,⟨(R u24 Z2872 24),Z7340,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z227 65),Z3987,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1063 87),(R (R Z5144 u96 96) u112 112),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6272,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3095 u44 44),(R (R Z7694 u30 30) u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4524 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1285,Z5349,Z1285,Z1285⟩,⟨(R u113 Z2525 113),(R (R (R Z6720 u30 30) u68 68) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3268 63)⟩,⟨⟨Z682,Z4783,Z682,Z682⟩,⟨Z1409,(R (R Z5648 u112 112) u124 124),Z1409,Z1409⟩,⟨(R u100 Z2685 100),Z7046,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3530⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R Z940 u23 23),(R Z4979 u76 76),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1989,(R Z5996 u68 68),Z1989,Z1989⟩,⟨Z2912,(R (R Z7441 u30 30) u94 94),Z2912,Z2912⟩⟩,⟨⟨Z276,(R Z4068 u76 76),Z276,Z276⟩,⟨Z1108,(R (R Z5199 u38 38) u102 102),Z1108,Z1108⟩,⟨Z2303,(R (R Z6451 u30 30) u94 94),Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R (R Z7727 u30 30) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z470,(R (R Z4611 u38 38) u102 102),Z470,Z470⟩,⟨(R Z1311 u30 30),(R (R Z5389 u38 38) u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u49 Z2543 49),(R (R (R Z6818 u30 30) u68 68) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3327⟩,⟨⟨(R Z722 u94 94),Z4825,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1490,(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),Z1490,Z1490⟩,⟨(R u113 Z2731 113),Z7129,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3575⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3829,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u24 Z975 24),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2050,Z6096,Z2050,Z2050⟩,⟨(R u113 Z2958 113),Z7601,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4156 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z5245 u124 124),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2347,(R (R Z6520 u30 30) u94 94),Z2347,Z2347⟩,Z3214⟩,⟨⟨(R u15 Z518 15),(R Z4720 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1343,(R (R Z5523 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u113 Z2575 113),(R Z6867 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3418⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4870 u38 38) u102 102) u107 107),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5751 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2778 u38 38),Z7234,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3632⟩⟩,⟨⟨⟨Z152,Z3873,Z152,Z152⟩,⟨Z1011,(R (R Z5064 u38 38) u102 102),Z1011,Z1011⟩,⟨(R u106 Z2115 106),Z6176,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3010 106),Z7658,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z368,(R Z4298 u112 112),Z368,Z368⟩,⟨Z1235,(R (R Z5284 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6580,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z621 15),Z4756,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1393 u95 95),(R Z5600 u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2636 113),Z6979,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3467⟩,⟨⟨(R u79 Z786 79),(R (R Z4910 u76 76) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1797 100),(R (R Z5810 u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2814 63),Z7254,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z904,(R (R (R Z4943 u38 38) u76 76) u102 102),Z904,Z904⟩,⟨Z1911,Z5886,Z1911,Z1911⟩,⟨Z2880,(R (R Z7349 u30 30) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z239 65),(R Z4008 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1076,(R (R Z5157 u38 38) u102 102),Z1076,Z1076⟩,⟨(R u106 Z2181 106),(R (R Z6308 u30 30) u94 94),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3125 63),(R (R Z7701 u30 30) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4542 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1290,(R Z5365 u96 96),Z1290,Z1290⟩,⟨(R u113 Z2529 113),(R (R (R Z6737 u30 30) u68 68) u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z692 u30 30),(R (R Z4790 u38 38) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1413,(R (R Z5661 u96 96) u124 124),Z1413,Z1413⟩,⟨(R Z2695 u124 124),(R (R Z7096 u30 30) u94 94),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3797,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z950 87),(R (R Z4989 u76 76) u124 124),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2001,(R Z6016 u68 68),Z2001,Z2001⟩,⟨(R u49 Z2926 49),Z7450,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z287,(R (R (R Z4086 u38 38) u76 76) u102 102),Z287,Z287⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5206 u124 124),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2318,Z6472,Z2318,Z2318⟩,⟨Z3177,(R (R Z7731 u30 30) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4617 u38 38) u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1322,(R Z5405 u107 107),Z1322,Z1322⟩,⟨(R u49 Z2547 49),(R Z6825 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3353⟩,⟨⟨(R u15 Z731 15),Z4835,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5729 u96 96),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2743 113),(R (R Z7177 u30 30) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z981 24),(R (R Z5047 u76 76) u112 112),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u100 Z2062 100),Z6120,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2972,(R (R Z7634 u30 30) u94 94),Z2972,Z2972⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z4176 u112 112),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u24 Z1196 24),(R Z5260 u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2358,(R (R Z6528 u30 30) u94 94),Z2358,Z2358⟩,Z3224⟩,⟨⟨(R u79 Z550 79),(R Z4734 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1364,(R (R Z5540 u96 96) u124 124),Z1364,Z1364⟩,⟨(R u49 Z2595 49),(R (R Z6890 u30 30) u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3437⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z4874 u38 38) u102 102) u124 124),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1712,(R (R (R Z5792 u38 38) u102 102) u112 112),Z1712,Z1712⟩,⟨Z2788,(R (R Z7239 u30 30) u94 94),Z2788,Z2788⟩,Z3639⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3879,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z5077 u96 96),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z6191 u30 30) u94 94),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3024 63),Z7669,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z383,(R Z4400 u107 107),Z383,Z383⟩,⟨Z1262,(R Z5310 u124 124),Z1262,Z1262⟩,⟨(R Z2475 u44 44),Z6624,(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z645 79),(R Z4766 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1397,(R (R Z5606 u96 96) u124 124),Z1397,Z1397⟩,⟨Z2654,(R (R Z6984 u30 30) u94 94),Z2654,Z2654⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4918 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2837 127),Z7261,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R (R Z4950 u76 76) u124 124),Z908,Z908⟩,⟨(R Z1920 u102 102),(R Z5956 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2897,(R (R Z7412 u30 30) u94 94),Z2897,Z2897⟩⟩,⟨⟨Z258,(R Z4034 u112 112),Z258,Z258⟩,⟨Z1082,(R (R Z5162 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2204,Z6404,Z2204,Z2204⟩,⟨(R u63 Z3138 63),(R (R Z7705 u30 30) u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4592 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1297,(R (R Z5371 u96 96) u124 124),Z1297,Z1297⟩,⟨(R u113 Z2533 113),(R Z6761 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z706,Z4796,Z706,Z706⟩,⟨(R (R Z1444 u76 76) u124 124),(R (R (R Z5678 u38 38) u102 102) u124 124),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u49 Z2706 49),(R (R Z7119 u30 30) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z961 87),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2025,Z6036,Z2025,Z2025⟩,⟨(R u113 Z2940 113),(R (R Z7580 u30 30) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4116 u76 76) u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1167 87),(R Z5224 u96 96),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2329,(R (R Z6493 u30 30) u94 94),Z2329,Z2329⟩,⟨Z3194,Z7765,Z3194,Z3194⟩⟩,⟨⟨(R u106 Z492 106),(R Z4676 u107 107),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1330,(R Z5414 u112 112),Z1330,Z1330⟩,⟨(R u49 Z2551 49),(R (R (R Z6832 u30 30) u68 68) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3375⟩,⟨⟨(R u15 Z736 15),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5741 u96 96) u107 107) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2753,Z7192,Z2753,Z2753⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,(R (R Z5051 u76 76) u112 112),Z986,Z986⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z6128 u30 30) u94 94),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2986 u42 42),(R (R Z7640 u30 30) u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4208,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R u24 Z1200 24),(R (R Z5266 u96 96) u124 124),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u106 Z2381 106),Z6540,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R Z3228 u94 94)⟩,⟨⟨Z576,(R (R Z4740 u76 76) u96 96),Z576,Z576⟩,⟨Z1371,(R (R Z5556 u38 38) u102 102),Z1371,Z1371⟩,⟨(R u113 Z2621 113),Z6920,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3452⟩,⟨⟨(R u15 Z761 15),(R Z4893 u107 107),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5802 u38 38) u102 102) u107 107),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2797,(R (R Z7244 u30 30) u94 94),Z2797,Z2797⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3883,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1046 u23 23),(R (R Z5106 u38 38) u102 102),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u106 Z2167 106),Z6204,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3037 63),Z7682,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4426 u96 96),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1268,(R Z5336 u112 112),Z1268,Z1268⟩,⟨(R Z2479 u44 44),Z6652,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z656 79),Z4772,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1401,(R (R (R Z5621 u38 38) u102 102) u112 112),Z1401,Z1401⟩,⟨Z2669,(R (R Z6989 u30 30) u94 94),Z2669,Z2669⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4923 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5828 u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7287,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z886,(R (R Z4933 u76 76) u112 112),Z886,Z886⟩,⟨(R u100 (R Z1867 u68 68) 100),(R (R Z5859 u107 107) u112 112),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨Z2860,Z7333,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z221 65),Z3918,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1057,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1057,Z1057⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6232,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3082,(R (R Z7690 u30 30) u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,Z5344,Z1280,Z1280⟩,⟨(R u49 Z2518 49),(R Z6713 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3265 63)⟩,⟨⟨Z671,(R Z4780 u112 112),Z671,Z671⟩,⟨Z1406,(R Z5640 u107 107),Z1406,Z1406⟩,⟨(R u100 Z2679 100),(R (R Z7042 u30 30) u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,(R (R Z4975 u76 76) u112 112),Z915,Z915⟩,⟨Z1981,(R (R (R Z5987 u30 30) u68 68) u94 94),Z1981,Z1981⟩,⟨(R Z2909 u88 88),(R (R Z7435 u30 30) u94 94),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4056 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1092 24),Z5194,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2295,Z6428,Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R (R Z7716 u30 30) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,(R (R (R Z4608 u38 38) u102 102) u112 112),Z455,Z455⟩,⟨Z1308,(R (R (R Z5386 u38 38) u102 102) u112 112),Z1308,Z1308⟩,⟨(R u113 Z2540 113),(R (R (R Z6807 u30 30) u68 68) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3324⟩,⟨⟨Z719,(R (R Z4817 u38 38) u102 102),Z719,Z719⟩,⟨(R Z1469 u30 30),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2719 49),(R (R Z7125 u30 30) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z971 24),(R (R (R (R Z5023 u38 38) u76 76) u102 102) u107 107),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2038,Z6064,Z2038,Z2038⟩,⟨(R u113 Z2953 113),(R (R Z7586 u30 30) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4144,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5234,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2343,(R (R Z6511 u30 30) u94 94),Z2343,Z2343⟩,⟨Z3208,Z7827,Z3208,Z3208⟩⟩,⟨⟨(R u106 Z505 106),(R Z4710 u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1339 u94 94),(R (R Z5512 u38 38) u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2572 113),(R Z6845 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3412⟩,⟨⟨(R u79 Z746 79),(R (R Z4857 u96 96) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5748 u96 96) u112 112) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2775,Z7218,Z2775,Z2775⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,Z5057,Z998,Z998⟩,⟨(R Z2105 u42 42),Z6148,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3001 106),Z7648,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z364,(R Z4248 u124 124),Z364,Z364⟩,⟨(R u24 (R Z1205 u23 23) 24),(R (R (R Z5281 u38 38) u102 102) u112 112),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6568,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z590 u44 44),Z4751,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1389 u95 95),(R (R Z5589 u38 38) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2633 113),(R (R Z6971 u30 30) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3462⟩,⟨⟨(R u15 Z766 15),(R Z4903 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1783,(R (R (R Z5807 u38 38) u102 102) u112 112),Z1783,Z1783⟩,⟨(R Z2804 u102 102),Z7249,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z901,(R Z4938 u76 76),Z901,Z901⟩,⟨(R Z1893 u38 38),(R Z5870 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u24 Z2875 24),(R (R Z7343 u30 30) u94 94),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4005 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1064 87),(R Z5145 u96 96),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6280,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3096 u44 44),(R (R Z7695 u30 30) u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4532 u96 96) u107 107),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1286,(R Z5350 u124 124),Z1286,Z1286⟩,⟨(R u113 Z2526 113),(R Z6721 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z684,Z4785,Z684,Z684⟩,⟨Z1410,(R Z5649 u112 112),Z1410,Z1410⟩,⟨Z2686,(R (R Z7057 u30 30) u94 94),Z2686,Z2686⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R (R Z4980 u76 76) u96 96),Z941,Z941⟩,⟨Z1990,(R Z6000 u68 68),Z1990,Z1990⟩,⟨(R u49 Z2917 49),(R (R Z7442 u30 30) u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z281,(R (R Z4078 u76 76) u96 96),Z281,Z281⟩,⟨Z1109,Z5200,Z1109,Z1109⟩,⟨Z2312,(R (R Z6452 u30 30) u94 94),Z2312,Z2312⟩,⟨(R u127 Z3165 127),(R (R Z7728 u30 30) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z471,(R (R Z4612 u38 38) u102 102),Z471,Z471⟩,⟨(R Z1314 u30 30),(R Z5393 u112 112),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u49 Z2544 49),(R Z6819 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3328⟩,⟨⟨(R Z723 u94 94),(R Z4827 u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1491,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2732 113),Z7134,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3578⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u24 Z976 24),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6100,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2961,Z7620,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),Z4160,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1193 24),(R Z5247 u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2348,(R (R Z6524 u30 30) u94 94),Z2348,Z2348⟩,Z3215⟩,⟨⟨(R u15 Z519 15),(R Z4724 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1344,(R (R (R Z5533 u38 38) u96 96) u102 102),Z1344,Z1344⟩,⟨(R u113 Z2576 113),(R Z6880 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3420⟩,⟨⟨(R u79 Z751 79),(R (R Z4871 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5752 u96 96) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2779 u38 38),Z7235,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3633⟩⟩,⟨⟨⟨Z158,Z3874,Z158,Z158⟩,⟨(R (R Z1017 u68 68) u88 88),Z5065,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u106 Z2116 106),Z6184,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3011 106),Z7660,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4300 u112 112),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1236,(R Z5288 u112 112),Z1236,Z1236⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6588,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z622 15),(R Z4757 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1394,(R Z5603 u96 96),Z1394,Z1394⟩,⟨Z2645,Z6980,Z2645,Z2645⟩,Z3488⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z4912 u38 38) u76 76) u102 102),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u100 Z1798 100),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2820 63),Z7255,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,(R Z4944 u76 76),Z905,Z905⟩,⟨Z1912,(R (R Z5910 u30 30) u94 94),Z1912,Z1912⟩,⟨Z2886,(R (R Z7350 u30 30) u94 94),Z2886,Z2886⟩⟩,⟨⟨Z244,(R (R Z4014 u38 38) u102 102),Z244,Z244⟩,⟨(R u24 Z1077 24),(R (R (R Z5159 u38 38) u102 102) u107 107),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u106 Z2182 106),Z6320,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3126 63),(R (R Z7702 u30 30) u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4544 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1291,(R (R Z5367 u96 96) u107 107),Z1291,Z1291⟩,⟨(R u113 Z2530 113),(R Z6752 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z694 u30 30),Z4791,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1414,(R (R (R Z5674 u38 38) u102 102) u107 107),Z1414,Z1414⟩,⟨Z2700,(R (R Z7107 u30 30) u94 94),Z2700,Z2700⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z951,(R (R (R Z4993 u38 38) u76 76) u102 102),Z951,Z951⟩,⟨Z2002,(R Z6024 u68 68),Z2002,Z2002⟩,⟨(R u49 Z2929 49),(R (R Z7567 u30 30) u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z290,(R (R (R Z4088 u38 38) u76 76) u102 102),Z290,Z290⟩,⟨(R (R Z1124 u88 88) u94 94),Z5207,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2319,Z6480,Z2319,Z2319⟩,⟨Z3182,(R (R Z7732 u30 30) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4620 u38 38) u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1323,(R Z5408 u112 112),Z1323,Z1323⟩,⟨(R u49 Z2548 49),(R Z6826 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3357⟩,⟨⟨(R u15 Z732 15),(R Z4836 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5730 u96 96) u124 124),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2744 113),Z7184,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3845,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z982 24),(R Z5048 u76 76),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u100 Z2063 100),Z6124,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2976,(R (R Z7635 u30 30) u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z341 79),Z4180,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1197 24),(R (R Z5262 u96 96) u107 107),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2364,(R (R Z6532 u30 30) u94 94),Z2364,Z2364⟩,(R Z3225 u94 94)⟩,⟨⟨(R u79 Z555 79),(R Z4735 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1366,(R (R Z5551 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u49 Z2597 49),Z6905,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3439⟩,⟨⟨Z758,(R (R Z4875 u38 38) u102 102),Z758,Z758⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5793 u38 38) u102 102),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2790,(R (R Z7240 u30 30) u94 94),Z2790,Z2790⟩,Z3641⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3880,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R Z5079 u38 38) u102 102),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z6192 u30 30) u94 94),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3025 63),Z7670,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z394,Z4404,Z394,Z394⟩,⟨Z1264,Z5327,Z1264,Z1264⟩,⟨(R Z2476 u44 44),Z6628,(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z646 79),Z4767,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1398,(R Z5607 u96 96),Z1398,Z1398⟩,⟨Z2658,(R (R Z6985 u30 30) u94 94),Z2658,Z2658⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4919 u76 76) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1847 100),(R (R Z5815 u38 38) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2840 127),Z7271,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,(R Z4951 u76 76),Z911,Z911⟩,⟨(R Z1922 u102 102),(R Z5960 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2899,(R (R Z7423 u30 30) u94 94),Z2899,Z2899⟩⟩,⟨⟨Z261,Z4038,Z261,Z261⟩,⟨Z1083,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1083,Z1083⟩,⟨(R Z2210 u44 44),(R (R Z6408 u30 30) u94 94),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3140 63),(R (R Z7709 u30 30) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4600 u38 38) u102 102) u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1298,(R Z5372 u96 96),Z1298,Z1298⟩,⟨(R u113 Z2534 113),(R Z6767 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3317⟩,⟨⟨Z708,(R Z4797 u124 124),Z708,Z708⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z5679 u38 38) u102 102),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2707 49),(R (R Z7120 u30 30) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z962 87),(R (R (R Z5008 u76 76) u96 96) u112 112),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z2027,Z6044,Z2027,Z2027⟩,⟨(R u113 Z2943 113),(R (R Z7581 u30 30) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4120 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u87 Z1168 87),(R (R Z5226 u38 38) u102 102),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2331,(R (R Z6495 u30 30) u94 94),Z2331,Z2331⟩,⟨(R Z3199 u30 30),Z7767,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4684 u107 107),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1334,(R Z5415 u124 124),Z1334,Z1334⟩,⟨(R u113 Z2568 113),(R (R (R Z6835 u30 30) u68 68) u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3376⟩,⟨⟨(R u15 Z741 15),(R Z4851 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5742 u96 96) u107 107),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2757,Z7195,Z2757,Z2757⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z987 24),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2083,Z6132,Z2083,Z2083⟩,⟨(R Z2989 u42 42),(R (R Z7641 u30 30) u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z353,(R Z4210 u96 96),Z353,Z353⟩,⟨(R u24 Z1201 24),(R Z5267 u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2384,Z6544,Z2384,Z2384⟩,(R Z3229 u94 94)⟩,⟨⟨Z579,(R (R (R Z4742 u38 38) u76 76) u102 102),Z579,Z579⟩,⟨Z1375,(R (R (R Z5557 u38 38) u102 102) u124 124),Z1375,Z1375⟩,⟨(R u113 Z2622 113),(R (R Z6921 u30 30) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3454⟩,⟨⟨(R u15 Z762 15),(R Z4898 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R Z2800 u102 102),(R (R Z7245 u30 30) u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1048,(R Z5116 u96 96),Z1048,Z1048⟩,⟨(R u106 Z2168 106),Z6208,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3057 127),Z7683,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4428 u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1271,Z5337,Z1271,Z1271⟩,⟨(R u49 Z2509 49),Z6668,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z657 79),(R Z4773 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1402,(R (R Z5622 u38 38) u102 102),Z1402,Z1402⟩,⟨(R Z2670 u36 36),(R (R Z6990 u30 30) u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4924 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5833 u112 112) u124 124),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u127 Z2849 127),Z7288,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,(R Z4934 u76 76),Z887,Z887⟩,⟨Z1871,(R (R Z5864 u112 112) u124 124),Z1871,Z1871⟩,⟨(R u24 Z2866 24),Z7334,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3938 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1058,(R Z5140 u96 96),Z1058,Z1058⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z6252 u30 30) u94 94),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3086,(R (R Z7691 u30 30) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1282,(R Z5346 u107 107),Z1282,Z1282⟩,⟨(R u49 Z2520 49),(R Z6714 u68 68),(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u63 Z3266 63)⟩,⟨⟨Z676,Z4781,Z676,Z676⟩,⟨Z1407,Z5644,Z1407,Z1407⟩,⟨Z2680,Z7043,Z2680,Z2680⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z4976 u76 76),Z917,Z917⟩,⟨Z1983,(R (R (R Z5988 u30 30) u68 68) u94 94),Z1983,Z1983⟩,⟨(R Z2910 u88 88),(R (R Z7437 u30 30) u94 94),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4058 u76 76),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1095,Z5195,Z1095,Z1095⟩,⟨Z2300,Z6448,Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R (R Z7717 u30 30) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R (R Z4609 u38 38) u102 102),Z459,Z459⟩,⟨(R Z1309 u30 30),(R (R Z5387 u38 38) u102 102),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2541,(R Z6812 u68 68),Z2541,Z2541⟩,Z3325⟩,⟨⟨(R Z720 u94 94),(R Z4822 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2724,(R (R Z7126 u30 30) u94 94),Z2724,Z2724⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,(R (R (R Z5024 u38 38) u76 76) u102 102),Z973,Z973⟩,⟨Z2039,Z6072,Z2039,Z2039⟩,⟨(R u113 Z2955 113),(R (R Z7587 u30 30) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4145 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z5236 u96 96),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2344,(R (R Z6512 u30 30) u94 94),Z2344,Z2344⟩,⟨Z3209,Z7852,Z3209,Z3209⟩⟩,⟨⟨(R Z506 u76 76),(R Z4712 u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1340 u94 94),Z5518,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2573 113),(R Z6865 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3413⟩,⟨⟨(R u79 Z747 79),(R Z4858 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5749 u96 96) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2776 u38 38),(R (R Z7227 u30 30) u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3866,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1000,Z5059,Z1000,Z1000⟩,⟨(R Z2107 u42 42),Z6168,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3008 106),Z7650,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u24 Z365 24),Z4282,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 (R Z1207 u23 23) 24),(R (R Z5282 u38 38) u102 102),(R u24 (R Z1207 u23 23) 24),(R u24 (R Z1207 u23 23) 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6572,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z591 u44 44),Z4754,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1390 u95 95),(R Z5594 u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2634 113),Z6972,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3463⟩,⟨⟨(R u15 Z767 15),(R Z4904 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),(R (R Z5808 u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2805 u102 102),Z7251,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z902,(R Z4939 u76 76),Z902,Z902⟩,⟨(R Z1894 u38 38),(R (R Z5871 u112 112) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u24 Z2877 24),(R (R Z7344 u30 30) u94 94),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4006 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1065 87),(R (R Z5146 u96 96) u124 124),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R u106 Z2179 106),(R (R Z6305 u30 30) u94 94),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3097 u44 44),(R (R Z7696 u30 30) u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4538 u96 96) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1287,(R Z5359 u112 112),Z1287,Z1287⟩,⟨(R u113 Z2527 113),(R Z6727 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3270 63)⟩,⟨⟨Z686,Z4786,Z686,Z686⟩,⟨Z1411,(R Z5650 u124 124),Z1411,Z1411⟩,⟨(R u100 Z2689 100),(R (R Z7071 u30 30) u94 94),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z948 87),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1996,(R Z6004 u68 68),Z1996,Z1996⟩,⟨(R u49 Z2920 49),(R (R Z7443 u30 30) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z284,(R (R Z4080 u76 76) u96 96),Z284,Z284⟩,⟨Z1112,(R Z5204 u112 112),Z1112,Z1112⟩,⟨Z2313,Z6456,Z2313,Z2313⟩,⟨(R u127 Z3166 127),(R (R Z7729 u30 30) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z473,(R (R (R Z4615 u38 38) u102 102) u124 124),Z473,Z473⟩,⟨Z1316,(R Z5395 u124 124),Z1316,Z1316⟩,⟨(R u49 Z2545 49),(R Z6820 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3351⟩,⟨⟨(R u15 Z727 15),(R (R Z4829 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5727 u96 96),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2733 113),Z7157,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z977 24),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2055 u36 36),Z6104,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2965,Z7621,Z2965,Z2965⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z4168 u107 107),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u24 Z1194 24),(R (R Z5249 u38 38) u102 102),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2351,(R (R Z6525 u30 30) u94 94),Z2351,Z2351⟩,Z3217⟩,⟨⟨(R u15 Z525 15),(R Z4732 u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1362,(R (R Z5538 u96 96) u112 112),Z1362,Z1362⟩,⟨(R u113 Z2577 113),(R Z6881 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3432⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5790 u38 38) u102 102) u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,Z7236,Z2781,Z2781⟩,Z3635⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3875,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1018 u88 88),(R Z5069 u112 112),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u106 Z2119 106),Z6188,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3013 u124 124),Z7665,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u24 Z372 24),Z4304,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1259,Z5289,Z1259,Z1259⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6604,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z4759 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1395,(R (R Z5604 u96 96) u112 112),Z1395,Z1395⟩,⟨Z2647,(R (R Z6982 u30 30) u94 94),Z2647,Z2647⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4916 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1817 u107 107),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2829 u23 23),Z7256,(R Z2829 u23 23),(R Z2829 u23 23)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,(R (R Z4948 u76 76) u112 112),Z906,Z906⟩,⟨(R Z1918 u102 102),Z5922,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2888,(R (R Z7351 u30 30) u94 94),Z2888,Z2888⟩⟩,⟨⟨Z247,Z4017,Z247,Z247⟩,⟨(R u24 Z1079 24),(R (R Z5160 u38 38) u102 102),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u106 Z2187 106),Z6344,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3127 63),(R (R Z7703 u30 30) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4546 u96 96) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1292,(R (R Z5369 u96 96) u112 112),Z1292,Z1292⟩,⟨(R u113 Z2531 113),(R (R (R Z6753 u30 30) u68 68) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z695 u30 30),(R Z4793 u107 107),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1422,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1422,Z1422⟩,⟨(R u49 Z2701 49),Z7111,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z952,(R (R Z4998 u76 76) u112 112),Z952,Z952⟩,⟨Z2003,(R Z6028 u68 68),Z2003,Z2003⟩,⟨(R u49 Z2930 49),(R (R Z7578 u30 30) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z294,(R Z4104 u76 76),Z294,Z294⟩,⟨(R (R Z1126 u88 88) u94 94),Z5222,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2326,Z6488,Z2326,Z2326⟩,⟨Z3188,Z7745,Z3188,Z3188⟩⟩,⟨⟨(R Z484 u42 42),(R Z4634 u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1328,(R Z5412 u112 112),Z1328,Z1328⟩,⟨(R u49 Z2549 49),(R Z6827 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3359⟩,⟨⟨(R u15 Z733 15),(R (R Z4840 u38 38) u102 102),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1499 u95 95),(R (R (R Z5739 u96 96) u107 107) u112 112),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2745 113),Z7185,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3847,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z983 24),(R (R Z5049 u76 76) u124 124),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2066,(R (R Z6125 u30 30) u94 94),Z2066,Z2066⟩,⟨Z2978,(R (R Z7636 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z4184 u124 124),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u24 Z1198 24),(R (R Z5264 u96 96) u112 112),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6536,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R Z3226 u94 94)⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4737 u76 76),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1369,(R (R Z5554 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u49 Z2598 49),(R (R Z6906 u30 30) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3445⟩,⟨⟨(R u15 Z759 15),Z4880,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5794 u38 38) u102 102) u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2792,(R (R Z7241 u30 30) u94 94),Z2792,Z2792⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1023,(R Z5084 u112 112),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6196,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3031 63),Z7671,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4408 u112 112),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1265,(R Z5329 u96 96),Z1265,Z1265⟩,⟨(R Z2477 u44 44),Z6632,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z647 79),Z4768,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1399,(R (R Z5617 u38 38) u102 102),Z1399,Z1399⟩,⟨Z2665,(R (R Z6986 u30 30) u94 94),Z2665,Z2665⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4920 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u127 (R u87 Z2841 87) 127),Z7274,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z912,(R Z4966 u76 76),Z912,Z912⟩,⟨Z1923,(R Z5964 u68 68),Z1923,Z1923⟩,⟨Z2902,Z7427,Z2902,Z2902⟩⟩,⟨⟨(R Z269 u38 38),Z4040,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1086,(R (R Z5164 u38 38) u102 102),Z1086,Z1086⟩,⟨(R Z2211 u44 44),Z6412,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3151 127),(R (R Z7712 u30 30) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4604 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1302,(R (R Z5382 u38 38) u102 102),Z1302,Z1302⟩,⟨(R u113 Z2537 113),(R (R (R Z6768 u30 30) u68 68) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3318⟩,⟨⟨Z712,Z4798,Z712,Z712⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R Z5703 u112 112) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2712 49),(R (R Z7121 u30 30) u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z963,(R (R Z5009 u76 76) u96 96),Z963,Z963⟩,⟨Z2028,Z6052,Z2028,Z2028⟩,⟨(R u113 Z2946 113),(R (R Z7582 u30 30) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4124,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u87 Z1171 87),(R Z5229 u107 107),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2338,(R (R Z6496 u30 30) u94 94),Z2338,Z2338⟩,⟨(R Z3200 u30 30),Z7768,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z502,(R Z4692 u107 107),Z502,Z502⟩,⟨(R Z1335 u94 94),Z5416,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2569 113),(R (R (R Z6836 u30 30) u68 68) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3378⟩,⟨⟨(R u79 Z742 79),(R (R Z4853 u96 96) u107 107),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1629 u30 30),(R Z5744 u96 96),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2762,Z7196,Z2762,Z2762⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z988 24),(R (R Z5053 u76 76) u112 112),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2095,Z6136,Z2095,Z2095⟩,⟨(R Z2990 u42 42),(R (R Z7642 u30 30) u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z354,(R Z4212 u96 96),Z354,Z354⟩,⟨(R u24 Z1202 24),(R (R Z5277 u38 38) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2393 106),Z6548,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3232 63)⟩,⟨⟨Z586,(R Z4748 u76 76),Z586,Z586⟩,⟨Z1376,(R (R Z5558 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u113 Z2623 113),(R (R Z6935 u30 30) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3456⟩,⟨⟨(R u15 Z763 15),(R (R Z4899 u112 112) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R (R Z5804 u38 38) u102 102) u107 107),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2801,(R (R Z7246 u30 30) u94 94),Z2801,Z2801⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3886,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1051 87),(R (R Z5118 u38 38) u102 102),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u106 Z2171 106),Z6212,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3062 127),Z7685,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R Z4436 u38 38) u102 102),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1273,Z5339,Z1273,Z1273⟩,⟨(R u49 Z2510 49),Z6672,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z4775 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1403,(R (R (R Z5623 u38 38) u102 102) u124 124),Z1403,Z1403⟩,⟨(R Z2671 u36 36),(R (R Z6991 u30 30) u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3503⟩,⟨⟨Z864,(R Z4925 u76 76),Z864,Z864⟩,⟨(R u100 Z1856 100),(R Z5835 u124 124),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7291,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3704⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29829 ok29829)
