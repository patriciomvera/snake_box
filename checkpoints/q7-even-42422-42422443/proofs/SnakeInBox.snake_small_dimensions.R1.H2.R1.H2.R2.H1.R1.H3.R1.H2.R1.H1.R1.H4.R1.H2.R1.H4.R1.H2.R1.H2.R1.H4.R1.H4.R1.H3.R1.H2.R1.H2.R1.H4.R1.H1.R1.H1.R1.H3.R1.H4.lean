import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s22916 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95663149309998) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 9297978762848117375020) (lf 57727112241189) (lf 57727112241189)) (node (lf 1761367) (lf 1062939679261163556) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700)) (node (node (lf 15944059559947) (lf 7084324422609508073488) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594852390) (lf 9298276008120105762874) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7315726437) (lf 129755928952906) (lf 7315726437) (lf 7315726437)) (lf 3391755)) (node (node (lf 46731190542357) (lf 927841584031383576) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023577) (lf 990902975072010314) (lf 66524816023577) (lf 66524816023577)) (lf 139104127639725) (lf 3473729)) (node (node (lf 270363) (lf 8855301932278463594524) (lf 270363) (lf 270363)) (node (lf 13893165191) (lf 7453313345080875483148) (lf 13893165191) (lf 13893165191)) (lf 138555110105330) (lf 3277173))) (node (node (node (lf 872488965) (lf 105564055699520) (lf 872488965) (lf 872488965)) (node (lf 128105521160329) (lf 1080958476085788716) (lf 128105521160329) (lf 128105521160329)) (node (lf 189121772027928) (lf 990883183661121574) (lf 189121772027928) (lf 189121772027928)) (lf 1007735)) (node (node (lf 11611021453) (lf 8043645186436697161744) (lf 11611021453) (lf 11611021453)) (node (lf 16308953267) (lf 8855419045659984740416) (lf 16308953267) (lf 16308953267)) (node (lf 16040911015) (lf 909824986230259762) (lf 16040911015) (lf 16040911015)) (lf 3293461)) (node (node (lf 12282159251) (lf 963883575726948376) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232307) (lf 738665109706276872) (lf 67624059232307) (lf 67624059232307)) (lf 16040943791) (lf 3408207)) (node (node (lf 4362346525) (lf 7084324435803647606824) (lf 4362346525) (lf 4362346525)) (node (lf 15772377291) (lf 90169885884436) (lf 15772377291) (lf 15772377291)) (lf 16577650871) (lf 3408255))) (node (node (node (lf 13355835527) (lf 774698303697911824) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 927837186387722286) (lf 102816082649227) (lf 102816082649227)) (node (lf 1567320846287716436) (lf 990885382684377130) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 2105473)) (node (node (lf 11745222791) (lf 837755296490422296) (lf 11745222791) (lf 11745222791)) (node (lf 16443023509) (lf 1080981565829988436) (lf 16443023509) (lf 16443023509)) (node (lf 16712016103) (lf 1044936275599523896) (lf 16712016103) (lf 16712016103)) (lf 3260709)) (node (node (lf 6107389979) (lf 7084306414808068325404) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 7453286321284087955464) (lf 68723570860061) (lf 68723570860061)) (lf 132507124990184) (lf 3293529)) (node (node (lf 1368227) (lf 9297978760649094119464) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929432590) (lf 8560181044298291658772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1153058410315284712) (lf 756690503801831452))) (node (node (node (lf 9731907719) (lf 702640712344371216) (lf 9731907719) (lf 9731907719)) (node (lf 59926403915789) (lf 9298023804341949300790) (lf 59926403915789) (lf 59926403915789)) (node (lf 2097312) (lf 129754720993336) (lf 2097312) (lf 2097312)) (lf 2105537)) (node (node (lf 87970662154376) (lf 1134999473395925016) (lf 87970662154376) (lf 87970662154376)) (node (lf 101717107859607) (lf 9396019212) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906726059) (lf 1044946171204288572) (lf 15906726059) (lf 15906726059)) (lf 3277107)) (node (node (lf 85837127537679366701088780) (lf 9297933718055750565916) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 9395732492) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16846315699) (lf 3309929)) (node (node (lf 100617059377319) (lf 981877083783987240) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953375891) (lf 127554355527716) (lf 120410953375891) (lf 120410953375891)) (lf 16846315739) (lf 1134999476013858856)))) (node (node (node (node (lf 548869) (lf 1116988373153112110) (lf 548869) (lf 548869)) (node (lf 31338833158153) (lf 9150422824656682041388) (lf 31338833158153) (lf 31338833158153)) (node (lf 135804116164807) (lf 7453250308979743342630) (lf 135804116164807) (lf 135804116164807)) (lf 139105067245805)) (node (node (lf 80999653353768227677749252) (lf 9297933711458680799248) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384971407) (lf 8855365002464456196160) (lf 131403384971407) (lf 131403384971407)) (node (lf 7315693605) (lf 15570108496) (lf 7315693605) (lf 7315693605)) (lf 3244301)) (node (node (lf 10182981044251920580612) (lf 1135007169977434136) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 6051162634893771505672) (lf 12953526455) (lf 12953526455)) (lf 16980484269) (lf 3162439)) (node (node (lf 778267) (lf 8043708243428550230044) (lf 778267) (lf 778267)) (node (lf 1908935) (lf 9002839847275296391180) (lf 1908935) (lf 1908935)) (lf 7986896983) (lf 3424633))) (node (node (node (lf 2483134469) (lf 1116998271643877440) (lf 2483134469) (lf 2483134469)) (node (lf 8560118005452542083208) (lf 9298122878036193493036) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 104576584825608357357961290) (lf 8707773021182350671910) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 974943)) (node (node (lf 1140973575) (lf 963849490866536464) (lf 1140973575) (lf 1140973575)) (node (lf 133602945163411) (lf 963883575726997582) (lf 133602945163411) (lf 133602945163411)) (node (lf 1908841) (lf 909824986633027634) (lf 1908841) (lf 1908841)) (lf 3391773)) (node (node (lf 14429905047) (lf 131948912214040) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 93467615510536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1974385) (lf 3244369)) (node (node (lf 10805813393) (lf 9150359772062875484200) (lf 10805813393) (lf 10805813393)) (node (lf 1810635) (lf 93468420816916) (lf 1810635) (lf 1810635)) (lf 8121131113) (lf 734172510832263184))) (node (node (node (lf 7305658333200028598407) (lf 864770297587499024) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 1080959575597416494) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16980353243) (lf 11946033202) (lf 16980353243) (lf 16980353243)) (lf 8658034801)) (node (node (lf 44531361898509) (lf 1116978477548142616) (lf 44531361898509) (lf 44531361898509)) (node (lf 134152365310100) (lf 1135039055815114836) (lf 134152365310100) (lf 134152365310100)) (node (lf 136905372803241) (lf 8707773031077955321912) (lf 136905372803241) (lf 136905372803241)) (lf 3162411)) (node (node (lf 14698127515) (lf 8043537106642709839900) (lf 14698127515) (lf 14698127515)) (node (lf 68723570745373) (lf 1062924286098374664) (lf 68723570745373) (lf 68723570745373)) (lf 7852679251) (lf 3539291)) (node (node (lf 10773096719422698307588) (lf 9297996775047603634216) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 130855776895118) (lf 747687702123823140) (lf 130855776895118) (lf 130855776895118)) (lf 1153058410315186360) (lf 819744752848519196))) (node (node (node (lf 2885787659) (lf 6420223621556246741008) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125925) (lf 9150666024534118629430) (lf 130303739125925) (lf 130303739125925)) (node (lf 876647) (lf 655420) (lf 876647) (lf 876647)) (lf 3219847)) (node (node (lf 5570453523) (lf 927836086473162776) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 909817291058266148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224444023324234301610) (lf 127550328799292) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506487)) (node (node (lf 85837127663781805736230924) (lf 9150368772665060474908) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 140750441922744) (lf 115458116829196) (lf 140750441922744) (lf 140750441922744)) (lf 68727329415253) (lf 3244397)) (node (node (lf 127005875314855) (lf 8043744278822639026216) (lf 127005875314855) (lf 127005875314855)) (node (lf 133055269986450) (lf 7305739405685070168100) (lf 133055269986450) (lf 133055269986450)) (lf 16846119099) (lf 864785697394393132)))) (node (node (node (node (lf 155659) (lf 1135007172595253302) (lf 155659) (lf 155659)) (node (lf 101716168335525) (lf 7896071249239915102252) (lf 101716168335525) (lf 101716168335525)) (node (lf 135254360342678) (lf 111061815083046) (lf 135254360342678) (lf 135254360342678)) (lf 139104664527069)) (node (node (lf 9887652997285959254020) (lf 9150368766067990708240) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 981890277923520576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7986815079) (lf 129756465823826) (lf 7986815079) (lf 7986815079)) (lf 3375377)) (node (node (lf 10470203538) (lf 927847081589604376) (lf 10470203538) (lf 10470203538)) (node (lf 12953526441) (lf 7453115184498247565320) (lf 12953526441) (lf 12953526441)) (lf 7584210991) (lf 3293511)) (node (node (lf 1319055) (lf 1116978477548601372) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 990868890009960460) (lf 1663051) (lf 1663051)) (lf 16712130803) (lf 3219847))) (node (node (node (lf 2617319431) (lf 119857706909780) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 9298276000423524368428) (lf 32438747504683) (lf 32438747504683)) (node (lf 1126020867820241050) (lf 11409162282) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105583)) (node (node (lf 3154239495) (lf 1134986279256752144) (lf 3154239495) (lf 3154239495)) (node (lf 12416606357) (lf 1135020364117213262) (lf 12416606357) (lf 12416606357)) (node (lf 13282196226605860044900) (lf 8560280139982768406578) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359007)) (node (node (lf 1677893641) (lf 1135024762163740696) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998078618) (lf 108860778528776) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 70926084186217) (lf 3162451)) (node (node (lf 1319057) (lf 7895990182247599030312) (lf 1319057) (lf 1319057)) (node (lf 15906463885) (lf 108861583835156) (lf 15906463885) (lf 15906463885)) (lf 113643749955258445950943288) (lf 837759150552727568))) (node (node (node (lf 22541666164743) (lf 981863889643962384) (lf 22541666164743) (lf 22541666164743)) (node (lf 33538124898341) (lf 9150566940944269787182) (lf 33538124898341) (lf 33538124898341)) (node (lf 16980353181) (lf 134152364916786) (lf 16980353181) (lf 16980353181)) (lf 17249050865)) (node (node (lf 10035172900632860393480) (lf 837761893560287256) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 9298140915524447191126) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925227) (lf 8707908139066776682552) (lf 1925227) (lf 1925227)) (lf 3359023)) (node (node (lf 14698111115) (lf 6420241642551826022428) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 6272631652368769122316) (lf 516143) (lf 516143)) (lf 7718199347) (lf 3162467)) (node (node (lf 10773348923200854310916) (lf 8855301938875533361192) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 184723389923344) (lf 97867541135396) (lf 184723389923344) (lf 184723389923344)) (lf 8389615707) (lf 981874339434151964))) (node (node (node (lf 80396297311661228071944203) (lf 756683907872915472) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 129753983303844) (lf 8855301948771138011194) (lf 129753983303844) (lf 129753983303844)) (node (lf 106994141370981130044981282) (lf 15838576700) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)) (node (node (lf 14161191059) (lf 1135001672419213336) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558569) (lf 778300) (lf 35737953558569) (lf 35737953558569)) (node (lf 68727060930605) (lf 1044956066809086012) (lf 68727060930605) (lf 68727060930605)) (lf 3359035)) (node (node (lf 121506840682645) (lf 7084387479601361141788) (lf 121506840682645) (lf 121506840682645)) (node (lf 614467) (lf 134149814779916) (lf 614467) (lf 614467)) (lf 13724936103172250681428) (lf 3285391)) (node (node (lf 6715398561535624495238) (lf 9150566937645734903848) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5704933397) (lf 8707691955289546227748) (lf 5704933397) (lf 5704933397)) (lf 68727732084829) (lf 1135001672419213347)))) (node (node (node (node (lf 1204363) (lf 981886984287633466) (lf 1204363) (lf 1204363)) (node (lf 128105521160359) (lf 927836086876094508) (lf 128105521160359) (lf 128105521160359)) (node (lf 5839167513) (lf 127554489745446) (lf 5839167513) (lf 5839167513)) (lf 1139548161054703836)) (node (node (lf 10537246859) (lf 9297996761853464100880) (lf 10537246859) (lf 10537246859)) (node (lf 11289920813158002606098) (lf 8043744292016778559552) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16040927463) (lf 134155183489116) (lf 16040927463) (lf 16040927463)) (lf 3178773)) (node (node (lf 3691192343) (lf 1080969471201902616) (lf 3691192343) (lf 3691192343)) (node (lf 1116998273120780456) (lf 81372987424776) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 16175194343) (lf 3244363)) (node (node (lf 1237135) (lf 9150666010240467468316) (lf 1237135) (lf 1237135)) (node (lf 12175328519691862294538) (lf 9002920912068589207564) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16577880279) (lf 3506557))) (node (node (node (lf 10134560903) (lf 1135039058432458864) (lf 10134560903) (lf 10134560903)) (node (lf 96218878664843) (lf 837765193840148526) (lf 96218878664843) (lf 96218878664843)) (node (lf 68725718605909) (lf 134151828045866) (lf 68725718605909) (lf 68725718605909)) (lf 2023663)) (node (node (lf 11745239183) (lf 756690501989793816) (lf 11745239183) (lf 11745239183)) (node (lf 16443138197) (lf 9150566958536455831630) (lf 16443138197) (lf 16443138197)) (node (lf 13282196226605860044840) (lf 909828284765143096) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3522847)) (node (node (lf 1269787) (lf 6346436651858344083484) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 127552476479496) (lf 35738222026781) (lf 35738222026781)) (lf 13577380161132323209296) (lf 3342675)) (node (node (lf 319523) (lf 7084369471799921393704) (lf 319523) (lf 319523)) (node (lf 15906611341) (lf 127553281785876) (lf 15906611341) (lf 15906611341)) (lf 141303956283625) (lf 105564055535640))) (node (node (node (lf 9740061023700435124228) (lf 6198808649475800924176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59927477723179) (lf 7600923349557583544374) (lf 59927477723179) (lf 59927477723179)) (node (lf 778319) (lf 12348686392) (lf 778319) (lf 778319)) (lf 2105593)) (node (node (lf 720655664502898824) (lf 963862685005709336) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 9150666044325327929434) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7181262891) (lf 1044943972181000252) (lf 7181262891) (lf 7181262891)) (lf 3522863)) (node (node (lf 51129237020685) (lf 774704903452196892) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 6789167508031340363788) (lf 1564847) (lf 1564847)) (lf 16443662515) (lf 3309923)) (node (node (lf 30239724216359) (lf 8043708250025619996712) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026216531) (lf 111061680865316) (lf 63228026216531) (lf 63228026216531)) (lf 16980599027) (lf 819747502097350696))) (node (node (node (lf 11476885643) (lf 9297915697060171284496) (lf 11476885643) (lf 11476885643)) (node (lf 129753983254668) (lf 1080966172667183162) (lf 129753983254668) (lf 129753983254668)) (node (lf 1990891) (lf 127556637229126) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 981880382318559256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 16375513183) (lf 66524279136297) (lf 66524279136297)) (node (lf 13429788191944845590572) (lf 1099005860212703292) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3350935)) (node (node (lf 990879889489084564) (lf 9150422815860589019164) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736546106338197510) (lf 8117369110137863028748) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 139104933028083) (lf 3539313)) (node (node (lf 8486322024707295297670) (lf 9298275998224501112872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7852499029) (lf 90165322678308) (lf 7852499029) (lf 7852499029)) (lf 68727329366077) (lf 837765199141748782))))) (node (node (node (node (node (lf 90117) (lf 981880387217866798) (lf 90117) (lf 90117)) (node (lf 31338833174537) (lf 7084387488397454164012) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839151175) (lf 9003056033251550101540) (lf 5839151175) (lf 5839151175)) (lf 114852675792889672121417788)) (node (node (lf 15944059559941) (lf 774698306382430224) (lf 15944059559941) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 927847081992372288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852597349) (lf 134153975529546) (lf 7852597349) (lf 7852597349)) (lf 3457291)) (node (node (lf 10182728842672787832836) (lf 100061195714584) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279021593) (lf 120952655151184) (lf 66524279021593) (lf 66524279021593)) (lf 15906726061) (lf 3506497)) (node (node (lf 270351) (lf 9150449837458353291292) (lf 270351) (lf 270351)) (node (lf 15503909063) (lf 7748461250260765179916) (lf 15503909063) (lf 15503909063)) (lf 2023543) (lf 3309941))) (node (node (node (lf 1409359877) (lf 981890282822516800) (lf 1409359877) (lf 1409359877)) (node (lf 828755251310133384) (lf 1116987273641623596) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 189124053729304) (lf 1044926379994873894) (lf 189124053729304) (lf 189124053729304)) (lf 1007727)) (node (node (lf 11611119757) (lf 8855301925681393827856) (lf 11611119757) (lf 11611119757)) (node (lf 12550824083) (lf 9150666030031676768320) (lf 12550824083) (lf 12550824083)) (node (lf 16577781927) (lf 97861904072754) (lf 16577781927) (lf 16577781927)) (lf 3326229)) (node (node (lf 14429642899) (lf 981897974504865816) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 738665111048454152) (lf 32439015923739) (lf 32439015923739)) (lf 16040911055) (lf 3490127)) (node (node (lf 2214797329) (lf 774711500521963560) (lf 2214797329) (lf 2214797329)) (node (lf 14698504331) (lf 738671708118220820) (lf 14698504331) (lf 14698504331)) (lf 2039929) (lf 3506559))) (node (node (node (lf 11208417415) (lf 783705503086870544) (lf 11208417415) (lf 11208417415)) (node (lf 129205167055019) (lf 9150512897748741242926) (lf 129205167055019) (lf 129205167055019)) (node (lf 1810651) (lf 1062942977796046890) (lf 1810651) (lf 1810651)) (lf 8658067577)) (node (node (lf 13892706439) (lf 864776894657298456) (lf 13892706439) (lf 13892706439)) (node (lf 101167016476820) (lf 1135024762163740756) (lf 101167016476820) (lf 101167016476820)) (node (lf 136904835915945) (lf 1062950674377441336) (lf 136904835915945) (lf 136904835915945)) (lf 3309861)) (node (node (lf 10537361555) (lf 7600815248872875294748) (lf 10537361555) (lf 10537361555)) (node (lf 35738221912093) (lf 8117369107938839773192) (lf 35738221912093) (lf 35738221912093)) (lf 140753663541484) (lf 3391835)) (node (node (lf 1400995) (lf 7084387486198430908456) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 1062930883168305172) (lf 113813078204559) (lf 113813078204559)) (lf 9445854497302812360888) (lf 774708756574732316))) (node (node (node (lf 11342520455) (lf 8855139796094808195088) (lf 11342520455) (lf 11342520455)) (node (lf 59927477723149) (lf 9150512902146787754038) (lf 59927477723149) (lf 59927477723149)) (node (lf 843877) (lf 134152767569976) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 1204243) (lf 819749693805658136) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 909804096918732812) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040943787) (lf 1062960569982206012) (lf 16040943787) (lf 16040943787)) (lf 3309875)) (node (node (lf 85837127663781805736280084) (lf 6715398554930970476572) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 108861046964236) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16309182643) (lf 3342697)) (node (node (lf 96218610196615) (lf 1080956277062533160) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605092909203) (lf 129753378816036) (lf 133605092909203) (lf 133605092909203)) (lf 16846315707) (lf 783720904101576748)))) (node (node (node (node (lf 90119) (lf 1135002774548742190) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 9297996777246626889772) (lf 57728185999397) (lf 57728185999397)) (node (lf 118211661586583) (lf 97867675353126) (lf 118211661586583) (lf 118211661586583)) (lf 139105067180253)) (node (node (lf 9887580933094851559428) (lf 7084333429808762830864) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 855780147877691534) (lf 9150512907644345892928) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852564517) (lf 15838576720) (lf 7852564517) (lf 7852564517)) (lf 3260685)) (node (node (lf 10182981046450943836164) (lf 864793387331960856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639145) (lf 76974940848136) (lf 12416639145) (lf 12416639145)) (lf 1135039063399415980) (lf 3211591)) (node (node (lf 86441664369572614215221262) (lf 9298086840443081441308) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630345) (lf 909804095509331980) (lf 1630345) (lf 1630345)) (lf 7986798679) (lf 3449251))) (node (node (node (lf 2483200005) (lf 1116998268757762112) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468488) (lf 8855419034664868462636) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 104576584825608357357961242) (lf 8707854085975643488294) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 115457138689183988937637950)) (node (node (lf 3154255887) (lf 981863889644453904) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 981897974504915022) (lf 133603213598867) (lf 133603213598867)) (node (lf 66528037642343) (lf 8560199075189475590194) (lf 66528037642343) (lf 66528037642343)) (lf 3473693)) (node (node (lf 13745439023113) (lf 136347495596056) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260044443) (lf 97865662087176) (lf 138001260044443) (lf 138001260044443)) (lf 62129856946281) (lf 3260753)) (node (node (lf 12953329821) (lf 9297933724652820332584) (lf 12953329821) (lf 12953329821)) (node (lf 1941707) (lf 97866467393556) (lf 1941707) (lf 1941707)) (lf 66528306077753) (lf 756694357259911184))) (node (node (node (lf 1122313) (lf 927820693310210064) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 1116988373153251374) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832853149) (lf 120958225186866) (lf 14832853149) (lf 14832853149)) (lf 8658034753)) (node (node (lf 44531361898505) (lf 1134992876326060056) (lf 44531361898505) (lf 44531361898505)) (node (lf 134152767963284) (lf 1135043453861691476) (lf 134152767963284) (lf 134152767963284)) (node (lf 16175145129) (lf 9002920936257845018680) (lf 16175145129) (lf 16175145129)) (lf 3244331)) (node (node (lf 12550627475) (lf 8855193845887406506012) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 8707908112678497615880) (lf 532543) (lf 532543)) (lf 7852679219) (lf 3277149)) (node (node (lf 10773348923201055662114) (lf 7600923341861002149928) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 130855776862350) (lf 7453232293481722200100) (lf 130855776862350) (lf 130855776862350)) (lf 1153058410180968632) (lf 837759151358033948))) (node (node (node (lf 5033271307) (lf 6715371526736136437776) (lf 5033271307) (lf 5033271307)) (node (lf 130303739125901) (lf 9298276005921082507318) (lf 130303739125901) (lf 130303739125901)) (node (lf 942183) (lf 14093533244) (lf 942183) (lf 942183)) (lf 3227907)) (node (node (lf 10134659219) (lf 94563637493784) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 990882084351082532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1941613) (lf 129749620490300) (lf 1941613) (lf 1941613)) (lf 3178809)) (node (node (lf 86322065875085) (lf 7084369465202851627036) (lf 86322065875085) (lf 86322065875085)) (node (lf 140750441922720) (lf 120955675049996) (lf 140750441922720) (lf 140750441922720)) (lf 68727597867093) (lf 3260781)) (node (node (lf 100617059360903) (lf 8855401018067335692328) (lf 100617059360903) (lf 100617059360903)) (node (lf 133055538421906) (lf 7453313358275015016484) (lf 133055538421906) (lf 133055538421906)) (lf 9298289549712696230074) (lf 981879287706239020)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864793393975787578) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 8855301941074556616748) (lf 92919941079177) (lf 92919941079177)) (node (lf 135254360244374) (lf 11140726822) (lf 135254360244374) (lf 135254360244374)) (lf 1153060609606975724)) (node (node (lf 9887652997286160605188) (lf 7084369458605781860368) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8781505959233624260750) (lf 1080969471202066496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7047274567) (lf 134154512400466) (lf 7047274567) (lf 7047274567)) (lf 3457297)) (node (node (lf 1237015) (lf 105558753935384) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 630578719991365640) (lf 16711688377) (lf 16711688377)) (lf 7449927759) (lf 3342663)) (node (node (lf 1564833) (lf 1134992876326518812) (lf 1564833) (lf 1564833)) (node (lf 12175328519692063694914) (lf 1044912086343712780) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16712130791) (lf 3375485))) (node (node (node (lf 4764803079) (lf 131948912214051) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 819750795330633774) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1126020867820175514) (lf 120957688315946) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105535)) (node (node (lf 5301985295) (lf 9150548910053085855760) (lf 5301985295) (lf 5301985295)) (node (lf 16443187379) (lf 9150548944137946316878) (lf 16443187379) (lf 16443187379)) (node (lf 108807751488355205487820840) (lf 8707854092572713254962) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408159)) (node (node (lf 3825410069) (lf 1080983764853276696) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998013082) (lf 111059801817096) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 62129722695761) (lf 3195219)) (node (node (lf 1581217) (lf 8043564134837543878696) (lf 1581217) (lf 1581217)) (node (lf 1941725) (lf 111060607123476) (lf 1941725) (lf 1941725)) (lf 136905775554793) (lf 864780748316999696))) (node (node (node (lf 13745036271621) (lf 1080943082922508304) (lf 13745036271621) (lf 13745036271621)) (node (lf 24741897609229) (lf 9150666020136072118318) (lf 24741897609229) (lf 24741897609229)) (node (lf 16980353181) (lf 12348522552) (lf 16980353181) (lf 16980353181)) (lf 2105597)) (node (node (lf 10035389081661512728588) (lf 864783491727163416) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424633258023) (lf 9150666042126304673878) (lf 65424633258023) (lf 65424633258023)) (node (lf 7449976939) (lf 9003074058645175894072) (lf 7449976939) (lf 7449976939)) (lf 3408175)) (node (node (lf 14698373275) (lf 6715389547731715719196) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 90169349013516) (lf 1581247) (lf 1581247)) (lf 16577896691) (lf 3195235)) (node (node (lf 11611218085) (lf 9150449844055423057960) (lf 11611218085) (lf 11611218085)) (node (lf 1513271052884099088) (lf 101166076067876) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8389615675) (lf 1080953531236483100))) (node (node (node (lf 10403029131) (lf 8043537100045640073232) (lf 10403029131) (lf 10403029131)) (node (lf 1062944631225090188) (lf 9150449853951027707962) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1925351) (lf 16375513148) (lf 1925351) (lf 1925351)) (lf 3326211)) (node (node (lf 14161207443) (lf 864786790262095896) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 655423) (lf 35737953558553) (lf 35737953558553)) (node (lf 13429788193594314408036) (lf 1062970465587003452) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391803)) (node (node (lf 121506572181645) (lf 7600896313666168111132) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 801717703512834060) (lf 680003) (lf 680003)) (lf 13724918087124272316500) (lf 3375473)) (node (node (lf 8486322024707362447522) (lf 9298140890235679752232) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327672045651) (lf 9002839860469435924516) (lf 64327672045651) (lf 64327672045651)) (lf 68727732019261) (lf 1135001675037114412)))) (node (node (node (node (lf 1335435) (lf 1080966176089964602) (lf 1335435) (lf 1335435)) (node (lf 101716168319113) (lf 7896134299634698403884) (lf 101716168319113) (lf 101716168319113)) (node (lf 8120885273) (lf 129753513033766) (lf 8120885273) (lf 8120885273)) (lf 1153060609204256988)) (node (node (lf 11610988683) (lf 7600923328666862616592) (lf 11610988683) (lf 11610988683)) (node (lf 11289920815357025861650) (lf 8855401031261475225664) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16577798375) (lf 129757942218856) (lf 16577798375) (lf 16577798375)) (lf 3195157)) (node (node (lf 5838675991) (lf 1116998268757737496) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 7453151213295266594824) (lf 1531963) (lf 1531963)) (lf 16175194319) (lf 3293515)) (node (node (lf 855771900466610318) (lf 9298239962830412316700) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14698537163) (lf 1062926485121794060) (lf 14698537163) (lf 14698537163)) (lf 16577880247) (lf 3539325))) (node (node (node (lf 11208302727) (lf 1135043456478969976) (lf 11208302727) (lf 11208302727)) (node (lf 129204361732267) (lf 864786791604420654) (lf 129204361732267) (lf 129204361732267)) (node (lf 51133398294557) (lf 801734196187250730) (lf 51133398294557) (lf 51133398294557)) (lf 2023615)) (node (node (lf 13892722831) (lf 774704900767711256) (lf 13892722831) (lf 13892722831)) (node (lf 12416491669) (lf 9298140911126400680014) (lf 12416491669) (lf 12416491669)) (node (lf 13282196226605860028456) (lf 101160438956088) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3178789)) (node (node (lf 3959660571) (lf 6420223628153316507676) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 129751499767816) (lf 68723839311931) (lf 68723839311931)) (lf 132507192107241) (lf 3178841)) (node (node (lf 352291) (lf 819747496795750440) (lf 352291) (lf 352291)) (node (lf 129757137682572) (lf 129752305074196) (lf 129757137682572) (lf 129757137682572)) (lf 141303956283577) (lf 138549404860440))) (node (node (node (lf 9740061028098481635332) (lf 6346382602065745772560) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403964941) (lf 864791189650931766) (lf 59926403964941) (lf 59926403964941)) (node (lf 2097372) (lf 115461069619256) (lf 2097372) (lf 2097372)) (lf 17249018049)) (node (node (lf 79724123619464) (lf 981877083783626776) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407757334) (lf 909801897895477256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040960235) (lf 1062958370958917692) (lf 16040960235) (lf 16040960235)) (lf 3162419)) (node (node (lf 51131384569877) (lf 7895981168451274506268) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 765688906493804556) (lf 1581121) (lf 1581121)) (lf 16577880275) (lf 3178857)) (node (node (lf 30239724199943) (lf 9150512894450206359592) (lf 30239724199943) (lf 30239724199943)) (node (lf 102158438002440724053245970) (lf 11006509092) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980599019) (lf 837761900606865448))) (node (node (node (lf 13624500363) (lf 6420241635954756255760) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 1116994970223018042) (lf 1433647) (lf 1433647)) (node (lf 1925283) (lf 129755660517446) (lf 1925283) (lf 1925283)) (lf 3260681)) (node (node (lf 1220629) (lf 1080959575597105176) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 6375997500) (lf 66524279136281) (lf 66524279136281)) (node (lf 13429788193594314358828) (lf 1062977062656868432) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3375425)) (node (node (lf 990879889489084556) (lf 9297996768450533867548) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736550504384708614) (lf 8560090967907697573900) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16712114419) (lf 3178869)) (node (node (lf 1384489) (lf 783720898799976492) (lf 1384489) (lf 1384489)) (node (lf 6241820693) (lf 945846087204700196) (lf 6241820693) (lf 6241820693)) (lf 68727329235005) (lf 864786796906020910))))) (node (node (node (node (node (lf 155653) (lf 1080959579020197934) (lf 155653) (lf 155653)) (node (lf 57728185999399) (lf 7600896322462261133356) (lf 57728185999399) (lf 57728185999399)) (node (lf 7986667543) (lf 93469628776486) (lf 7986667543) (lf 7986667543)) (lf 114852565098911132447113276)) (node (node (lf 24740957921293) (lf 8043555114444149587984) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 7896134310629814681664) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7047258149) (lf 14093533264) (lf 7047258149) (lf 7047258149)) (lf 3178765)) (node (node (lf 83418980732527781374738436) (lf 1080963973643681816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11511308765289750265880) (lf 129749620613200) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 16980517101) (lf 3522881)) (node (node (lf 778273) (lf 9298023790048298139676) (lf 778273) (lf 778273)) (node (lf 14430036103) (lf 8117396131735627300876) (lf 14430036103) (lf 14430036103)) (lf 8121147479) (lf 3342709))) (node (node (node (lf 2483101701) (lf 1080969474624847936) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468516) (lf 1135001672419541036) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1794139) (lf 1062940778772791334) (lf 1794139) (lf 1794139)) (lf 1007711)) (node (node (lf 774704907479523466) (lf 9150449830861283524624) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16308986035) (lf 9298239982621621616704) (lf 16308986035) (lf 16308986035)) (node (lf 15503777959) (lf 1044932977064640562) (lf 15503777959) (lf 15503777959)) (lf 3424537)) (node (node (lf 12282159239) (lf 1080977167783411736) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949035) (lf 91268592222216) (lf 67623924949035) (lf 67623924949035)) (lf 16040911023) (lf 3539279)) (node (node (lf 4362346521) (lf 7895981175048344272936) (lf 4362346521) (lf 4362346521)) (node (lf 129207314768011) (lf 91269397528596) (lf 129207314768011) (lf 129207314768011)) (lf 66528440393833) (lf 3539327))) (node (node (node (lf 13355901063) (lf 819734300642705424) (lf 13355901063) (lf 13355901063)) (node (lf 6862972516324592599178) (lf 963865983540953134) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16980353243) (lf 101167015591986) (lf 16980353243) (lf 16980353243)) (lf 8658067569)) (node (node (lf 13892968591) (lf 85767544340504) (lf 13892968591) (lf 13892968591)) (node (lf 134152768077988) (lf 1080983764853276756) (lf 134152768077988) (lf 134152768077988)) (node (lf 15638257833) (lf 1098979471933276216) (lf 15638257833) (lf 15638257833)) (lf 3326245)) (node (node (lf 10537361547) (lf 756690504942682140) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311917) (lf 74772159889416) (lf 68723839311917) (lf 68723839311917)) (lf 140753663541480) (lf 3473755)) (node (node (lf 1466531) (lf 837761895305265192) (lf 1466531) (lf 1466531)) (node (lf 130855776895174) (lf 8117513229723985657876) (lf 130855776895174) (lf 130855776895174)) (lf 1153058410315284664) (lf 774704902311346204))) (node (node (node (lf 11342585993) (lf 9297861653864642740240) (lf 11342585993) (lf 11342585993)) (node (lf 11068532865973856059404) (lf 1080963973643927606) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 876645) (lf 13288128572) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 3422724115) (lf 837764092583575576) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 990868890211549196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16846250155) (lf 115454224498748) (lf 16846250155) (lf 16846250155)) (lf 3359031)) (node (node (lf 85837127663781805736280076) (lf 783712102706954268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 111060070252556) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9224480056519836713138) (lf 3178861)) (node (node (lf 127005338443943) (lf 1116985074618368040) (lf 127005338443943) (lf 127005338443943)) (node (lf 133055538446547) (lf 134151425392676) (lf 133055538446547) (lf 133055538446547)) (lf 16846250203) (lf 819749701120606252)))) (node (node (node (node (lf 155655) (lf 864791194952532022) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 7600923344060025405484) (lf 57727112224777) (lf 57727112224777)) (node (lf 135254360342726) (lf 101166210285606) (lf 135254360342726) (lf 135254360342726)) (lf 141304224719085)) (node (node (lf 9887652990688889487364) (lf 783705505637187600) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664260774) (lf 9298086860234290741312) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1892455) (lf 16375513168) (lf 1892455) (lf 1892455)) (lf 3293453)) (node (node (lf 10182981046451145187332) (lf 102260219002904) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16711622839) (lf 6567671468958578475016) (lf 16711622839) (lf 16711622839)) (lf 1957999) (lf 3227975)) (node (node (lf 1319067) (lf 963856087936303132) (lf 1319067) (lf 1319067)) (node (lf 1908873) (lf 76971183144972) (lf 1908873) (lf 1908873)) (lf 7986798647) (lf 3539321))) (node (node (node (lf 1006706695) (lf 1135012670153392192) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962452104) (lf 9150666019036560490540) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 104576584825608357357895706) (lf 101166478721066) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105595)) (node (node (lf 5301739535) (lf 1080943082922999824) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 1080977167783460942) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66528037642341) (lf 8707773027779420438578) (lf 66528037642341) (lf 66528037642341)) (lf 3490077)) (node (node (lf 18143619751945) (lf 138546787287064) (lf 18143619751945) (lf 18143619751945)) (node (lf 855786745484361882) (lf 101164197019656) (lf 855786745484361882) (lf 855786745484361882)) (lf 62129856946257) (lf 3293521)) (node (node (lf 1319069) (lf 7600842277067709333544) (lf 1319069) (lf 1319069)) (node (lf 1663117) (lf 101165002326036) (lf 1663117) (lf 1663117)) (lf 8121131065) (lf 774708755769425936))) (node (node (node (lf 13745036271623) (lf 79170474541072) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 1135002771931168814) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2072797) (lf 127555295051826) (lf 2072797) (lf 2072797)) (lf 8657969217)) (node (node (lf 44531361882121) (lf 774711497837576216) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 8855419057754612645974) (lf 1499191) (lf 1499191)) (node (lf 16712016041) (lf 8707854095871248138296) (lf 16712016041) (lf 16712016041)) (lf 3260715)) (node (node (lf 14698111123) (lf 9150341751067296202780) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 6051198665889813790732) (lf 516155) (lf 516155)) (lf 7986896947) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 864783493069537320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62127843434513) (lf 93469494558756) (lf 62127843434513) (lf 62127843434513)) (lf 2056315) (lf 864780749122306076))) (node (node (node (lf 2885902347) (lf 6862945479326081286160) (lf 2885902347) (lf 2885902347)) (node (lf 130303739076749) (lf 7600923351756606799930) (lf 130303739076749) (lf 130303739076749)) (node (lf 942187) (lf 14764703804) (lf 942187) (lf 942187)) (lf 3285391)) (node (node (lf 10403094675) (lf 1080958476085461016) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 12819300408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68727060930667) (lf 1044950569250865212) (lf 68727060930667) (lf 68727060930667)) (lf 3309881)) (node (node (lf 121506572230805) (lf 819740899725983772) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620231119008) (lf 127552744914956) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 112434676557187077582389332) (lf 3309933)) (node (node (lf 127005875364007) (lf 9150548923247225389096) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241820755) (lf 828752496758816804) (lf 6241820755) (lf 6241820755)) (lf 2072701) (lf 1080958479508570156)))) (node (node (node (node (lf 1138823) (lf 927843788759089210) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 9150449846254446313516) (lf 128104447402149) (lf 128104447402149)) (node (lf 1108003719927611542) (lf 115459861659686) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153060609606975708)) (node (node (lf 9731940491) (lf 9150404794865009737744) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 1116998268757901376) (lf 1466419) (lf 1466419)) (node (lf 7047274535) (lf 127558113624156) (lf 7047274535) (lf 7047274535)) (lf 3490065)) (node (node (lf 1677910035) (lf 963875879145439256) (lf 1677910035) (lf 1677910035)) (node (lf 16711622825) (lf 8117197971152999383048) (lf 16711622825) (lf 16711622825)) (lf 7449731119) (lf 3162443)) (node (node (lf 1269911) (lf 8043744272225569259548) (lf 1269911) (lf 1269911)) (node (lf 12175256455500754599946) (lf 1062926485121630220) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130775) (lf 3391869))) (node (node (node (lf 4765048839) (lf 138549404860500) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 7896026214343152943150) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1126020317460381850) (lf 127554758180906) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2056439)) (node (node (lf 9731956875) (lf 9150666003643397701648) (lf 9731956875) (lf 9731956875)) (node (lf 12013838485) (lf 9298122896727891165262) (lf 12013838485) (lf 12013838485)) (node (lf 13282160193960349040680) (lf 8707908135768241799218) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473695)) (node (node (lf 3825410057) (lf 1117024657037197336) (lf 3825410057) (lf 3825410057)) (node (lf 9224227823600260169882) (lf 9127460872) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13577380161132323242088) (lf 3277139)) (node (node (lf 1335331) (lf 9150368779262130241576) (lf 1335331) (lf 1335331)) (node (lf 1810573) (lf 9932767252) (lf 1810573) (lf 1810573)) (lf 136905775554745) (lf 94568939094040))) (node (node (node (lf 22541666230281) (lf 1116971880478343184) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964965) (lf 9298239972726016966702) (lf 59926403964965) (lf 59926403964965)) (node (lf 778331) (lf 108863999754296) (lf 778331) (lf 778331)) (lf 17249050817)) (node (node (lf 10035389081661512728584) (lf 927833887449874456) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 65424633258007) (lf 9298239994716249522262) (lf 65424633258007) (lf 65424633258007)) (node (lf 7315742795) (lf 108857020432444) (lf 7315742795) (lf 7315742795)) (lf 3457327)) (node (node (lf 15944730714125) (lf 7084324429206577840156) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 738667308729532428) (lf 1564859) (lf 1564859)) (lf 16846332147) (lf 3228003)) (node (node (lf 94569275629730) (lf 9298023796645367906344) (lf 94569275629730) (lf 94569275629730)) (node (lf 1728595) (lf 11006345252) (lf 1728595) (lf 1728595)) (lf 8255332411) (lf 1134996726765027356))) (node (node (node (lf 11476770955) (lf 8855193839290336739344) (lf 11476770955) (lf 11476770955)) (node (lf 129753983303820) (lf 9298023806540972556346) (lf 129753983303820) (lf 129753983303820)) (node (lf 1990887) (lf 13288210502) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 14161240211) (lf 927837185984806936) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 778320) (lf 66524816023607) (lf 66524816023607)) (node (lf 13429734148749317144620) (lf 1098999263142838332) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3473723)) (node (node (lf 720662262378037388) (lf 837755298235498524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 7453286323483111211020) (lf 1630279) (lf 1630279)) (lf 13724936101522781798484) (lf 3457393)) (node (node (lf 8486285992611741450374) (lf 9150666016837537234984) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995624981) (lf 891802890870947876) (lf 51132995624981) (lf 51132995624981)) (lf 70926889558109) (lf 1135001672419401772)))) (node (node (node (node (lf 1335443) (lf 1135009371618508858) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 9150512896649229615148) (lf 128105521160357) (lf 128105521160357)) (node (lf 8120868889) (lf 134151559610406) (lf 8120868889) (lf 8120868889)) (lf 1056891)) (node (node (lf 95118293082253) (lf 864770298930003984) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550856883) (lf 9150548936441364922432) (lf 12550856883) (lf 12550856883)) (node (lf 15638257863) (lf 134155988795496) (lf 15638257863) (lf 15638257863)) (lf 3227925)) (node (node (lf 5838659591) (lf 1135012667535654936) (lf 5838659591) (lf 5838659591)) (node (lf 33539064487979) (lf 666607517010395144) (lf 33539064487979) (lf 33539064487979)) (lf 16175194287) (lf 3342667)) (node (node (lf 2214830105) (lf 9298275991627431346204) (lf 2214830105) (lf 2214830105)) (node (lf 15772278987) (lf 8560280119092047478796) (lf 15772278987) (lf 15772278987)) (lf 16577781975) (lf 3359103))) (node (node (node (lf 13355786375) (lf 702640708586242064) (lf 13355786375) (lf 13355786375)) (node (lf 102815948431499) (lf 7896071250339426730030) (lf 102815948431499) (lf 102815948431499)) (node (lf 68725718605853) (lf 828755793951522858) (lf 68725718605853) (lf 68725718605853)) (lf 1958079)) (node (node (lf 11745222795) (lf 783712100156669976) (lf 11745222795) (lf 11745222795)) (node (lf 16443187365) (lf 9150666037728258162766) (lf 16443187365) (lf 16443187365)) (node (lf 16175145191) (lf 945857082320977976) (lf 16175145191) (lf 16175145191)) (lf 3195173)) (node (node (lf 6107144219) (lf 6715371533333206204444) (lf 6107144219) (lf 6107144219)) (node (lf 33539064438813) (lf 134149546344456) (lf 33539064438813) (lf 33539064438813)) (lf 141303419347177) (lf 3227993)) (node (node (lf 417827) (lf 8855256902879259574312) (lf 417827) (lf 417827)) (node (lf 44535523139655) (lf 134150351650836) (lf 44535523139655) (lf 44535523139655)) (lf 136905641238713) (lf 756690501989851164))) (node (node (node (lf 9740061028098951421958) (lf 6862891436130552741904) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 33538124849165) (lf 8855301946572114755638) (lf 33538124849165) (lf 33538124849165)) (node (lf 1802400) (lf 120958627840056) (lf 1802400) (lf 1802400)) (lf 2105585)) (node (node (lf 87970662170764) (lf 1080956277062172696) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107957927) (lf 990866691188293640) (lf 101717107957927) (lf 101717107957927)) (node (lf 16846266603) (lf 111056043720764) (lf 16846266603) (lf 16846266603)) (lf 3195187)) (node (node (lf 51131384569869) (lf 8855211860285916020764) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806208975238779568160) (lf 97865930522636) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16577880243) (lf 3211625)) (node (node (lf 56628540203047) (lf 9298086847040151207976) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020455122562727954) (lf 115459727441956) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16980599003) (lf 864783498371137576))) (node (node (node (lf 7453250302387237781643) (lf 6715389541134645952528) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 1135009369000935482) (lf 25841409253391) (lf 25841409253391)) (node (lf 1990819) (lf 13556645962) (lf 1990819) (lf 1990819)) (lf 3293449)) (node (node (lf 15944596496403) (lf 1135002771930857496) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953443865) (lf 909835982755938374) (lf 35737953443865) (lf 35737953443865)) (node (lf 16175177963) (lf 9003002015344788996178) (lf 16175177963) (lf 16175177963)) (lf 3408193)) (node (node (lf 990878240020267148) (lf 7600923335263932383260) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430101703) (lf 8707664920497642422284) (lf 14430101703) (lf 14430101703)) (lf 16980549875) (lf 3195253)) (node (node (lf 31338833174565) (lf 7084369473998944649260) (lf 31338833174565) (lf 31338833174565)) (node (lf 7852433429) (lf 990882084149493796) (lf 7852433429) (lf 7852433429)) (lf 68726792364093) (lf 95663149137955))))) (node (node (node (node (node (lf 286725) (lf 1116988373152940067) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 837764094328520748) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426781003799) (lf 765703200144965670) (lf 65426781003799) (lf 65426781003799)) (lf 114852675792886373586534460)) (node (node (lf 24740957888517) (lf 9150359758868735950864) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384971431) (lf 8043708263219759530048) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852630117) (lf 14764703824) (lf 7852630117) (lf 7852630117)) (lf 3195149)) (node (node (lf 10182981046451145187346) (lf 1116992771199516696) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11511308769138242289688) (lf 5460866824533992112136) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 16175177901) (lf 3547567)) (node (node (lf 221199) (lf 927827290783072284) (lf 221199) (lf 221199)) (node (lf 1035945575865442438) (lf 8560117989505461846028) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8121147447) (lf 3252619))) (node (node (node (lf 1409392645) (lf 1116998268757737507) (lf 1409392645) (lf 1409392645)) (node (lf 1044928033423917192) (lf 8855401020266358947884) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51133398278219) (lf 7748542329347709157414) (lf 51133398278219) (lf 51133398278219)) (lf 974959)) (node (node (lf 1171471) (lf 9298023783451228373008) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 9298276011418640646208) (lf 16308920467) (lf 16308920467)) (node (lf 9076870068535266164902) (lf 1062947375842558002) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375389)) (node (node (lf 14429642887) (lf 1117005965339246616) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 747672308961034248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040714415) (lf 3211601)) (node (node (lf 4362346513) (lf 8855211866882985787432) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212746) (lf 8560036929110215540756) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 70926621122665) (lf 94568939282476))) (node (node (node (lf 13356032135) (lf 837748699420622864) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695816810658) (lf 981880382318870574) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14832853149) (lf 11945869362) (lf 14832853149) (lf 14832853149)) (lf 8658067521)) (node (node (lf 1187857) (lf 1080949679992307736) (lf 1187857) (lf 1187857)) (node (lf 134152768077972) (lf 1117024657037197396) (lf 134152768077972) (lf 134152768077972)) (node (lf 16712081641) (lf 8560199078488010473528) (lf 16712081641) (lf 16712081641)) (lf 3162407)) (node (node (lf 12550643867) (lf 7895963154052764991516) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 1044909887320457224) (lf 68723839311901) (lf 68723839311901)) (lf 140753663525096) (lf 3490139)) (node (node (lf 1351717) (lf 8855274917277769089064) (lf 1351717) (lf 1351717)) (node (lf 113813011087502) (lf 91270471270436) (lf 113813011087502) (lf 113813011087502)) (lf 1121531563521933496) (lf 783715955829489692))) (node (node (node (lf 92368641532038) (lf 6346436645261274316816) (lf 92368641532038) (lf 92368641532038)) (node (lf 95119232770189) (lf 1116992771199762486) (lf 95119232770189) (lf 95119232770189)) (node (lf 942181) (lf 13556596796) (lf 942181) (lf 942181)) (lf 3195139)) (node (node (lf 5570207763) (lf 864785690750451736) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 1044916484390510612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772246187) (lf 120952453726268) (lf 15772246187) (lf 15772246187)) (lf 3424567)) (node (node (lf 85837127663780156267462668) (lf 8855220867485170778140) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115624272032) (lf 9395896332) (lf 106115624272032) (lf 106115624272032)) (lf 2007157) (lf 3195245)) (node (node (lf 100616656707719) (lf 1134999473396285480) (lf 100616656707719) (lf 100616656707719)) (node (lf 119861130453138) (lf 828752495416639524) (lf 119861130453138) (lf 119861130453138)) (lf 16846250171) (lf 837764099630121004)))) (node (node (node (node (lf 286727) (lf 981884785264377910) (lf 286727) (lf 286727)) (node (lf 57728185999369) (lf 864785692092792876) (lf 57728185999369) (lf 57728185999369)) (node (lf 118211594469526) (lf 11140562982) (lf 118211594469526) (lf 118211594469526)) (lf 141304224653533)) (node (node (lf 9887652997286160605194) (lf 8855220860888101011472) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1071961176664260750) (lf 963875879145603136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7449944167) (lf 127557442535506) (lf 7449944167) (lf 7449944167)) (lf 3326221)) (node (node (lf 10537312403) (lf 1135009369000722456) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297257) (lf 630578718649188360) (lf 136901614297257) (lf 136901614297257)) (lf 7584211023) (lf 3260743)) (node (node (lf 1319063) (lf 1080949679992766492) (lf 1319063) (lf 1319063)) (node (lf 15570878600) (lf 945832893065166860) (lf 15570878600) (lf 15570878600)) (lf 7986667575) (lf 3187075))) (node (node (node (lf 1543577607) (lf 113260637093966) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 9298239971626505338924) (lf 1400875) (lf 1400875)) (node (lf 138003542139091) (lf 11408998442) (lf 138003542139091) (lf 138003542139091)) (lf 2105591)) (node (node (lf 3154239499) (lf 1116971880478834704) (lf 3154239499) (lf 3154239499)) (node (lf 12416606373) (lf 1117005965339295822) (lf 12416606373) (lf 12416606373)) (node (lf 66528037642281) (lf 990889780731052082) (lf 66528037642281) (lf 66528037642281)) (lf 3522845)) (node (node (lf 31337759285257) (lf 981902372551442456) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078634) (lf 9127297032) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 62129856913489) (lf 3342673)) (node (node (lf 12953329809) (lf 783718699776720936) (lf 12953329809) (lf 12953329809)) (node (lf 14832722061) (lf 9932603412) (lf 14832722061) (lf 14832722061)) (lf 8121032761) (lf 783715955024183312))) (node (node (node (lf 22541129293831) (lf 963849490866044944) (lf 22541129293831) (lf 22541129293831)) (node (lf 1417261) (lf 8855419035764380090414) (lf 1417261) (lf 1417261)) (node (lf 1810589) (lf 129754318340146) (lf 1810589) (lf 1810589)) (lf 17249050873)) (node (node (lf 44532435656713) (lf 819747494782369816) (lf 44532435656713) (lf 44532435656713)) (node (lf 31339772796967) (lf 9150566962934502342742) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117024664621465768) (lf 9003002001051137835064) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3391789)) (node (node (lf 12550627467) (lf 9297915703657241051164) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 81373255860236) (lf 516151) (lf 516151)) (lf 8255332403) (lf 3514795)) (node (node (lf 10773348921001831055364) (lf 7896071247040891846696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 184725470322766) (lf 765702100633337892) (lf 184725470322766) (lf 184725470322766)) (lf 8389615731) (lf 927831143905607708))) (node (node (node (lf 5033517067) (lf 7084306408210998558736) (lf 5033517067) (lf 5033517067)) (node (lf 95119165653132) (lf 864793388674187322) (lf 95119165653132) (lf 95119165653132)) (node (lf 876611) (lf 15570108476) (lf 876611) (lf 876611)) (lf 3293443)) (node (node (lf 12013707411) (lf 1116987273641295896) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 12348809272) (lf 1515577) (lf 1515577)) (node (lf 68727060930661) (lf 1062964968028782652) (lf 68727060930661) (lf 68727060930661)) (lf 3326265)) (node (node (lf 88521223348365) (lf 9150404801462079504412) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 129751768203276) (lf 581699) (lf 581699)) (lf 13724936103172250681444) (lf 3342701)) (node (node (lf 127005875298439) (lf 8855419032465845207080) (lf 127005875298439) (lf 127005875298439)) (node (lf 7852433491) (lf 8560118002699601379364) (lf 7852433491) (lf 7852433491)) (lf 68727732084845) (lf 1116987276527599660)))) (node (node (node (node (lf 1204359) (lf 102265520816186) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 9298023798844391161900) (lf 101716168335497) (lf 101716168335497)) (node (lf 8120885333) (lf 120957419880486) (lf 8120885333) (lf 8120885333)) (lf 1153060609606910172)) (node (node (lf 95118293049483) (lf 7084387473004291375120) (lf 95118293049483) (lf 95118293049483)) (node (lf 11289668611578869858322) (lf 1135012667535818816) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6912794663) (lf 129757136912476) (lf 6912794663) (lf 6912794663)) (lf 3522833)) (node (node (lf 1677910023) (lf 981890277923356696) (lf 1677910023) (lf 1677910023)) (node (lf 136902151184553) (lf 6051198663690790535176) (lf 136902151184553) (lf 136902151184553)) (lf 16175194347) (lf 3195211)) (node (node (lf 1269903) (lf 8855419025868775440412) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 8117477196528920117260) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712130743) (lf 3416479))) (node (node (node (lf 9597689991) (lf 1135026963804553306) (lf 9597689991) (lf 9597689991)) (node (lf 102816082665643) (lf 8855256906177794457646) (lf 102816082665643) (lf 102816082665643)) (node (lf 1810525) (lf 129753781469226) (lf 1810525) (lf 1810525)) (lf 2056431)) (node (node (lf 9731956871) (lf 9298239956233342550032) (lf 9731956871) (lf 9731956871)) (node (lf 16443138213) (lf 8855419053356566134862) (lf 16443138213) (lf 16443138213)) (node (lf 13282196222757368004648) (lf 891813885987225656) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490079)) (node (node (lf 84626873552489231146975240) (lf 1135043453861691416) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738222026797) (lf 120955406614536) (lf 35738222026797) (lf 35738222026797)) (lf 13577380161132323242064) (lf 3293523)) (node (node (lf 303139) (lf 9297942731852075089960) (lf 303139) (lf 303139)) (node (lf 1941645) (lf 120956211920916) (lf 1941645) (lf 1941645)) (lf 136905775456441) (lf 95668450738200))) (node (node (node (lf 9739988966106397196292) (lf 1134986279256260624) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538124898317) (lf 9298276001523035996206) (lf 33538124898317) (lf 33538124898317)) (node (lf 778327) (lf 111063023042616) (lf 778327) (lf 778327)) (lf 17249018097)) (node (node (lf 79724190736521) (lf 92364614205464) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 9298276023513268551766) (lf 65424633159703) (lf 65424633159703)) (node (lf 7315742763) (lf 945864778902454332) (lf 7315742763) (lf 7315742763)) (lf 3506479)) (node (node (lf 33537050976269) (lf 7600833263271384809500) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 93467883945996) (lf 1564855) (lf 1564855)) (lf 16443662547) (lf 3260771)) (node (node (lf 1368103) (lf 927833887852838952) (lf 1368103) (lf 1368103)) (node (lf 50033618231379) (lf 108862657576996) (lf 50033618231379) (lf 50033618231379)) (lf 8255135803) (lf 774711505823563816))) (node (node (node (lf 11476787339) (lf 9150341744470226436112) (lf 11476787339) (lf 11476787339)) (node (lf 1062944631225090188) (lf 9298086856935755857978) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1892515) (lf 115462009143366) (lf 1892515) (lf 1892515)) (lf 3178761)) (node (node (lf 14161436819) (lf 95663149137944) (lf 14161436819) (lf 14161436819)) (node (lf 31339772715033) (lf 15838576735) (lf 31339772715033) (lf 31339772715033)) (node (lf 13429788193594314407980) (lf 1062977062656868412) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3506491)) (node (node (lf 8117288054694580748428) (lf 8855274910680699322396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504854511682) (lf 801717704855011340) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 13724936103172250566740) (lf 3482023)) (node (node (lf 8486322021408760414342) (lf 9298239969427482083368) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327135158293) (lf 909817289648865316) (lf 64327135158293) (lf 64327135158293)) (lf 68727329366109) (lf 819750800632234030)))) (node (node (node (node (lf 89070240874630) (lf 927847087293972544) (lf 89070240874630) (lf 89070240874630)) (node (lf 128104447385737) (lf 9298086849239174463532) (lf 128104447385737) (lf 128104447385737)) (node (lf 189124053745748) (lf 7453286337776762372134) (lf 189124053745748) (lf 189124053745748)) (lf 1056863)) (node (node (lf 10537279629) (lf 7896071233846752313360) (lf 10537279629) (lf 10537279629)) (node (lf 12282388627) (lf 9298122889031309770816) (lf 12282388627) (lf 12282388627)) (node (lf 15638257831) (lf 134156257230956) (lf 15638257831) (lf 15638257831)) (lf 3277077)) (node (node (lf 5838921751) (lf 113255335444504) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487963) (lf 90169080578056) (lf 33539064487963) (lf 33539064487963)) (lf 16040943823) (lf 3359055)) (node (node (lf 2214830097) (lf 6715389554328785485864) (lf 2214830097) (lf 2214830097)) (node (lf 13893197963) (lf 8707854071681992327180) (lf 13893197963) (lf 13893197963)) (lf 16577781943) (lf 3383707))) (node (node (node (lf 11208351879) (lf 756683904919994384) (lf 11208351879) (lf 11208351879)) (node (lf 129205167038635) (lf 9150449847353957941294) (lf 129205167038635) (lf 129205167038635)) (node (lf 68725718556701) (lf 909820588183748650) (lf 68725718556701) (lf 68725718556701)) (lf 1153058960071049406)) (node (node (lf 13892706443) (lf 819740897712504856) (lf 13892706443) (lf 13892706443)) (node (lf 16443187349) (lf 981902372551442516) (lf 16443187349) (lf 16443187349)) (node (lf 132506789404841) (lf 990893079265771576) (lf 132506789404841) (lf 132506789404841)) (lf 3227941)) (node (node (lf 3959644179) (lf 6862945485923151052828) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860077) (lf 801715504489578504) (lf 68723570860077) (lf 68723570860077)) (lf 1153054011731837160) (lf 3277145)) (node (node (lf 1351843) (lf 9150404808059149271080) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929465358) (lf 7453286327881157722132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 141303956185273) (lf 756694358065217564))) (node (node (node (lf 9740061028098951421956) (lf 7084252365015470014480) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 59927477723173) (lf 9150449851752004452406) (lf 59927477723173) (lf 59927477723173)) (node (lf 17181671584) (lf 127555697705016) (lf 17181671584) (lf 17181671584)) (lf 17248952513)) (node (node (lf 87970662170760) (lf 1116985074618007576) (lf 87970662170760) (lf 87970662170760)) (node (lf 135802102669491) (lf 9395757068) (lf 135802102669491) (lf 135802102669491)) (node (lf 15906726091) (lf 945866977925742652) (lf 15906726091) (lf 15906726091)) (lf 3227955)) (node (node (lf 85835946946058649289785356) (lf 9150359765465805717532) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601592) (lf 101164465455116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16846315731) (lf 3228009)) (node (node (lf 88859811120682653817520134) (lf 963862685006069800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361377491) (lf 120957285662756) (lf 133605361377491) (lf 133605361377491)) (lf 16980598971) (lf 981877088682983464))) (node (node (node (lf 1155085) (lf 6862963493724590800912) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 9298239979323086733370) (lf 61026049810471) (lf 61026049810471)) (node (lf 133056612319394) (lf 127556905664586) (lf 133056612319394) (lf 133056612319394)) (lf 3326217)) (node (node (lf 15944596496389) (lf 864791188308672536) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524816023593) (lf 990900776048754758) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980484331) (lf 9003074085033454960744) (lf 16980484331) (lf 16980484331)) (lf 3440961)) (node (node (lf 990879889489035404) (lf 864776895999770652) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503843527) (lf 7305739392490930634764) (lf 15503843527) (lf 15503843527)) (lf 16980582645) (lf 3228021)) (node (node (lf 22542605918217) (lf 9150404810258172526636) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327672045589) (lf 1044925280483246116) (lf 64327672045589) (lf 64327672045589)) (lf 114852675792889672658419772) (lf 95668451049518))))))
set_option maxRecDepth 524288 in
private def p22916 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c34147058e0e1c1236cc7070db11a5e383869683171d3c0c546ad8e9e1ab2391c74f0e451be63a787468d2b1d3c34a40138df2004a362c6f90d891a3e37c868e8cff1be433f466f8e9a19ba3a0c74d0e811cb63a6872c8d1b1d3434647378e9a1cda339c7770ce51dd63bb87748dab1ddc36a40718f2e01c23b8c7970f291d0e3cb87428de71e5c37946cf8f2e1b3a3a9c79f0ea51a063cf86808e3f1e7c38f46f18f3e1bc2372c79f0dc91d663b887808e971dc43a5473f8ee21cfa394c7870e511c663c387188d131e1c34447278f221c9a35bc78f0d6d198e3c786628e631e3c398462b8f4a18aa3abc7a10c551d563d1862a8ea71e7431544718eae11c23a8c75508e11ae63a984708d6f1d4423846b58eb211c20c5c6b703151ac635a818a8d071ae40c546818d62062a038c68100e119ce3418070802719cc009466f8cde004a335c66b0025199e33380128cc7198c0094327869a0c9a194c34d065110ae22a842a878311641e0439586e20e521ccc37107310e4e1b8839287bb0dcc1ee49b986aa26e26dac21314bd36ae0e08db49b130d546d54d6b89b236226a5c4891a9534ce1b78d6a8a8f0d642a3436986aa34ca146c35905190a4e1ac8292848b070c122424983860922123c1c3048d0b9e1ab82e685d70d5c17542ed86ae0bb219ac35506690cbe1aa832e865b0d5419641f7838207da0f9c1c103e507e60e081f88497070c12541f1838207c2172c35705c90ba61ab82e8855b0714156424d838609321a9c35306d10d9e1a983669b3f146c6894d498386367a3c5c3571a910b860e082e08d4b1e2c35246b38d66062a373c78b0dcd34be69782989ba731842fc8c629ba308dc1964dcf80aa2cb26e6c6a10f05372e02384a5070d372606080bd003d371e5db8c6d1b8b055c5b54dc383420ce409d81628d5f1c1c3574dc182c6098c0b049b98bbe0cba121c243065d1e263c5878891ff23fc4dc88d305ea233a4dcc30105f626e247fc30305f20bfc47f4db1893e133a4dfc5631b61241e4df8906941328244c18979066e257a6dfc59d0706104a6d8c0f707d128266d88a15067228226dec26d03a90cc61aa833094bf00ec03349bf94be0bf417989be94bf274c17b8a5e920f241c46f82f1123536ee07883ea9b7304446dbc01700cd36d601d81f68947128c250863e9b6708dc1974299837a0a626d8c33d068629ca53dc99114f60ce454a4daf84c62d4a6d6c0f107d136ae2ef83309b53124c01984b700b6369e3b0867d8e9a19f26d2c1c1093e07ca6d1c0ab05090cce1aa83329b43051c0bd4d9f89ce01ec1254d9d8352027406e429186b20a426cdc35303560d9a6cccb5716c209645b74d97851a1496292852108fd36560dd80690469364e32e84609b232cb40668b5e9b1f2eb40988b2c9b1b18d431685c89b1719143004d89837601bc11a4d879a7e0422350c74d0d411a8e37c86a29a2b129468a417f86a619840bf4d858cc2117a6c1c51106a202ac1414d818c8e0d82377c4870ddd35fe69586ba9afb35e4327863e9af706c46bb45bf8cc235ea2dbc5b70b7e18fa36dc13107fa0422070c78f0db5036e070819101b535ee0d9846085b30d3c16c42a9803e346415482e88da31e7c36846a98f2e1aa26bcc5db0bb211fa6bbc0b901bd35d65ed8c1303fe2cd20eac1bf03a907d60e081f49a2b070468a436d86a60db26b9c5bd099d35c60c380d28c37031430d4d6f86aa179c28b863e82ff06cc1b6417d82fa06340bf4d5988e2356427c4d6d890a073a6b5c497006a0dea6b4c07908ee11cc1268d678296007a6b2c1cd00b2358e35e86798f2219e22e5c51d0a85171e2e5862f0b8d35863b486be9abf08340e64d5d804203340464d5b88e235663b2878f0ea1352e0db80291a95355e2998d5589aa13d26a9c0ef003d35460db825103a1353e2fc84f68ed31e1c3b44d4d8bf215d26a5c26103a135262d0812905d11c5638a878f0d75351e1fb80e70215351624581d09a87168409484109a83042c69fc6c10d3f1dc434f4d3d8e2a1e3c3424d3b8b6616e431f4d398322063c148863905d5151e28e829089f701d405242e1893e0864170804303ed13de27d846509ed15062a086310a8d34de26a84f89a6b04d42d688549a67179c1974d2188d212d2003c007000a3482698c0ed01d6066a697c6db0f1e1dea30dc52707910a3e1ac828e8c331864316861a9a43152c14c47118e9a1c42364cd210d911c263c787148ccb19943844d27800e00146934d2d8e121e3c3ad4d2b8f1e1b2239ac70b0e2d1bbe2fc84f88ceb19d4377466d8cda1cd2004c00900021d7624983788cd319a43ae4d29896e11ac2b64d27863a152c14d46e18cda1b82385c6690e1534962d48b709a471c54690c78f0ec9347e1c48c748e37191429c428b86b20a2a338c6710e351b1e3c786c69a3b1b1c3c786ea9a371b7c365c7870d951a4e3bb8692824f048c093801e9a330494090801e86d70d4c1b54d178156035268ac04703ed344e1cd83c89a231bc43cf879286c70d2c1b14d0f810a0342686cb5704c230da685cb5317c6342612d8bcc9a0f09845b84d05831e06540bd41cd836e07325a6cc710a6631ba58bcc4f0a663132584c21104f12c1e5848b07004200945a64b0796122c5c0148b069613008c013802b1611340e131825916ad340612c825f1799) (q (ReplayFast.packedGroup 6 0x1e1c5764f199ac63afa78bc55707d118ce319819308c13bb62fe8eec90fb0bcc43e4f1584f209bc270824c9e270bec18089fc9e2319f47864f0f8c221602786c03300b53c2e015812f04123ad26d6c5571b593c2603a824c9e0f139c03d824c9e0b00943a346b98d7212da77dc48504163bea781c4d9072d3c060728ef31b9a1b6a779c4831de53bfe1bd846b07b51c3e336870e9dfb121477dce330e8d3be624581ce9def358c0e64ef588b202cc0c546678e16199a422c84505ea212276ac0e51da93bce2a58ee49de3129402381f89ddf131c2e04eed891207446b08d369dd71aec36186bf0e121a343b48397011a0f3427a4ee9826a016a771c06b1dc50dde24983769abb01ac6ae4ee780d60242772c5a907fa15ca771c6c30d1a0242770c6c10eb215ba76fc5570b013b7607b856305593b5e76b808c8db3000c00282351a360a6a315caa305f62972140c51105021b643154edb8bf228c24ffca1505e627fa76cce3d01213b5e34486be9dab042469f87469da7124c768c03306f53b3e01581091a7e073a766c55101d20f6a765c7590d813b262a585729d8f155c6dd41f1807607c2762c34d0ba61d4a372c6e50df5382632681a71c113b0e0e181c1051915861f184148abb15842ae4ec18ba6180a72fc01f1b92397a75fc02b0391375e32e8dd69d7b18bc2094ebb8c62118275cc1b11b253ade0c883c89d6b016c759cd63039d3ac60a985e908613abe32c85c4816f02d405b801e8f3b1e746eecddd06c90c9e09d85d3064d185e22686169b0b06cc6c246178ca6142430b4ead8b3e0bb2755c1b108c1047e2c7811f05b53a9618b8ea49c4f0d241188e269d53159c1644ea784122f82752c65b06d93a8e5f1820b19353a865968c5f041a2f4a74fcd19003e0a7c1744e9d85460cc274dc58705f616c274cc2fb0232161c16d4e9796da09845f04e9596be09845e94cd19d2a33442d68cfe9d2b16a42d78cd29a0f2f946838c9e9b17174421c8d8a9d27178c748c5e708fd3a3e1bf8e8d873a11fa745c10f003d3a2604f80da9d0f149c06283ca9d0b2f545b08253185d3a0e1c58389044d175e19b82310bad3a061c58389045939fe19483631cfb1bcc37e4e7b89c2092273cc0a303a609e273bc1a71b06193436886fb06c939063a98e409ae3067c34a86ad1ae1030606081eb0521390e72180d29ceb00c40ef4e6b8a4e39aa739c5d10c05398e73181629ce3028c6d04e6f8252104a736cdc9052139ae06282909cd30e8c0a884329ccf0e6c7334da39b460352733c62d0c6210cc0cb83c89cb318bc3188e589ccb37fc0b24e638d5a1bda330c66108c139866ff86009cbf08e41474e5d869a1bc4340832702260a541744e5b827a10aa35cc6690d71395e0f0828d051618e472b467187820efc2498671073139660f082911caf06641754e55846e365e0628d969ca70df41e54e378bce08fc199435586aa38da6a2cd45003d037e0cb80de9ca30e041e34e4f8d520592726cd15071d05260a4844702f50586080816088530f5c2144e4b80aa0352724c36302ca391e35687029c8b322c12f8bda9c4b0ecc6454145827638920a1c143028a007a712c3411c49390e34986b09c831dcc29b4e3f8c5e18d430b4e3d8d1e1dba71dc231185d38e62cc863e9c6f178c198855d8aba18fa1b5c65f06d538d628a82829c6712dc718c6690d791ad631882908ce319c435a4e2f8bce0cca716c5dd088a185a715c13b06720592714c3470c8e0d8a713c13b1c4b174c1944e2389c2091a710c65d1aa1387e3238e1d86c6180c70dc7710df9114632984509c330e441df4e178ca611346eb4e1585160a44290824a9c271b443484e11847613a2707cd1905d538360eb82da81531dec05486629bb7143c6ed4e0b815638261b18ddd01a538162f18e049c0f02dc06f4e0582960aac19a4e038ef214da700c4cb0a8137fe357879a9bfb019406d4dfb8176037a2ebc1410bae0ca26fcc03b03e935c66b881649bef127c0fa4451835a114422f4df5829210ca6f9c13d087a37c62e8842c9bdf1be43cc4ded815a143c06a820d0a7137ae24482611a9637a66b084f89bcf027c06e4d51835a35426f2c1530bd210ca6f1c10102c537860d08ddf8c9a0d8a6eec6950e05376e05683be9b3f02ec6cf4dd98eea14e23bcc7050ef1375e0d8845e9bab0bf41ae4dd1827a17446d9c3d7085536be22183e49b471c7c3484d978a4e0a3a142c515050934a606a8d290a7136062e8842a9adb081c5f04d51889e117a6a2c0370072066a69cc18b0ea934a634b87789a2f00540334d0f86fa104a483c0ad01a923fe03f80da8f4b1804243860285530d5c15447a3890634a23d0c3591b2d1b6e01186da8f3f122c6a6479d833e343a3cbc3551ba1090e1ac82428f2b097c6d7479186a2368a3c7c3591b651e1e47f89068f030d2c6c04777832634e23aec36f0eb91d3e0158d448e9b122c6a84747836e35b214bc1bd052d07260db81c886cb0d2c1b2428386a20a0a11ac1bb046908ce0dd82328e0f069c68b437786de0dda1bdc36f06f50b6e1a782da83bf06e40ef428586a20a121cbc371072d0a061a88280839f06dc0e741cb836e072a0e8c1b703a10a6e0de829a86c30d2c1b0435f86960d7a1aec34b06b90f6e1b983da86f30dbc1bc442d88aa10b21dfc459077d10a622a84288d07) (ReplayFast.packedGroup 6 0x2174453463d8c7a138c126904d00ee066a832c1c320c706fc137400f801e0dea830c03503bd378e21f8de290bb217442f8341112d34466888144a0bf36fc23f4447888e37d282ec1d3044d217619d834710b9416e0d2819d10bd416608882c2a07703dc1f54feb853a40ec19848959fd61182422c895108a0c0417d8892912b229442a82f31129415e0c6845e9def3bdc02d4175821e05d245fc8c305ea22fa82ac29d0479414e174821705d9413603c904ca0a3192c1b04a77867229da827c0f10221359605d83c694d300946b24905920a0bd448c462b94d218aa0f3c1e71d3d4136271824c94e32a944c0834114e1412e0f382a8a093070c0df8272a08f09b406d50458142036a821c27506620932820c4e3049140fe03c819aa07b0a746c4903b832a0ba281cc0190221037e0c680dea057063c8154d119a223b0281bc11305d940d609e818aa067063c1744fd3854a3f4a818c18f08bd40be0c78410824b0ba4173812503e93f161978fc5066140b60a78248a057066406e5009887e4022814c4db0a15409e14e8330a04b07040e282e6a0473b142e983410f2618023a1c4571ba217443a18756893312642674fad8a463eb2810c2a506613a964ae8347145d28061798a00836706cc752501f80ca35ea789c30b1e254076188817e9e27078415082e693ff3c4c4ff501b83c21dda80cc4cd0b91405e1888352a02b1ed423f501385420ba208fc1d7023d40460938412a01f15ac3004ff988263fe4206500d80ee0922805c5d1027a402630090079bfe058a802c1d70449400e0808166a00306cc6c94e15853a1e2a049c0931c293ffe31886390b8100f601e83c69bcf06a46f34ffd853a0b227fdc44308b529a618082f314d13fe609183ea9fef0a746c48ff5832a0bb216cc11905b13fce22284329fe3124c77e4f75804a3dd2667c5fd0bf2333a7f7c5ef0ea53fb609482ea9fd7063c2094fe9831e11827f3c1a11d670d1c3c04e658e861bf238ac13d1cca39ca02cc02500623acc02c41698e2a0e620b3c167030205a27f2c3031231010e02181f6937b23744e882f313793f8e0a983349fc3011c0fa4093817a024a372c64b034a1b927efc67700b13f7601d803905d93f6e2e887529fb3106c69946e59d321b941b04fd785ea238a7eac66506f5024e03a828a811f006405240038126000c0474fd3828e0cc27e8c54b01ca0a6a25ac49509693f3e4ea834912813f3615783309f97042c7e4c01101213e860728fa09f8f26ac49c834713413f1603c82489e4f12247934f4f8aa23d3a3cec1a70f39397e7618e5e9f7316647dc4f5b80523d6a790c4811e41351e2438d469eaf00847ab4ed580563b527e1ce971935382e0d38e0a9e5b00a47964fc18056073a3a7c1b70e9d3c8e2408f229aaf12046ab4ef586a23bd26e8c43b1ba137560d18dd49f7f197c1b641e7824a079a6afc0251abd15862cc8560864f0d0419346178bbe185a714c1a11c5105260d681488487179c1214fbd831a065c06e4fbb9f763ef440e83390fa93ef619d83470f953eee409882d06821f32122ce1504893ee623e8127003e0e14209439f873e02fc1e34e6f8b4239ba7dbc499093618fa16cc58705b13ed611b8f709f67087c0ea4fb1835a1172020c0410335079e0f382ea9d4f083c7534d4181ca35027d7c1a1034e069441e4fad8a3e11fa733c4430736399c22f818d032210cc31b83c89f5713c432285369f5302b41e6850f07813e9e2ac85809f4b01d41254fa383620372715c1a11c553e862a582989f3f1cc41ed4f6588063b326a0c02b1a82073a7adc2611eb53cae2138f651e5534be072854b1a5e3bca388c7110d853e76254838e9e37039c78d4f9b9d96073a7ccc02b02113e5e3b484f29e0b08347824dab842e36aa7cac07504913e4e33f87129f231d6c2584e339c6607327c7c3bd1f093e361de87650e123c726afc4851abd3e2e270824a9f1313842854f87890a00a40e84f41884e3d027c2c035092e0de2335c66b1f071c6478e4f818a9615d21d3c07b09ce0e9a7bfce1b0bfd3df66e685749ef70ba417582a11ef307a423f4e35816638d26ecc64d0a1e069c1e683651bb21c027bbce1b0c013dd677b805e9ee703c41f34f718bd2054c1994f6f868e0d044854e1d8c8e174470e4f6d8a9e174c14d4f6b838206fc1124f698cae17227b3c5af040a12da772c4831dc91d3e130874e9ecb11b41ee4eeb80d613547754f6382163d8634f868a9ebf09740e8441f8b52107a7aec24908e607d27adc4811e463d6671881cc9eaf03340494f5580d6023278ec06b09aa0e5a6a6c4931e39351e6a681570f061a846a34f5389ae096c6ca4f51892612da11ec23d029e0cb27a7c0e905363d240e84f4d80560c7407282350d9a34ac37086bb0536119c0e84f4b884a0e627a4c0e10d753d1e7148f458d021bea7a1cde9039d39260d08e489e8303a42a883dc9e7f04c402d4f3d80220a6a79dc4d709f11e36382878c9e731d643b54f378c960d92505c34714153cd627582709e6711e42c04f3188d60a6278dc3f11e353cbe26b84f49d6b00c40ff8eb49a9b0fdc2a48d4c9e5b09840e64f2b80d6109c1cc4f298ec61b140e54f2783963c966b084f49e3b00cc78e4f2389263c8629984b49e3f01646d384b49e3b0ef41bc4f1b8266042236cc31d0db11cd639a839695db))) (q (ReplayFast.packedGroup 6 0x64441883c9155520c62ce85950b321d2c57c84550e5620c4746440988aa115c2048adb0e962b4256dc45708aa102454ccaf9132a1964567856b157d26562df845708aa2a646a88995068e2b6c35486fd1c512b6e22a8457125e06240c28de3157d10262df8af908b211540c481850e7a0df42048a8715561d2c3958abb021a196475781ad08b6248c1778989086e04041a390d88e97194c226845a8e7b116422a873d031e0644209805f0c720f2c5558ab9083a248a39ec10d08c218bc318865308264324395472f86fe148c1e5472b88b211541c98aaa882b066420a47299dd6352a2f2ce671569178632985e08727116422a83928bc3111482b8ff2888317842f2847e883f146c1e443d1803a04421cac49b0b3211fa1c9cab90ad62aea1bbcaf9072a14cc22c83d107261104394872b06ee107c386472b87522bf2220c53308b20f3c395874b07f21102394c4831f222bfa20fc729079d0f4657c83950a66120c22c85a9079e1cac393872d0e7e1d9c3b0841f096212ec1fc846903f613d4127838b03aa0f4456e872f15d50f4657c8483072a14cc22c83cf0e4e1d9c2d4872d0ec212c423484f5049e12ec0fd839303aa0ed41d48ae921e62b8a1cacaf7076e0ecc1d58af908b21cf41fc8ae516020e5438b870b0e4e0ddc1e88aff019a0e2c56e473d95f2116420f873b0e7a1994384872906ee0f445708395019a2bf41c58adaa1ff194c22d472f8a6611641e7872f0d8a3c1287ec46909e50e4e22c839321f70f3c87cc7270e2d43de32b90cca1eb005c088441f88ae107a7c8c49306ee16a43328f90a1e7116429990f3079d353e1318d4ea1e71cbc878c6c51a950e5622c84550729110622a85f708810e4e22c845509aa0e4a1bbc45908ae0dda1cac06b072943be078801ea1db1994769413f8cba116a036cd2b00da08d409f8662a1d7154414c50e988a642ca32ac65506a5439e1348e7a873313541cc50e58c620f2a6bfcd7f03a102f628e8547017a0a32731c13b1cc6051205ec0bd0495438e2aa85530c7d43860cf8349010a059286fc1a721bb0d141b150db898e14fa142c0b3050943660b190d78d521bf41ae50d58b26164423f46238c4617fa869c50108fd4346266831503a608b229bc50f079a14da06ac1a701a9433e0d380ad0c9a143c1e68d28a19b16542e050cb86fa343c864c19907953da62638f689a7b3d5469e8f1c9bbb069c02a80d59bba0352863c4c11af143162ee85d90c6a3fe41c18d7880bf1654209405d80be000402e50a58cb2116a851d0a3214a082c1028bc6a18703345b850c19d86007c6e4803b052142fe0d38362839f00ac0e790bd9a7e040a85dcf330a1542e62ab83e4a16f113c7d850b588e6142a704c3cd1c11428e62f90a317a542ce2848618a163067c1a480850e2905d60c88197013a05d405b50af86260d4a856c4bd1af139fe051817c9c0718b431a85c08de72d3463446d38c6e18b42a14181866e08c4326851103020a0c0c181871cfd060636986d10de61bec19481811bbd043632c8460820f1934701835e800b043400281068b6f11cc26e85b7099d24fe19d893ea15705640ae8bae9d3b01ec7838e9d003d29b64be8a6d06822a324e1c94113aa0d044e150a98676266a6a3c0271a8d05ce0b9904ea0b7068c82d4ff38bba3fca80bc655202d404e2cd90129e27166c78942d985f60b62796c4891e59429e32c8eaa9fa7178c7e94fed8b423fb27f0c4a51fc11586091856085030d4414050a5983207f45f050a38402303284ac2fd05fe24aa686c5ad0b5e3272685cd0b212a34341298b6e96b70ed413c4b559776326c6278d2f193d2d465aa826304b2097c5a84b559a122d5412a8b5a9a1309846844667806a199a850ca3914760ce44b2509da13a31ba84fcbdb19120804609509d97aa0804607476f8d1e1dbc27b47798ef241c2836d06d20e1426e14e89b8a0f741ec4e85099965a317c1038c0ca12f268446683011351425668582551a19424e64d8b3b041a2f8a3bcc7790a6942466ef906d8ef241b2781c06f1e0533f61f883fb19f92f161fe83f907de2f12503ca0f12b20ce450348cf84060b3c467508f84122c92846c2cb01de0b12845c2cb05ba0b226b1c02500ae358c0e850898916327a67fc48519fd128625081f4a10f080477e5085881610d202cc1ff00b1420e2998b3a9adb003402b4bff9ada2ce45ff8b1e9adb420c6b68bc6a10708340ff8c18a1032ce41058b1e97ff08341008b24964f15242ba4b2197fe2d1c5908201164d2ffe8408bff040e2f22840c1ff041a308a83fcc79077a31fa83dc9c70672252a83cc33920f1240617a89009ef70c547bd4de984c237a281dc563207534065ed826116cd30de83d8d01186e09445f1507d985e096c6384d0384ae340c61b507b985e31c412a8bd493ff27fc47350798276392283bc1bf003d419e17d8a589faf27fc7eb88ee917f22fc83350758dea1b5471a48bf860222fa839c2311c6941c63268364a0df2db42d58b70a0db193429b40ef81de04420b0c19d02c141ae1dc80d88a6b193429a4f7b8afe1712310c62106513de618590251ef504a6185902502523fb48098f78a05b26e48168d88a00f174c09d9006a0d3174409e843d0855401e8038602a0cf25bc17988c8950308dc138497995020cec1a389789503267419c8a80a09b) (q (ReplayFast.packedGroup 6 0x44a489146018b7e1fec402911f1016159c32689b90ff2174c892860122531e6c893c7051c51449621f87fea24710f48795121838a070c86d511f837e070c2848270a23b06fc0e184eb014609da88dc1c5188d3bbe0e08c0e9d8306fc0e18ec095f3191457c49b982a63bba30ec1c5038626e2303c6070c3a181288cc331065a13947ca511787e22f7288ac495090a080425b4bb79ca62eda889c2011da93dde2c984a69b8f191c7bb835e8c4b18946e34eef838a070c2f483348caf195c7774e138a0e09c2575c26704592ba65758ae88e0f1c1c7098790a22318dc30a510f83a6088a886c5972033196480c4f47869604f47a3510b8b2e0baa884c6350c29441e1809105834a41c2696cd2d1ea1440e6168bd304aa31827a4c50f1e9144061a38e089a37154468d4d0b8492342a87bc1a1027a058a879c5d10c8e1802193ce7d064d3fa6207862f1fd143ae2cb82e6a0c31b1c8304d1b81d20c7414d8d1b1ad5436e0a3832c9c370a7417382e50c6a386a86cc6350c5a1712830c49720c1434e31a8612a1970ef46754ec1814209ba32dc65b06a5392e0d18e4a9a53192405683cd0a1e12bc6944af989e23b020d5c1ab15f1432633b805aa15f08dc13a50a9853a0b12848c65721b5146e28d83c4a11f0a7455a45eb898e43da217c42f0bd5421626d84dd0c7d415e2ab82c8a07f140c23f50358a4a11fc270828ea05f0aec1374ab78c9e172253fc61b156d29c64638999083a263a4bbca71205e25dc1a38a7ea05f0ce4854502188ba116c7fcc1910c620a3a7f2c6591aa13f6e31c86310b9115e62bc847e80ef138403b4f7f88f23dfa7ebcfa705850f8e0e9806682470e0c09183e29e7b084c0ea43e388220f8c23f4bf397de16a45f94097812e40e2489c27900ea09c2123c5bf122508d618e8f3d046901de7c5824700ee0a427cdc15716f53e468538066883f02e414840bb8176107a311c54b0c45340e6818d988f2b1e545f1825d16dd3dfe11d87a09ecf12547b34f0d826a3c32774c0311dd12ade55b8dca9dd3080c7744f5f83ee369401f828e9e233c4436143bf815a06841a5845920e237643819035077d055605684590dfe1c0c3528695031604dc0aa80d0877f1c043ba87030e461a5432681a70a6e143c0568481077e034c26a8085010213e469183988d93096427c86c91ad51c5621e87149c331c0c39183cd0a1e02b470c80ad079a1c0c38086950eea034c29b807f09d60eea7a4c3cd21213a362458f5e9acb0eb46b24e618c5624d272dc34f02321a0a729c3fb07f22ef270dc19506613826323813d087a39226d1c0ad1c1136760568da31f51361e2cd82a105d9350e32d90ae9a2717e46344d0f8bc640822c2c5851fb52c0685a84ce95ff0df46b24afd80ca411257cc31106cd2bde03b903e95d707f40ff8b2c95d3423c6064ae78afe171a572c5970b911ca6244872895c703a48754ae181d23d248754add890a072a4ffc4c308fd26264c489fe95b70bfc7f24ad1926a0bf45514729805209843944acf959e105c20e8930959f2b0c20d892c957711cc2674ab988ee133a55bcd431a292ad62cb82e895330a7c1724091804e055c048499589123c94796498986b63f5a491d0d30c251cf617881d9181918968558b4f02b62d82311c495059e081425b875b0d8e03840ef800d0531187e13481d487bb3d8408443c389163e6c59341078c8e13c43118106874b15241ee4393890a08346af8e311ea10dde21d8e5a82eb05d46ce418586ee06142218189925e117422d818d0cb23b7c39e418586ee0e4c312845908aa06240c2861f07862aac2df8a870ace11342278abb13120e9449143c388b20e4c22a85bf150e0ddc2b38625030a187c7d8845b1246262432c865d0ca62ae455b8abb06020d1c1e1492f8ca6111422d482f8cb23fea39ec4310c5a116a0a8c1510e7916c615b83308727399c1c943c38b623dfc82843938726194c41785a3078616041bb45b186ee159c31481850c3e14cc2d8482f872620bc22a84570cb22b3a417cab3072510560d8845c87870e4c32c83c3082a115c22a8acf125e115c22a841d157d10561c983770aae18c4317837d08290f0e1bb8557072618c4316839b07850d8e70d836287870f141e183c8882b10541e5478d9d7e00ac0728d868e57054c2f4833087270e4c22a845708b6399c4ca844d15a10e961a383a487270e4c2f2c19108c116c61b2878d0b61102623e8580874b10fc7308de287270ddc1c98e53074a155c1be8408874b18e41be8ff88727344c31b8393032a0e6c84283c6872718e4687437787263fec2f2839306ee2be422c862f0c5a2b7455a8fb108ba06340c78433086236fc20983df070a1cac1d2838907a22a62395c82f0e552ad62218392956718c431790ca8bcb0e4c22c84570bca2ad432c8e6715652ad67fd83928bcb0e4c57c845908ae2b6c570856b0bca116c23084450322344c55a45e595f22b842b5839308b2115c32985e495c3116422b8aa915bb399c1c94adb872618c47fd4a9987fa2b9a39ec14d003d1cae1d0847e874b0f841ef847f074a007a1e1c197078610d2204c40f081a066431c83ca8727115422b874b07262a6456843938e96102457c872b0e7a20c41be8392906304342ca902e8e5720c42048411031e0434206874b15f20df4395483188b21154317863908c2) (ReplayFast.packedGroup 6 0xd2440190db0f9906d604e85bf038a070c41681b5066e0d0c40e90db0fa906d604e8601038606d43f08eef03b220447098e3b103906d60da83150bfd06d60e281c30c0202740da8231103a0cb40a3801d037e41620dac5bf105a07140e081c3180e30ec61e82cf102209fc41d83010f7504de37d86d10e060d4405581a70f220b5c0c540af8c8e42fc71487a8813b16fc0e281c3013a0b543f980af0e7a0d1c19681470f8502be13e82d50fe602740fe847d08f611dc80a830b0fca181488d83150fde0bbc32387a703f618040df81b5038206943c086ff0e021e243ba80af0dca089c0ee84a91d36132c2a5848b0fda072c28885350d7613b435b40af80960bbc0d287810e061a5437f86a50c0a446c18a87ef0f4e07ec30081c5037e06d43f281190dca04dc0ed841d01f6039475f802b05921aec36180650ace038433186a10f5a3db4057810b01a242ac6e3427d813a0b543f9864703fa18041a881c503823dac25487b5034a09f487584c90fca1fb4179851120e2314c3bc8c0d15de311437d85f305a61d4a13ec1c5037e09f2302c1bf17a917fe3dd883b083a20d213bc1c5037e059c3668606813b07f42df882d0fd209dc04e88131372448441187cd0bfe0c543dc8829033a190c38a45ff8b7e20b4832809d102626e441185ff22421f340e281c3065e17340df827109d601fc0e281bf05860b1407d856702ce37fc30245ff887a028c3e6427f838a07042ff409d813a09fa2ffc30f21d509fe0e281c10b7e20340df830b21d609f620482c4813b027418a84cd1ed502762df88290b7e41943dc827d034606743d9809d0f9909f62df90650fbe04642df882d0c0202ac13e87b70c020d443e6813b0316061457d427d8c86174c0df81c304e213ac3cc85ff0ad6208213bc5bf0fd241942df87df0b7e20b436c81bf038609c483281c513720cbc19691210762208c31b81970f9a141c1dc843d079220943ff8c8683fb16fc0fe82d50fd107f63708ec104fe09dc2df847d037e11ec0e084770fe61f9c39e8647181e2bc45ea81fd06be1c0c37d827d034a4052370c27f04ee16fc16a87f30fce1eb439e8647034e42fc578870485ab06fc0e18271076e419213fc2770c020d440e281c103861f843eb87db0dc2191c76087ab181e2bc46178c470156069c3fc827f06461c0c37d818b1d8a044c16a858305da1f6239ec8050fd11c1638186fb04fb18041a881c50382070c6078c2f188e076413f827d06461f94762818b0b0640da370c7e106761f6a36cc7b71f751b3607d8ea88aa310fc40b42778b7e07140e189b9065e0cb470985cd0c5a04e40c6814704ee20b43f08811106e1f5417881a10aa21b345e4842c8d9b1d2438290711b2620e22a8c2770fc2384c408831b0c0207642df882d038a06fc0e081c30e7a1b346074277838a070c1968147031a0cbc3168e13063616fc30081bf038209dc3df87c903b21b643e687dd0aa21cf4366cbc7180a302c6b584d900de3d343668d2b174a1b8435d82bf0e9a30722a8c60103b207043f58551075e117a2a8c9b9063611f40e2801d037e07040e18c291796302460f848909ae15441f58c268fd70ec460847dd838a070c19681470db2418c3e1474d9a4e1d3236cc6010b7e07140e1832d028e09dc3df8e130f9207644dc81bf068e1fa4411843d0db209bc0e087dd0772305a3efc0a10f651f760e083b518551b662df83470fd2070c0df8f348aa3154436c8f4e8f9320341a387c88f7f1f741a387be84ef16fc30082770fd607643ef87d684ef07140e1832d028e0cbc2e68e13137206fc40687e5101e1f240d0843d04ed1f7e0e281c3065a051c4dc87dd0fbe1efc32381a10e2909de70482771c3d1fae0e087eb184a35fc1d98c209aff07140e1832d031a0cbc3168bc9886e117a3f5c1c1037e16fc18d89b9038a070c19785cd065a051c6038bc91e6a1fa43eb87eb0f860bc421e81a11c12371c70e8029091635fc7a94e13838a07040e1832f065a18d47fa4d39837e070c61b427789d601fc13b47b18f9602143d8436d814a1f1a192c63103220db2168c32505a20b4c69c4ddd8c8e437a405c0ad01a9201619d87e690071fa4416833f10251ffe1e6881e8ff7069c7a447f9867642fa3fbc2fd1bb918063008ec30382070c14587e383223aea3d7c1311da918063d786010fc606fc0e187c7076e30da3e3c1bf03863a123d7c6010fc616fc3fd8337068a1fe430e880a8c0306fc0e18e130c011c560df81c304e209bc275807f0e29180630087af0fee43a43e347f78f5e18743fc86010b7e1fec402864d038a06fc0d0813b06720b2416280fb05de0d8438186ad0ffd17762ee86148f5f202c2df87fb0f5e1f1c1a381a10c0207140df87f71d661c0c35682c901f644743fc89b9100610f487b511d8b7e1fec1a381a102761ffe0af807f20c91fde30081c5037e1fda3d7c601038a06fc3d787f785de0b123d7c7af10151ede05190648f5f44843fc85d30b7e1fec19d88050c9a44743db87ff034a1e0437e87710c0610e4401879b81460522300c5bf0ff6447c4058601068e0cec3e391210ff11806402911f1016159c2df87fb0c9a06fc0e186010f8e44843fc911d0ba617fc3cd87050fee1e040d387af013a09ba3fbc5bf0ff607140e082ef0f6e102417990eb0fed180688f880b0ace16fc3fd86011006)))) (q (q (ReplayFast.packedGroup 6 0x1e545ea8b6104c231c2604c4892111301e2da82e897fb110c1d34bf59f72048c2b04bcb8bce178c3024bc99f6e35ca5a8c0611c0d1f4e27887d2963f18e431885c4926335bc498439589d20e52581c63516052c1686a85c0960713a42da4afb8bd23f8a2c9c59303f12be668b8e7a899318b42644af5890a073a578c5b50c7d2bbe01f81f690d720fc179886a95d30bcc4e04a99a02607da531cbed17d20ef45f549b989ba24c62f1847e8b3b38e42ce847e904b2094553490d8b522e1a482ce87074d16ee549892905e629922dac59f0b3611fa0a8c44102a210ca146c5b50b7618fa03bc077051923061a4891c8a43006c6bc8822849714842928fd3049520de41b85af0b5a33e245fcf7d0215225e7cb875e907743542e1483986ce0d4c35ac1910d6920de66285a9198120d644b833f114d188e2d58622905b208c31a8ab680e701cc0524829803619448568612904b298417d891c85c718cc2ae82e3210a11fa411c57f1043193c309479980361e620bcc197032205e240fc6350c5a170a40ec81d068a0d0c4c9481d952e0d244bf481b9f9e0d0c1a2894e903338c425c42ab855611fa40bd0d51af912fe00d84be902b2fdc1de8bf490270c2c77848118062125478f43558a760d5225fce9306650d5600d84bf0a7a0d5423f480f8bee17f4639403d806e00f2406cd01191520160a8843090072f6c5b3825d18d11ffe31786390a851fe601386a10d1a3f2a3f9c0e71e36100c7cf86988c5718ac4828e608fdf2a2c1798a628fdb351c64247eb89163f023f4ce9518c11d467758f2c88cb0e5c23281cc892f09843a843a586de0dcc63b41b998aa303463081b9092e0e923f3c7e704f2342a1d2cc63074a31723f3c279131105a626a81688f27145c3c947e58fb6410a001c0271ec6000a3f0c6e112611b2626b86c88fbf110421947b389aa0dc424385491ab635521d2cc57074a316a39ec0e702b2009c39e869902151d4603587b2874b121c26a8371084e15243a884710e3219b41d243dd804e0f747aa47dd877a34f205bc0dd1f7a03e405b47db855e09e20a7c14f1acd1f6633484b88faf117422d818f1d791f567b8903a8fa704f43228349087a39cc6f78d808c8710fc32146238906188a3e8c3150b8d1f3e5f28c9d041a2cf20f3c30b03cd1f362ca85c88f9712240e547c99d4e4202321c643201d1f1e86a85c48f7f196486647bb88ea156c17690531bf11ee62738de48f6f11a41cb47b59dae3e1a3d9cd4b0f6300a476b47ad9f1e0ef47c1870c8f57091c496833b12191ea60128efc8f4f009475a47999a1e11fa3c9c4fd0a851d367c9873a83ff009401881ff00b51cf638487311e550f0e012820907851c3e201873b0e1e3b3239dc4031a650dae176836b06310e961cc801107491c562458f808e0b00ac84346f5869602b46ee81a71e891b962b2847e884300cc210451f8c7218c4291851f0d9a1712370cf6f11820cec46146d983c23c4c09085251cd91b3e27f90d48d9b15ec23f4421880604c407384210e7619943988efe8d6f152c24385f909ae15d43bd8d2b01c208d2352c21d03a918a63ad8f508c0f1e9478e8d231aa904de31481368a8b16542e24231887a1512022c23120ea389a020c04500811816260847e8bff10f485845f382a617a48134177828605da273c07b09ce09222ebc0c3003d154611f847e8a8b04f46c08e651fcd1276000800d021111de23b849f093a012400f4095812a036225dc49f038216e469d90e309ca11fa25cc4bb08c612e229ac0231e7d132631b854488f7069c1b2442d8c8e1fe21b6c3472245076e23e81da836b11f40da42d7861a423a16ac0291d190b4e0d390708243048454c42a9830a2bd213fc185160509f60c28b0484ef09ec3008dc884cb0f346f642538682401a128c43d201507f61ad88be83bb06746f141db8b36412a0dac59b055106061fe8cfc82832ba45e38bd304062c7a05dcb5704a22d4a057c05501a1006e3a5801a813b194c716401b8036027412781db01760db405d80af086e07f40da809d0c02375c0a082310aa21f2a0a0c47b013a093c28580bb03fa076c0da85bf0386310c278881b0fa620940a28e7d1c5102ee04e824f08f609f4710850a815f02bc0ed844f18d902be0fe81db013a18040e180af1c761f2a057c0af03fa076c0da809d0b7e180405d8813046204ec71386f70dea1bc435686d50f26438457c87b3104a367c71a881e8177076c0da809d0c0206fc0e18e290df61bf436886f10d9e389c05d814116a209541da8bfc8283027430081b51c521bec36886fd0d9e1bc471380bb0ee21c0c356814103b606d404e81bf17fa094c13b40bb815e07f40ed809d049e180423d81c3188238d440a80bb188609942858d9f0f6102ee0fe81b5013a093c0df801b038613c45a8881b014a0ebc05d40af83fa076c0da809d0b7e18040df81c3015e0b4c2df809d036a076c0fe80af0c02070c13f8813046231040a0c1dd077209f2057c6010f9a1f443e585d10462175c0a081810dee1bd437887d30df21b5437d842d1c6a02bc1c880bb0f9d0b4e41188190c8e08c4688907904c22f3a13fc13d03b606d404e81bf0386191c0d08e491a1238720fec1dd03fa09f669c809c83fb07140e1832d031a0cbc31683b908bd07760ed87c70139076e0da809d049e16fc0e281c3068a) (q (ReplayFast.packedGroup 6 0x55c3fc848705b9289e299865912ee08fc5824a11890228423f6cb6f18e22eec0ab87ec94231fe416e4a0998de319c5a684d50cc11fb664d8b6f193e2eec62787f909060b723ddc0c104f21362330c48109ea1dac3b387590cd2198424a84b089b302dc18985a30182366432c90a7003636dc1c5838d03aa3e4416f845b1fca00ec60884d905660afc78b83a9074e1ca43da8533176a32141f88e7c89b3075460885a31c061704411859102220fa41d38a2309b231a45b38bb50fda323226ccc1f0a66284426c88ec8f6b23b451384d9883228821d3cc9b17762f8c3828c1a85bf165402f90112056345a16ec7831d9103761d38f06816f030405b87db04f20aec2df8279057a09d4127838d0036366418c82cd16aa037416e8c9d177231bc6268b6d02ae0ff47d087f90dc50b763a590b714be24fc4bb8533095e2ed464683fd14f503761c583191cde08dc11f87bb1b9102de06081d5182202dc15885bf071a075418c874b216e36e481c80c700c23ef48158eab082a3e8c317862d075202e417682dd0f6a2394503841d141102de00d85bf063203743a582b31dbe16042cd8fdd00ce40ac0d880b681bb075416480c118220e2c1c68d991cde422c14e82df053e0a841f48a2309b2351c03081b101b9351e68b8067006e0912511cc9d177231bc64d8b6d1a8e323a26cc1d51cc20ea426c8daf1442268c2578a229b5f2e941008e49083a23321d3c72b074d1eee81581b1082a02dc3dd8dae8e532f846448b6d0e5231fa74ac533176a32341fe8e7c99fb11d426748d191a20cec4704ae999fa2ba452d82f7048d3a4e4e689e7068e2512688c01b00ce344423f47b598ce31bc5ea8b6100d61ed2746cc7307f231b260ad11717412e965d283f118293a164ba8993067625fa729c65916092ede7298bb707fa326273ecc1318ea31243878c849c93125410087051dfa00a45a740c18182302e32c8e488cc32e9460e8ef3181506be0d786609a1b343462f85a918c539ee7eb82ca9ab7160476f8d5a9ce73eb41e54e6d8a4a0a42060c5bf0181398e18089f484a70674080843f04a530ae14e83310c6a30aa730c17d0c4a25744af84af127107c60f880b91f45030661080c0816b3aac7d1862f016a378a0f6c1ed08fd03061c580c11cc21e1c1d583b31b6e42dc3eb845d08b636e40c6862d08660f9c62d8b5f18ae317439e8bac9cc3019c01d8d171ade18bc724c3b308b538ee2da8d6e81830304610c1b107661172060c3190036345c6db874b216e0e2c1d98e6f00ce204422d8111007600dc31786310522361c6158dc70b023c5431280c10176256c4ac841712bd2be684f84af115e0f345574a5f9842311a060cd1703aa0c6457c8f8b053a0b2452f80670c720302716c18d2085297e52f8e2c9b33366471cc3b3027d38b668b80671ade0ac47ee47a9841a1ea237ac4590de91b6618586d89bdb06846f64e13803640d23ddc5630f75025605a80949c133b0c73641298b4204a23d0c01b0f4134f62f18d3c9c0f099c27d4dff84d23e226edc3cd1bb537e6031801b003d37be00d847e82ab068c0aa43bf879a0efa6f6c4551e8d041e1a2810680db06ec036499584c226522dbc3411cc5136e26d85b69bc7409474f4dd78a0e36626e4c01b063216d46e3c3191a2e006c6da881105d5367e18188a4945328c450a4a11945228425e6cba1177609845a749a19342425a5e3c0751e12007c155c14b055513665eb8bd9178e2f6c26c8bcc9b330e342a04d7f87ce1592693c5591a4d346617490251a31301e60381c105c935f64f289cd0602235a6b9c1ed0a8d35be8128e0e9ab7166420645798af21712155c01b05560cca4e4c2fd0dc2272269ec2a5065d33f667e88d69a5f3d5471e8d5495d30bf4178890285f3260c17c896a9283303c1028c6e927f250449f49d593aa24724e4c2fd1a5e243a4e1cae911c125064e183470672272249fc94f127e250269cc2a306590aae11f82ab0661049e09384109a6301e41264123803a048a697c339185116762ce863e91cb23944734d278aae03e2691c5190a2e18e41768d87038a11fa06ed02b01ba0bb405a81c5053e007a685cd0b11cd34266848a2291c70bf417888e294070d045014a3192be0d1c5184a0b8672282a472c8f106762392514c95b068e28a2688c03b1eed342e478834711750d7e325835e9a1323bc080895e872b18d41ca47b580521ed24d0c9a1142a0bf447749a185fe0c0c473499f93422334179899e9a0707cc251c63309450b7616e8f5d0669081e24182068287006c0a1817a87070e0c1c281508e7b0fd439e4d01832a01f468c4a61853a0cb24eac9d505ee298267ec9cd05e626ea63bcd31022107660ec82848f931f247504c43a1c61602613c8b911c2234c88088da930b253449e82f512810166242805885d70bac15782ec9023346418c4207840e204239ac4750b01136626c806f077a1cd47c7497b97b631a412f8c8a92e3309c4bd8971067e26121e9c3bd1e3a43e41e94c41985a318412c8c52987b2d7c630826318a530ee681907d1b3130be5ea8c6f041a2cba615c29d05d925ee19b834512f530a637088ca984f0d0c1a4833d14e930965b68257186930866398d2f175d307e5ea8c0f18de2ebc382c4950e091576871855d059102ee74280bb04ba095c5e64c1798a62d7c12e8bd29823) (ReplayFast.packedGroup 6 0x7423bbc9df133e235a370cd7d212a091c1818a94874f0e9c17e8d9e874f212417f8854808739bc02142738dc230a448e8339121d05064bc89c280c30184605827302fe26840a082e303aa1f24030827310ce31641db8d908283018471c83a680c309cc03081d50f92050432c87cd134a233420c89a285c7019c06d414180c207543e4827302fe26843bb40b7998e16a46654061828204340c8818f0b7e131c85390a51fca0e240ea8273076a0ea461382e300c202dc55a80ef15ca23344748841079a3052171cc61165a316462a8bd316be315c6c880250fb9050613981d507120b8c6d881411352133c3a58735134626ac2b5841d193e2cf460e8be507a712243d342e38b7e09cc294813f1342318462c8c55076a0ea45af8d9107a6315a139c2e3181629f20f6c9d504e607b2572caf91b1d29f617190a503aa0ed460847778a82317c6308c590a6614f64fa88dd083a278a29dc41b13190d5e0428b6085c70b8c06d806705c742dc3a5817f05c629f440d8c6f165e314c2d7813511bd0b8e615817f06ae006c580853d0a76118422d819107722b940ea80bb182e13f43c390391886092416287771ae60b8a572cae518562c0429e853b02fe0d5c6214c2b83aa30dc27d8c10984f0e241e34af183862bc260fc0c31bed30565ed8b3504123162149c5330971031629380c505252ff641f8877060221ba5d2cd9118b12e2624f8f5e96ab0d1419b890e960b16d41734b0383aa304257cc13502662c62578c4e50d992bb60928da495d3006c3024ae583aa0b2a56dc4f1126d2b4e30284e589c6139469d4a7b9cde29ea172c2e5071d2b4602a81a31a5115de1c18dba8087010c20945718aee119c2b84a7f89e219142ff490d921a2e2253ec1d50f9129ee68a804300bd29de05c900c94e33eb41e24241865e0cc41208d66944f24fc4bb8a27095e270e4e18a7306822a9a537d0551ace0cb2536c57f1c06208a52fc4790a15288e5118e85152e0d0453747e1941225e45118417083a1f82513c93f12ee12bc4bc4a239d0a0d1c19c8a7c915322a4426841b115d284620c8ad29413282450884170836091a508c91b08322a52504ca9d122a107454749fd883a23624e4c34714ed207640e8a25141e0d1c4ac49c392f2260a4d3c63108b500de1c68036928314cc64b40398a662eea01bc037007224261da90a491cf31a46468c4918621adc6454431861a442a172ca7f1fc100e601b803900cf0ed420a40398b7e24244a08dd7006e019c01d80391a2e0e2c47383ad076e0ed401e8db905ca1e1c5d68c5318ba31840ad83fb0bfa116c329899285cb0eb400d807f1cde0b946b789bf0c7210c47038b02921300dc033803b007236dc00d838b00fe0c647378d871282375c47383ad076e0ed401e8db907d210c46e38e070c722c0a218cd871cde117422d8653031a18b42c08c2b08622edc4848c2713be267e20d89e4921342744bb8e8515f224245dc48e791ce250601b8d17216e02921abc35715d924260ad8c9491cf028c01b48e38cb22b923f6d0850c12142a394c4851c650c961e3832507891c4688a84851eb118f61e383c51d0e06440cc863c874f1d2c58042f78c9e20ea16fc64f0c290b761ab8af084e70bf4178890884771c4469941ed9386275206ec23b03d903062cb8de2816f0bdc4cf4061942623b417e89a6806f02dc030865b00c2429c05b838b071a01842e3857b0afe3f6c0608d990036345c6db80671a220b7c8608039007600dc78b910b079609cc0ea82c1056e09d406e823f1fca0b745748ba5074e250410289c914da41fc64443a7927e1bcc4de42dd98c2316462f87ed18a509ce033803b0072442c1c5838d0b8e36dc00d82df1e2e168c85188e315d219647f2845b1b720ea41d38c150e522e92030c061016e05fa05ac0b511ba398c4e840b595b62b42030c0b5018e0e2c1c680b7018201843c38c6116be316462f8c550a660f4c62b81f18752105205ac067007202d46da8db707160e3405b80c103e21e1c73782e5202642dc3a583e9056a0adc14e8d0d144609cc6be893f07c509ce4a08979152a08145d241f19b32030405b838d18c22d7c62c8c5f0a6642dc6dc8bad18a6055c53840b584e60e2c1c680b7018201840f887872146238a030c061016e02d2139c38b071a02dc0608d171b6e019c01c803b006e428c47187871cde35bc1729013216e1d2c31783e91afa0b7431c8fa71b72116c5088c15174a09cc1e58d0d17fa1ca6724872891c731845af8c5918be31547ad8bd28fcb1b3458f47bb99fa1602330cc6118b213662998c5e85ef238c4fe82f711cd0b7660889a0816f0e3405b90a705b90f8e63983fd175d0b7606087bb057a0aec16e8a11016e136482485a3049e1f6c1c582df1c06208c7ff82750626366468b8db707c636d48608037079603741dd87e5141219845dc83fd193928265da83fd191919866db85a30a662824330897709a21cac68890d51afd1f9615d87db049e112c1f38a230fca134474a86608fcb09d43f281471a61284664f83fd17750b7605b90a705b91fb6299897685bb02dc2d184d9049e03043ed87bb057a0aec3f68a110716380c4118fff0626366468b8db707c636d4860803707963f9416e4a1198d22d9c6448bb5191a31240ab8a1085bb09d406e85a3049e1fb48248a09144e2db45dc8c9d189a))) (q (ReplayFast.packedGroup 6 0x12fe0e18bc6886b070c74e43958c720e52125c24b20810d5e1f887f285ff18742a842ed8036248a05dc2a5048101f61db85bf054e0ecc53e807d03aa0eac01b806109d60c6422d90b70e961174317862d216a297c5808f89031a063c0c883331c260e3c05d83c90bba3f845db80ef05d90a9e1db85bf216e0a9c134812321190a9e281850900fa00dc00d826f075642dc15382bb056a04442da80ed065a16fc3c38ba50942314a153d0b707560ecc28485bf02460b1c22d845d0c5a0634199843320762edc3128e8504d507f653883c7054e02fa03ec5bf05fe10d41d98a7d07560edc85b84eb0036116c3a5845d0c5e42d46ff818d032212fc1e4807d03ce0d5c0fe8bb70576413c485863a886b074c17f435789d6006c22d874b08ba190485a8dff0a1606340c884bf09be288c1e487df18da17fc4d542ff876613ac1db83ab06ae4234188830b024629f43a5845d0a163e240c681911c5e02ec21a83c90bba333417f8e8c86af0ecc7d842ff92e20bfa0fec1fd1312211441283568fab2614511463b931217745038c5c85ff0bfc250417b835a113c051817a85ff25dc1e682fe8bff17fc511863a8bff288c2ee88ab0bfe1f52631c30120cd3116422862b079a1fbc4934c2b870230aa616c3531ff20d9a0aecc6916ce057464348d191a231a25fec6311d6d23465b38257186116d62da88d094fb29f48144a0798c60fcc62d48d191a20ba23fdc4e1205a388a2eec8831432283c5108a070ff5111632984450bb90a26144900c94df11d42cd812493fb316c6298c2d18ae346c62244418c5e11024d3cdcd0ae1157601b87c885bb157472b8e590c6a18e427082dc9133033425047e18b6a3de239ec62f2061157672b81e10472383a291c52313da106446f4523882e27f2250d04d10ba226419c8864886b413c21a82c885d70ce44c7429f86fe148c1e2412387664294091426b96c22ebc6338c6d0e7a31aa091c5030036048c18c85b5076609ac73f8509076e0eac275829f04d20abc1758db10c4a0c9c0f784a1134d07be69e8a6f03de11fa250ca27144632545dc83ff19390c9e30d8fe109410a7e18c801b1ffa422c16482a1053e15743128327071239bc3f089a798e62ebc63683ff0fa90c9e01b832717fe253c49f894d0ad631ca2aec0bf07d73eb41e44387991a17ec643412383a6048a0a8c9a70789048e0918e8307660edc1358e7f0c4a2edc3eb853a8247085c10c838f04220ecc252801b0756011c0a8903f0a060edc135826f070e18bc318812308b90e1e3198bfd0ab9048e0c7819107920e1c09183eb0821333e5da8c8d166a2f6c609848b02621e9a3d0c131161515867f4840c8ab72cdc0668b6a894f34945b6417b82f609ba135d0b704d6129c1d9811101de03ac85284cf1b622802135c4a70756140c2ad8fe50766129c1db83ab0a06156c01b801b205e0c6415885b51a0a0bb41c78fe1008e09aa2adc01b0222413c07780eb1ca600dc00d83190b6a0b9417644a7862a0ac425382190766006c262838907560edc284903f0ab61b9485b811101da158468787e08dcb3a342afcc65181e31ac3878c468ab7413c2ad855f1a0a104c6fa8f72894f0ac41d9801b0f420e2c10b8503216e413c22d862f0c5a18c425386e4999b323464383f31909324e59e8c83a1863232628cc51192630e468d8c828d6b116c35a845c8f430e3c15d82270766006c3d084a5008e0eac1db903f0c3609bc6e5826b0b322f22110c221006d332e1558f14987f0c5401b4c2b817e0f2a5e4d039209e049a032c065006d1e86409905c84ef1e8470282768a7714ec4624a11883a284231ec417109d1836783863c8c132f2c19842eb84d22344175428b8c1218345e4427784ee0a2a614c1ad089e39c260ec2b10e552aae227817c82f705ec6d08d3084d709ac1438aaa982f16a42b74aab955605f25fec287102505b60b690f49557043c72f481390263f82250c3c7078a030c25048ab955622ac54887fb15892f3e5ed8c89041a2cd25aacbdf192a083459b4477865a065423b45d78a221d5205fc0bf0bad2c86765857094fb18c48884a678b5215c252dc631094d287e317910894033ab418c417180d202420b6c17102da066a217c60b0abe10ba4e2c48b1dc20742464c91b126e0d1c464498584e610740a0496f803635e430a47d5931e25fc43087fb130d18ee54b8ac915621fec458435f879a2a32193c2b1052a0bbc18c863b053a27344f38e93128a27944e2832706bd18ee7fe908b14462c8229dc53b132116765fb8f03179d110631a86390c761672062ce871a2a031221ac7d51db90fae81d905707d50bfe50f8a0d0676281217cc44108690bc64c282f905fe0bc44b749df89ae135461f49d59af2184a4e1cb6118d2033459742238446018223bc23d065a065c23b49a189aa37aa460c8c11342230a460c343118126ae43088ab087a22c21d3c3a717f926a653382f31529269617d830114b523c64788a01142d21f643e88409347333c66985fb199926861a288ca90db21e4437833b10d921f643e888090d721ac437499f98e631c44bcc5f718d925ae6078203165d242e5af8c2d04ae314a0fec1fd12d6230c17d898291a30664680482586920d0c41248879102221c1808840906b20d41a288a7066e226219fcb55123a0cfc485486791a2234a3eec4891e4a) (q (ReplayFast.packedGroup 6 0x29ba286c50d10590f2e1e58a6c8a0f141c0ea400d801a01340e745eb87f6056c00245518aa236aa11cc30d156903760df8239036a03722f2cfb30a8115f605e90e68abb036c02c4547804603347ab868b0d0e1a7c33c8d6d020514fe69f80048a33086c171451783a600da286c01b0c9e130c4ea447b8c5e434a217c05904f10f2e00d90c710450df60d380d086b3074c3c34355844a00da18bc0291dc6151a152c029004a2c2a151c1fb0ab90a360c380c902c909de5f985af0b5a300a0fbc1f71cd5090611680608327334c1be4093827a36ca03bc01b012601dc31886370a4a064c2be81e387661852049c01b06b2075413b81e30c6218dc2928193051215f415286151b12024c120819502da0b1a0f1c27703aa3824151827709c238240a58d891bfe005c00d824106aa132205dc1e303ca02ec23f41938a3a40a2029c053117503562a580e5117d01b601b806080a70c5c2df819312ba1f0c286895f01aa19642ca805306b218fc86289610c8a429c42d837d12ae0f3405689550fee24e418a901880a7064c4ae850d12be429c42d80d506fa255c1e6850f015a11640d185950f8a25441a885bf12aa19343fb893920320bbc187847b1cee202c6ec906d12a61c0c02680530902135c08c872303163ea40368628832714344af87c301aa165432c8f69098e364c2f5813f0a7e20c40c78193051a10bc6df89b886fb0df455985e50795143620e895881ab256445d841d0c721f0c4af80d50a2e1464366865681ab257c4ae8d111176035418bcd0112b50356200895f1176429c42d8d0512ae02b44ae83cd034618e44c282ef0a1a332c65e8939062e255432682d320da035438184810e460f046968ed2997b02b41e682ef1c961a4c38091051979332e68289570c72261417790a710b625746ec8cca9a2334444ab8d0599a63412688c8bb099a24e4853885b00aa12a48678cca9a0b256c45d8d0188322562669c37d1129332e2df8954997b0c4c4aa48958c6218e444a4b1f9bfa147e01b80da8a17147c1e544db89b6142a367cb1f093115e632786cf09fe15e2301c6470c0531e610b80368a8f00a40e64269804a3bda05ec26903aa024e05e821b043a0aec15e82af012631e205ec211043a13841348547017a065c2648fcc98f30af418a807c988b311459c4c63989a2cac1068bd09337065c4cd4c5196a62c2c1068b6c988b04c45dc4c2b836237ea606c3b718170ed430c4a3194622a9c1a489828127024c16442a380320a8c7c540df9d4a284a049c0db076e036c0e982af01be024c88c83110422031c1da809f0c32302c20fcbb71445024e0e982110172107c04986371f99302e6348c0f165e31cc6378baf169a008c1034bc78bf6203c64f4a17992e17e464c4a039406285a5e1c3b5176d2e6e2448de91e591fbe30887ee95b310ec56c4b018382011c00f478f8f1e2cea557c369155d1fee3fd8f88957f3a8c63047ed8c6a18b43f64a3194620d141a1899c94d3122c534456d890615b2557cd3d08fd15b62d4856c953314ac7f7499b833203e405f44dd98da326464b8c4b09ba30ca473cc8b18d230c412c88e6920308fc138486d97362f0c0ab8cea8f7726ac49f478f96522cbc59e84dd16551dde63c8d331831148e85d807c83c307847354453887a2afa16fc45305bd140e00b8c2a89473ebc46142f19202244216ec5230eed0a9e6448bdb0416316202cc50900b109ae25181f882f70064155824c80b3266c13582a7003601640bd82f1207e15642aa878f0aa6155c28186cd05ba141c2df83ab07660edc30d826f04722fd485b87bb071a1f544e18845115232fc1f68cbc8f771f546348c6f18a616bc62242f1898a0794112417b80b209ac281899b054e006c178903f0aa615542ac82c3076e05ec81c90f51e2a0aac7f58df903f2443a178c0590a06266c153801b0e6a13142da4059854e266c13580590f760edc1378239046e141c281801b05e200dc3e48a99207e1b342a985591a321e1c5d2886d18a52a6600d85b50e691eee6a185810e6a3e9c1618d9b06ce20e487a818f1531016600d82a70a0e140c178826b13360edc02c85b5a1aa261202cc5810e6a3e9c2aa8a6f058607cc2da80370f0e2f4c6068c5f165a2e9402c45b59b3640e4665811085e31eec2bd860484d7140c4cd82a7003609ac86a857b0c0a2612135c2a70582074c13682b704d2140c4cd85070036160439a8edf099e34f41d583b30b6a05f40bf862504d60bc45138c5e92d725ac6294a5b8c5e296a4cdc3ab054e0afc1db83b31cfe266c18a83110b023b7c22e818d1a1e1f54135499b854e141c1d983ab214a160476f8cfd0b7e117401b8319031e0b946c34997932e263c21c899a94fb082c5ea42f98e6a3b7c17c42a78a0e0a9a52fc32d047a359a2adc55b190d0a9e60582a6940f314463949ab84e601542504817826207fa280c501102d261632c85c886ff0dfc73949238cfa003402d490b890a3ca425b48ab899a171a41dc91f12520f344264825879a2b023f9caaf115e0f3456347ef8a02183c41d424b8386092a3e6cc630fdd10861f884208db3178c19840c1861a030235bc01b1cd918ee00d86d889bb096435b40c381863942217c4dd085d187632c87cc8bff191c86e45dd80363dfa271c06520890a2627182888aa30c2c01b44df838a354a168c34d05a1) (ReplayFast.packedGroup 6 0x5e60df82bb055e092c10e86a50092081c034824f00ee0af40bc42078c1208f40ddc4cf1b62204450041798776113c06d8171144612841fe8c9282e3270c5b0810b188e319c1f180e507b9012610e8171031a1a94125806904ea04340cb8195099e12646d88049052235a20b8c18d1b25048e03482af0da60cc2085c131165d02260d08f3680f30ff41fd8cf480d30224034821b03a901a604482bd03aa01e40348077055e2cf45948b2f16560c747e886e30d1a0edc585825702e10226136817880d30edc2838211062a0c44044822f00d201dc01182af057a0aec28c86c903a60ecc312805300fa2344254852909920cbc05e89710ca2185205ecc7316c2081c60740898a0e01a403b8023057a0c541088079076e146403e852916ae30e46028207186101a60348089021601e610e81d3055e15f405e80790ff6388c26483308217087461a408980d2012c30f84e9186901a6044806902460752034c04b09d212ac03482bd03a6135c03b84ab011206ec02584e9055e3e6c0854089895601a415e826d01121a9426bc54b193912ae117824f0d4a31bc1db8c2480d301a40ddc04b09d231ba0bcc1d30247147c02c406980ee012c1578069011213a45bd81570aba042e15d86c900a50226157826d0d4a3132034c0770046012c15e80e5063a0a6c37186df0d421b2c6b580690112042c0ad83b709d20ecc5ce4089876e0ecc1d58b9707fe2e62034c68d0d4206ec011815700d23654044810308de0134337407780ee0c542558dbd06260af428f812303a901de15d81791776141c28c850704220c440e9824b09ae0abc15e82bb00ee0edc03e84fd0d930ecc0be44fd8992074c28284fd1f8a2ebc58c8b4f11322ed2283c50700b20752283cdbd0a3d048e283812289af12ac1c684e8895705e415d8bba82f30aec0bc84ab169d09166a484e70e5624120bcc4d702f212ac15e82bb177a09142fc84eb071a0ea40be8619187e2ee431285a91339135e26b82bb1631135e0bc84ab057a0aec5de82450bf213ac1d4861901b62ed40be80cd0c4a21920bcc4ab057a0aec5de82450bf205e426b86c9177a2ed42438b4f1a6e1db43468d5d16311b2615d8bb289af0e341c582bd05762ef426b82450bf205e45d984d506e2152c0de84871ab213e424687650ed6154433287590aea15bc3e28417178234cc5d344d785760abc5d544ab876a12aa11ac5f9090e135c79d87651a56038411a44ab875a0aec25584d5176512ae15e82bb177a0abc255854b175512ae0bc82bd05762ef424382450bf213e43b587590d9213ac30c82670fea1fc46ac856f0d4a150451784ab17711b2615e83ad05762ef41228179055e2ea42fc848709ae3cec3b28d2b01c208d43648bbe846b152c11a46c98d920c745d5424b843600da122c2bb175d05e615d8baf049e075415d82631176093c157821104362d3c17180751c0e092c1da8179048a0a440a3911891770aec42dcbaf04b22ea22b2c5651746008c591480f89263d4439480018eb600047ea447b806611ea344c1d3127d015e01081030d3a1a6c344867900ba015c0fd800b03aa093c044480b80561fac76789230d85189e1048ece8a1b04c400244bf87de2c9a23ec47908f90c8e2bf850c812710ec049409580ca0252168c32305a107f625f8f94838b07140fe43d187a22f2223ec47d17e904de31381368c13006c30447c58906305a2e4c8c11a15138622690b284df09e4270826e8a1b0c5428645938cb2172447185928f772bdc124419d833a067c0d0884889c313840d8806509c629dc83584148f6f01946bd43b987722c7a3c7c1fb006d1c9e59c80cd19111b3e6298a7d18dd1596012802b163913a6352904700b1137629983bd1aae0e4c3b3447b80d6008406681ef1fbd11de7b38da71dd10fce10785af026a36a21c9c727079d09a61068033004a09a40e683930d76106c8764379826a0824134433f890a14cc6908994840f033410341ef8e12199401983bd0f6e0de20ccc19905d22bba04bc097216e049681c80a48243267c5e38a1681db20d444440c1867e239204bc1d3012d02d61da8c6c812f025c00d826705760ad407681ef0146049401b8c53165a03043dd40978036099c15d82b501da07bc0518125006e0b043e1826d016a025c0608273127e26ac17e8b2b16520c7453a40c184da0b0415d82b501da11ec04d8d18812f028c01b807f012e044487a8121018236c43e240b585760ad407680a3016a165c81c8d18816b17b400d826705760ad407681ef0146049401b87c3016a0ebc1f9893f144e26ac59c43f380361f0c15d82b501da0ebc13686f2875f36c455d8b0483df0da40f78e1a824b04941b38473031e301a076c5bf01460ad415d82c10f86099c1368c0b006e0ebc0f68c53165a04440768d390f750ebe01b801b00fe0ebc52f8aaf065e005c23b881f0f0e374c3e243af849e006c1f983af02e627f43c385c70d9e436427490d50aca18121f9c24f09ba413c1d68a0707e617e44bc44dd806e1e3c26e880f0f7631c2092c353185a0ad4317812487e732441f987f7876a325a3e2cb2f18a631bc639820f0b5627d44e98877169a19347058da3136a365c4ed47c3876a04fa366c9a3198a32fc2fb8cc28d0f138c02c46579aaa01ac76c4289878a0a241e3463997de14cc5f646298052080438842a18542))))) (q (q (q (ReplayFast.packedGroup 6 0x81412bc0032131095613186ee849b0b2400182c6847b3a1c2738288846b0cfc7188f2c82f7006c23f824d0bc605ea10ec2551e5d086e10a8db083d32c7c02c41bd8036165c70d90a91fd607a42bd8e90837718cc3dd411d9c521bf43b887030df21ab437d864703420d2c22a8e1d0ba243dc6f9906906da1e94013837100d635542a480e71a5e1d9438487311e3a0f6c0568ded080e04743a986630a2a1ff20cec43d0ba204f40d087030dfa1ab437c877121ee05946f8842b0c06039c27883dc82fb0d2c1a88a3a82f326444bf88c5128a0c0c75c898f095e106c4c681a51d56385c5598993130e143c3bc84f109c6014a0bbc3510bad05c6644849318e904b610a81d4824f049c4d2890305ea091a093c9a91255035e06b82e2824712242428c9a820b122c40540d586e201ac33540cf8f9a0bc449340bd882e3b52045c41915ad01de0ce905b094501c6137842e80d3127c576401d803a005c087817680af0fb43874051817e0f1a027c441024d01265b780cd1915004e7e48104800b3ae446e4003800a01a415e8003086e1864038807707fe012412582af0576004c2fd815b132639fc0ea8541062a2b245658c9b1676313c256802301a9004e002806918e1001600180710bee001403482bd086e1864038807707fe01242a086f31591001603885f700d20af421b861900ee0ffc02482bb05de056c4c9817d1cfe0eb404f81d5144a15044588311062a09645648a97159619240d382d31cee3864526861b1561000e00180b5000a000c03483b5192e0ed41578c4b076a01c415e8c0d00fe004c1278267046a30ca009c04f00d201242a08071049601dc0ea83110a32004a027c533190d004e2fc827f116e28bc5528343190e013c59b4005800601241da8c9480070124001800518de01dc024815716d90016001807100ee0abc24180050026055c2fc8dc5075201445bb8b750a661354279876b0eb20ff4533405180ee01c40ab848316ce0ff429981788027000c0028071090601241258077055e004c5b98b0f17222e340728023075214cc05e8b8b019e3552009c0710092092c03b82af004e02f400980510a66009c2418c6d0752086a028cce707523372009c027090601440098f011945014659f8b451de63ce46ab40138a660334697400580e20124125806900ee0abc15d81bb02e200145ca8b490752009c4368ce3017a0334035808d02461a2a002c07700d2055c5b74003800601240028b6d0092092c0348077055e004c5a58cfb043a32d2009c077004e012403882af0196004c24385f90479004e65883a9195500160018071049601dc1578483000a009c00985f904c6032c0288207047a32bc1d48ca880a3032c2fc8027090608f45a183a91681004e009824b00d22cea009c06904fa322c03b802700e201a415780cd002632cc1d48cad00d6022c345869f07fa1432009c0cd00ee01c403482ef01ca015c0098c810752325a009c12d025603940de802709060dc4035801301161d8c34280e10cc63f447d08031005a01441a6831f03161ba416d8e990b1a12da002c06916de092c157800507522de412b8b14800b01c400185f90906092c03b82af000a2c4c5888b0d0a661354279876b02471d64779400596ce01c400185f90906092c03b82af0a66095c5ba84d509e61db4350812307fa001212bc077000601c401185f9090608f61fe80d4800701c4024824b00d201dc157800316e62c3c5ca8b931722039401183a9171a02f45c58d57019f1db435086da800701c4024824b00d201dc1578027019e33dc6538b4901ca33ac05e80cd07fa000a067c0cf075231b2067c0770092092c15780cf19d232945a3821d819a039409880568437270c6978c66817b092c03482bd049e07541088b2f0de602f463440cf80e2092c03b82af07fa16a4067824f03aa0c5428c89c3115d033e1fe87f90eda1e0c7798ca31aae3282065c26309aa01ac3778e3d012101c603482bd193e01dc15e80710196055c5b8807700e2032c0ad82bd019d032e15e8c7280e30af463982bd019601c4067c3b5193101c602480690a820aec55580cf00e20af412580db1906218a067c2bd0092086c64640cb8bfa032c03482bd086e186402480770a82033c10dc5331939033e1fd8ac881970af46464071857a092c59e404f81ca14cc2fc80230906032c067804f020604ac02a804d00e21d6c3b290fd1e4101c62a580e5037a17e424180e11fa23e841a6831d063e062c35886e900e213cc3b587670eb219a42b784b51d3101c623784d50ce6198a027c0cb0a9603940de85330bf2008c24186990d3a1a6c35080e10ed219a43c18fd109e615bc1a68321063a0c7c234846f09aa134c2d285a71e421d5c02780710cc5081e299876f1ead06ee0dd815b02ae2e7a0ddcb9502b233ca0bcc5f90a9615d43bd877f01c21da47e8833d09ed004e351868f0206004c026808a82e3329c0ab8b7c80930e24024412382622c3203cc98b067625ca024c5bf00f2087402481d501360abc0df8909037501e63e180498b7e01e4034804902460af441486a5049e092c03b82af057605e41d48171040e0ff45558a22840f2dc459e8c8d02ae04c42a3417982fa18940908bb7132501e635282bd09c216fc12580db043a01243528077055e0af415d81bf040e05e41d4817d083e01e44e1862510c1) (q (ReplayFast.packedGroup 6 0x30341da84cd098a0e24092904f0222116c31682ab0faa1b920bdc3952021030e1da90a507c1023e2208389011e025c0e2824c811f11041c4808f076e05ec1388455047e030c1d6829f0a36133a061c38908aa006c7438bcb098207f41d680c2838b0eb40e2408f80360eb40e28051049a043c047417b898a006c1c48e87076e244c1388455120205ec1d6805088ab3a1c3064441871235920acc6c701c23cc473a40138d1a1a840ac8012885f197471c85ca865304ec0c586f7065110ae50e88e9060228320f3c1d31226079a13fce4f04fd107e7d98060881f3e346ab420d89060834405440d8b5200ac3f58efd0d8211ac3ac8ee4880f32241078b3487d72b54566843915810f8609f84cf071d0f762e1881f0b2e340a1ecc1310f190e7657087ca870b1c4c38686c50e32119219bc24f0fd213ec8814335873a29c2135c27b0c02149201dc225045a00ec13542a9856608920bbc2a902ed0c0e1548a9885f70aa472042df8552396a16dc2a920450b461548ec485030aa414042958552390a142c2a91cb909fe15486b283170aa40c541ef85521a0a0d6c2a90ea90616154875282fb137c68c417980c213341204165893a14d20a5c40d0e7a103a0a1cf1d21e21c7208ec46907b9041e32c8544817307ec05c40d98fde15fc50f8ab681af17dc1fc871481a301ac0f740a9805642f40e8408381a223dc04180a914760bcc519859705fa26bc17790188153020c177817e8107036404a888d11ee068c06b835d0e061be4068814312ca020c852883108860f543a58a4720d22932041c0d1012a223447b81a301ae0d7437e87710e061ab437d834b148a041c04184372149020e47b811b0286259406886f90d5a168c3fe8801012a223408e808101061d2c52690a50c8e110c52390f720d217441b68ded01fa0f643d280a90ae5050e7f280d0823b034404a888d1ae23f944b2410791ee291408d845701a2025444681a31fca42944b28437051a1a0409e816481af034406b89fb068a0d0c19b8a4d12ca28e42bf85df05bd035e04a805901a20d6c06b86590c023f942308965031a0d1c6878e37149a181453640db871e3f8410240d181a203662df8a3a81a3036c06c85291496025444681a70c96197447b8107135e0d9402a87030d2a106c5228193148204fc6a880ad086e2594068879d0e96110c5268a47068e0472083c09501b209fc4fd888d1c421d2c4b28a4d010a44045238443027d036e47b80d905de292c300830106060bec51d89af1466197c7df8793031e1f8206cca4b01b228ec06d814b1496292447b8095111a036451d8285028627ec16986fd0ee21d2c52685a9020d052e47b8095111a292406c8a3b050a0b4c37d817d149619240c283cd0a5e29043a581931cce29345228585148d050e47b814b012a223452480d91476292c0d69107034e19243008d510146113c70c86311482140c0a1414b92ca052c47b81790e9629320bcca4901b228ec04a888d05a61bf43b886fb034e05f45258649050a0a5470c8178852b02544468347034e19242218295148e115416d836c850b292406c8a3b012a22345258dd902f3106c5208193148905962218a468297036451d8a4b01b70c0447b40d9949223dc04a888d149605fc06c8a4115a20c444d740d99496064c14240d7947628e4850833b08a2293205cc0a10a3d0256271817905a2180404a80b881670194744401f870a39a400f40959c2e01941ad81b101b6429c04a809f016620740d08de10e061ab40d880db00fe105403084371022059406b8139029502e60328eb902f20d6c52480b90362036403f8e171bce0c7c16cc4430829007e00f83e110090b4680f8afd13f605e475c8a4911ee06940d88e17149a13c41a2845d052b10dc2218e1d148d05e60d78178850b106c5224283800609e20bcc7b7147502ce8538065036202cc6158986816702cc6bb896481673ae44c7850f118a25fc0d289910c960c041a580b3220a1bfc38186fb0dce1b441428283052a25b420d8178852b08bc05984590232161c16c8ef50ea60a5416881390b9a0cd44ba417987d607ec0bc43eb931a075c7f6830b12890f8e5638ad913310f762448f42830306045e28bbc86e3014c0d0819f11010d3678280251e210cfe31984da865f18cc280428b8c660a2a0b6c63302d90cae3198af0864318cc272431d8c661fb2124c6331885076e3198fb6838718cc6a2419b8c6618fa0a5c63303350106319816b1d1605bc0204127828e16c205dc0bb1fca02ec0938aeb214e13ea05dc12715d601d40e187351e663e941248799065602ec1154127829605fc093414b863a13342c08f330295049e18e84c5076a133476f80750b02076c2aa8fa704ce028c82c82ab0faa31b46298c6b07da049a0a5c63300ea3e946878fd3031a065c0a58c771cf641dc5a88e06863f2b145648a932202263a18ec3b5063a1cd409f84ce863b15ec17842878c660a1c25d42f58c66070c272857b13fd0bc631981c315a50b6e2d28a9884d32e845d88bb91632048c13442d592e2014c5058a02859318d449842c78b7e429c03b42af852a0b62144c6ff0df61b9c378862105b509fe02c8e00837b074c18a81bc84fb055c29f82d4840b1e3c10240f981f210cc85c426f9d1e0faa12bc0e502ae040a102cbff040a095c1078203183108165ff8b251672) (ReplayFast.packedGroup 6 0xed4643400782ba2cd40b48c89023a0aec62c8407026a050c64685ad000e322c24382b518d231242fc854b0f8a1e0c3be877f0cfa19a43b4805d096e031c234809704aa2d9a0b4c143191a047415d8c590b5a001c6458487056a019c6348c4916ce17e42a5856f0efe1da40b483f904aa321c26a845682d3001c6458143191a121c63485f918b216b408e82b51892152c2b787830e82057459a81350845057608e82c1071a322464685a9000e322c240811d056a31a462485f90a9615bc3be8669006e07ec7a88168800f04740a18c8d02ba0aec62c85ad0a0e07ec10a821f18262cd409a82b518920b3c18286eb0dda038433e80071dd105760a18c8d023a31a464485a9056a000c6248c590a96188c60983b703d23cf459a81350766321c1c383f90ada1e0c3a0842282870b0408ec245191204742d785a906f2316208ec11d076e04740b98c49057232341d98c8709d609140ae814317b632242428af3053e06b45ed429f8d821af43ac86690f4612e425b85f50be20bea0b9c11d0766321c122815d02862f6c644848502e632341db83ab16ce31f4035829f0d761af438487310cd23d0425b8c8508d23d2c763429f97b604741db81ad96ce00a4122815d0e8e32220b9c4851d921e143628ef900520edc5b34169871631d208ec2451912047464685a9191605740a18bdb18d239142fc8b210f9504766458bdb023a00a45b383ad18fa13541da8c87048a05746448c69090a17f472284f91ac22b7208ec567191609140ae8bdb1912121407d811d190e0ed415c83a916ce20346248c7d02d201ac26a8317084a0a7c5cd89951d8e067c3228c8504a20d047a7411d991609140ae8c8917b60afc62c8c690b5e17f4722811d1df905760fd8037179d050e5ed8245191212140b98c59054e16bc1e18c850286321c1fc8c8d1d8e36b40d683ab076e31f45b3880302ba0c5a0d6c401084a03c45ed8245191212140d68b67101a05a4314880f0746304c5808c74835b10045ed8245191212141d6801b070631d44bd880e82d331f46458b671e5a01ac0b4414382e631641e18c8508e632341d98c8b075231f426a8245054e32242d78bdb15e60ed45b3880d132a37ac4858143092e14c429585ef092612447d4872303590f0e1228c8902e631642d782a717b60fb41f78c87191a0ecc1da82b919162d9c4068c4900520e747f88711059a31d46098e811a2905ce0b98c8507de0de615f8c8c82e70de459a824519120afc8278c8d187e11442d483f918d2321c1d9817319160a0c7228eda86f309146448bdb057e32342d483f9190e0ecc64587a918d211ac24c85f90f8909165ed8245190a0f0c1f683ef190e32341d983b507120e34645880d18ea2cd4244803306f20afc62c4483871a2cd21e1c3c3190e128c62c8bdb07660ed41c4838d1916203463a8b350912120a251cc6917b60f0c64382bf191a0914642854904422cd424c879f1c4912665ed848b004a1e1436281d1076639121d8c3b110050f0e0478245190a0f0c646838d071231d424c8f650572312224ccbdb166a009439c867f057e316460a8f0c87872f6c6458489048a32142fb83c30f0612fa1e1c245190a2f6c64585f7071a2cd41e18c590e6e0e2463a8f6505623122122cbdb048a31640478c8b091231a47228389071a31d459a848380660de2122c483011e321c15f8c8d07f20e24158806711ce09e412283ba89070ecc6458473191a2f6c1da8b67075231f426a8d131bd511ce2218ec688df16ac7f842fb891e124417d4465870e17e47124459876a2d9a22bc3a918f9115615b8c8c81970ea41da8c7d01962d9a17bc2f705de03ec16143b99d0231d217bc1eb182608546248c89166a04bc01182ef01ca16bc7808c8d020624ac2df81d315ce363463485c9024e0302081c3fb190e0ed41d483b316ce31f46458c6902ae098c0818f611dcd07ae62480e503f60b3c0f58b35004604bc0188159219107ae0eb82ef03d60e3411241eb9892087c64481fb059e04cc2d7838b060a31d483086ea83b701946da407d8a0a006c307860b00fa076c0f58579099d01f628284ff0772006c30882f700f907ae1dc85050c22133403e40dd83d60372220c84d1252091c6ec891e87c30fc441d428f84d60a3a1cac30112510ab601b8b348557112c57d8e710f71016e0158f1900b500d601a874d0a690a7e3d88f2c83fb0ff42f585fb134d07164a08c94837320542ce41818056097c776408f98420ecc22d8653011d05ee5188a28824b108463540f790363f1a047c3b3214a016471c852280cf019c1db83b5075a023c00d8389024a026c0c0809704ce093407b817b137e000c1db83b5075a0e341c48d8501864294370849f03710606092809b01460edc047801b04e242341da838d0712361406190a508ba0c64408847308ea127c0c88ead053a1adc7844125981a0edc1da83ad011e0e240ea8121216e049427d80f7186e2892047c1c507120e3426684cb00fa023c0c08c0d076a07f4001812115ca24b20fec08f038a0e342668c0d1cf608646674181876a0eb407b83b5216e413c666408f8996023c1c483ad076a060441d81c501ef03dc1264181876a1334265808f071207140fe824c81ef060407b903b0ac626fc6f28e6f055907f63eb89bf03021fcc454841b104a2aa20e2c097216e03bc84683110432))) (q (ReplayFast.packedGroup 6 0x19740a18ffb13e1050e0a1874b13f1050e4a688df028640044e94143827a04244f2413593f225344fa800713a638a438186ad11be0d1c0d0813510ee0f344ed81931cce27b44f8811b087a0a346f64135836204d421b845c826b274c1a38e2900ca1c0c35688df13ca23fc801411d8a221c1a084ce29068e391c0ee41038ace191425483030b06170207cc1a703462462079c4bd08fd032e2a483ef08060f6a028c01b00a1020681d883080d3069c01a40598336363419585c480af192c3248a12806b191c1b190f2801b06448724009811e00345b080590012015c01a8069071601941c683ad010242dc27d40818de6120461b89df0102032c27a820b0b5e02f63ec876681032fe440a81b90a6643ea02cc00d00ae00d4034838b071a30046618cdb19d62e54242820b0b5e3d441d6876119c61cb41de86f3079d002602b803500d20e2c1c6824f04f20eb437980cb0b5e29f425c875b0ec61d7c33286c50ed201646008cdb19c612140e690cb001101662408d5515ba2fda006c057006a01a41c5838d010202f403f8bf919aa003402c880d0052124c39440819802330c66d820b0052020205ec057006a01a41c5838d17aa31943678f5a80af0e346374035806a01a41c58065071a025c05e8b93056a32940ed8cf719d2336461187ad19c20ea46788c2319b23304167805719da1f5c6788cf700360b047b988370b8e33e430c83a3074217dc71d8a6a817b0e34379803500ca025c03480bd049e30f479e82c1056a31cc6238623181d02f61c68541006a01a428b82c1106e171c5164035871a00d41db85410de60eb41da8baf00d20e2c632800718ce314c0a883bd0266249201ac08f006a145c01a80bd07760e2c1c681d51e7a1794379806308ba116c3eb86b5031a18b43da84351875039e1f88c6a8197032c65d40bd806a0ea405e40cb9986330465b84dd197102f61c581db16c231940038c7118ce1eb4607403580d200d43a58e7a817329c41e385570ab2266a01ad0a51fca01a41c68fdb076642441da8baf058600d437982791442014c08088ec806b0e2c034838d1fb60ea41e283b321220ed40328337101a04cc05c83e1006902e6221903a80d330fc01b808f071a1bcc2a080030716006c10b874b00d20eb41da90b708ba116c3eb8c6d031a296c3ef83eb132e0f8c20d8929087624ca034c6f304f2304451088ed083a28b202ccce917f2082c65d4035971e33bc6768cd717f6339466f8261081d003665d85af19d1001e02c8069000e00d446b4007800e2ed40658c8d001a0adc62480e500d20fec0818c87004e116201ac035001a032c64682bd18b2101c0ed820480d301640038bb502620ab2006c0cb191a01a4159800d071631d40038bb517b600ac01a8c8918b20a9c040c5af1fe1003602c8035000e2ed459a8bcf0262003464383fb11ad003601a8c89166a001c5da8131179e2f6c24283b518d2200c5b3805b1eea055c006406997b6016401a8c89019632340038bb515e631240728081182607040348b35179e02e40988f0515ea0fec1f8834d0d761b0c6438c8518ea34ac070867d076a155c2528fe11a2a14d402e8b6708fe09ec166800b005e00b40cf808502ae134411982970532175419440b997b600d46448007176a2cd45e787ae8103001c5da8035191200ac10087470d8619f40348817166901a601b8059806a32240038bb503f60164609806917b6089c015838b18ea020462487470e0a1aec3328d33083602f2040c0cb191a00d402c82a900d3016460980cb191a001c5da800318b20adc0f54059819632340038bb500b208441098c59056e0bda02cc1fb006a32240038bb517b600ac2428059166a04c463487470d861a8433e85eb0a6a01746438135001901660038bb5005607ec01a8c890716085c0b88c590b5e3bf201ac48300b2001c5da803518b2032c646804b05ee01a4642903b010224bc76f4081899a0162034c059006a01a462c800717b62ed4011813307e2039c313846706ae0ee2034c007176a016401a8c590096050c17b4059800e2ed401a8c590266032c646838d00c22cd40118081037e0adc6348c4901ca01a41c48c7501e6042434c869b0e6219e47b28f0d1dd2321405c8c130aae127c6d8847f00b2148417883690f5503ce0038103176901a60658c8d01020adc6248007006a0e3459a8bb518b204cc2178e390ffe01a460982e7119d02060038bb5071a2cd4011803500c2093c62c8bdb182a3afc361867d1e1a347a01ac0cb191a001c5da82bd0b7a0e345ed8b350aca06dc0988035071231d41b7803301e636c41598e391892322c072848912f607440548d630d761b0c33186a101023e645b383fb023903ce1c68b350196323401a838918ea00cc0038bb502620af45ed8c131aea0f4c02d8c8b049e38e4145833e806b001c5da838d166a04c40658c8d057a2f6c2de81fb0432132c609803100b607fc1e9824f0cee322c33283b1063a3a0c63a8d33006a100464285571e2e3c3c4df83e5029a03cc07c414388aa032e0658b35028631a2065c0cb17b6001c5da815d03f61fac360875907fa159c1c68c890b5215c42328c6882bb31a41568143800e2ed40658bdb07fa159c09881431912019c13e8b66828704c41fe820c819731a40038bb50006316409985ad03fa321c1d980cb191504d60ab8458823b) (q (ReplayFast.packedGroup 6 0x3f9c37f86e7099a238c2da80d914ca047c2ee40879252011420d8ac0808b0d2c00e88ad216e263c0cf8929010e2b1c32580450dfe1c0c37387890d5a02542f68347028e074c044821301320b2c07d8163086e027e1c487d6813312a456385671e663a6c0948a64812b021c56380450dfe1b9c381892906962b2404a8089803a22b485b898f033e051c1858088812b24a400e88ad216e263c0cf8147029a022653281190306062a043c595010e2b243278f7a810f42dc4c78fe70dfa1dc432c84cd0f7e159c1b68ffb1589011685b8089131d007e56389290602007c5628929003a22b40d38ac71e6e1bf43b886fb0c960d2c1ad883308362b040c98aad015a1d2c85b8ac9063e263c2e88085068e0db40b5843d046237b470f81150131007e4948ac70036106c56084431ff61f5c316801e803b06bc00e8e171591007600e8a9312522bf400282fd152600740638929049e0b645628647034a0d9438186ad0df21bf43b88087008a263a043c5d10c8e069409e8347087a05ac88081ff01fe058a022c01b02e900760508451014206a404f80870896025406f89291526069400d8ac90bfe1bec368804514f241cc00e8aad017e0e6c0a140458352112c04a827b05563ac402289be8143021c06f89291526069404a827b131e385c56485ff0df61bc47138a790142139c2218de48143021c04a80df131e385c5648a93125206942ff86fb0de2389c7b88a78810f02cc70b8ac5131e04f454980df0686025449481a506a220cc564831f0bfe05ac21e80870e061bec70e86ad0da2096c6e08e3501fa035408b80b1031501160f88c21008a288405084430775011649481af1526069404a810f155a10542258449131e2b2402285ff14f21bec36881f31c6901fe85b898f014e01fc17e88ad034e02140d58a210c8e0d1c7f387030dfa1be43b88687015e2ab47338ac502d610f42e8860703fd02be17e8fe700aa0d2c0aa81130232046c5328ac10b42061a053c2fd115a069c05386930e0238a41ae808906ca2b2419c8ac70c8229e42bf85df0381029e45681a7015e020c02a837d015a2ab474380a703f6006c0c9816907022b0420d8ac7214a10dc086818f03ca29e419c8e2b1c8e37520f2c2d703ed06ae3a58ac8830f006c20883d504622b1422183df07760e8482f415d95260c7c1be8e6702b902be05580ae829b06ac0c3800512520bf40a64187803624a403e8ac70602053203ec64f0afe0c8c0fa807d0c290536228898f030e314c53c8343029a28820d5c6551525061e22882eb18a5060e0c1901d1525060e0c18187115a02ac04180ad155a395453c8e6b03ae365c11781ab131e149c0f282cd06b60ce42dd801b05121e048288ac9158e0cbc19141ab83ce11440d58ac91526191c19d828906c1084e37f86e70e060d1c45681a70696074c0a3821314ca07840c5811b158238542d0820d14f1078605580ad0106078455642138dfe1b9c8028e98828f04ec09e8a79158a17cc39582af14c9036645681d303f6093c00d85a3036603645498ac9034e084c0a3864714f20d9419d86fb19822f9c56e84850d7a19a42598491091e0b420a3c2130036036456485a303a607ec1278147131e0d1c10e41478036051c71b85b4843b33045f3881915b9084e456808301560d6c0d3801b05de079c108898f01b22b241a38e290b761bec2cb81bd14f2174c09d828481b303644164211872a2b1a106c1a70ba610b414286fa84030bf431d800483cf0bbc6cd8a93003616ec49482fd0602001456385970d0e079a0ffc16b20d2109c70e41e583ca39aa0fac5db0bb227fc40f41f3845e3dc20efc3cd120d076e34383ca82130b3c0ef8d1d0609041e16a8008800b23744f181db000a3f944a54005800a23744f18107068e274420e8d430269041e2df88dd13c604045d7800513a2041c4e38109027a27bc2f98c1d137a314a083c00511ba278c4e8813b021100164fb853d0afe23744f18005020e10644f5400593ee14f42bf84511296278c22289ef08760bbc00285df011e208a002c5bf13a223744f189f708a2252c080800510ea068c4e3907b21ae370a0edc41d026903fe07f87a51a5d00164f190a7000a04d20b6c13d021104968418b388087010c294883b079a1fcc1808a82808722bc4268301113900fe23a864f0a4201f44b740159c721ffc26584c7097a3884217838d071207fc17081f303ea010c01f8017002a1d2c2df813f0cba3fec6c9816d0a860f9c0c6904103b62cbc5d7812518c907fe2df865d1b260c642a1818f1a45033e422862b079a033a0fec6370c5a09220f5c533000d07a666885c70269078e2448cfe83b7298416a41ad835a417a0e6c26f1ce5037e47690b700a61d2c51781cd1426037c71487030d5a288420e8a2d087e014c08090f7105e28aa0e6c17f062628b420e8a2083870c3c88641c183c6184a0b7c93515b623ba0b5ce291cca37ca087c39b15fd02662a484870f6635542898765030a1cc42c583da800b10740024041821e0afc00d816b02de026402081c300ce0e3a0acc0e5059e05620dcc489043906c631682c8835b166423e41a18006107a0cdcab9075d05ce20482f881bb000c06e417180362aba0b4c47506fd05760568aac82a318e45f84143879218dc6fa41358b7e050c85b874b0269053681e909b0b3e166c17f41439c42) (ReplayFast.packedGroup 6 0x1f205bc0ed0522084c19d821c815302140694091826200fa008c25d02ae024400880a880f70dcc333873a807f2cb40598b2d0196001c0a8803f075a00fc01b838b00c60ea45e981fb071a02dc5c38b7f170a14cc791807b0ebd02de0fd823505ed00fe1c6803703f6057c05b85670b46023c1dd8437071616fc6cc90b708861d2c03b8d5b011628240dc803f09e20d1400e8035083a24ca0dccbeb198e08d45c0403f85e200fc5f7840f17d102de13b828f016e098401f415f8b460ed42df808f1f6243fc22e838b031a1f5c04580090d9a1f542c08fa70db105465968037165a032c0a8838d03f62f4c0dc8cc7046a2e0408f838d011e057c484838b126a0ed400e87d7142106e659680cb075a06e2146c3a9214906e61768bd303f60e341d4806305ee0a4c11a875f170a01ee3b481b916b201ec146811f00390a361fd83ed175a0a345c142f7871a317a176c38d09b105461c6808f09aa0bb40a88bef09020e2c1c88a6317d2124c1c984b10e2e1d6c1cb866500161d72178cb8709ba2dfa176c2ed07160e3462f84dd18a90bb612f8008807f122401f40bd8a6602f46ab40cb811e3182007c5490926100c06587330cda1c2c007847082ab08b43e4815485d70dd46ce428b8afe023c410828b1c0504ae26a812a82cb059462941178682045a02bc52900ad0ba604787da833b023c5844027868e0672009c02700250b9e105846e85ab1a2416a42e388f20b8a147d06f121900e601c8bb883df343c71b8dee833315542f38dee82fb09ac1478b890b2e0662055c351015607ba08ac08f0712197444a854281e7047c09f83890752146a00cce5f003205f2073c79301e500e601c80068037006c073406580360452021c0650085007e00d801e819f019406740b9803602e2079c01b01e50b8e00d833485c3006c3e342d980ca1102168c06510750b3e00d87e4859701941b8407780ca01da027c01b009d025e032809681db019407642c98036142a162c01b0b690b0e03289aa857b006c3f042af80ca1fca156c06510d50aae03288868553019443e42a7803629c2044c06501110a7e03283a68533019425040a580ca029214bc0651c0d01ce03280728523019441a428d803643ba145c01b218d0a26032885c850b0194422428380ca13ea13ec0651a6909be032884c84b70194429425580ca21a2124c06510b10916032886e84670194441422180ca222210fc0651081087603288808427019443f421180ca211a106c06510f50806032888a83ff019442541f780ca226a0fac06510ad07ce032887083e3019445841e780ca22720f2c0651145078e032883e83c3019444241cd80ca210a0e0c065112106fe032884e837b019442a41bb80ca21e20d9c065112506c6032885e835f019441e41ad80ca22d20d5c065111d06a60328848832f019444f418b80ca22920c3c065114d060e032887282eb0194428416980ca22820b3ce4d04090596637820f165d057e6638533199105766d283dc813322e4614886681172b3c49b808b159502264548089013221320aac11f0009053e1f68f40829b0bf46e7414788d23c9a0a1cc9b193a17dc64a412b8a6612e4240889681cf155c0734129811e380208fc08f0a81046e09883fd0b5a15c43c186a10cfa059208bc5d30c8504560a785b0822731ec7c28c1a821f122c0f1410b8ad6362a07fc00318c103f65f18c9f193610345dd40578c9a015c50a40e781e215dc1f440d9845a04d206ac6651fb1031e852813f1b61030e24481d0817f0ba460382391c7e3cca032c06505c502ce28b81d500060e340df80630b7e42dc3a580b300120b540a78d0f0b6236342c040b383aa000c1c688ab1a1a05ec00440b1878a1f8c1e3400d88b6003422e40af88b611743179032814f36b44df82c48143000c0bf40998c7a215204ac921082e249a044c419083a22ca043c01b0399005604382b3012a13140b88015000616f4044801b08fe343c0c68195032e118422e8631052206ec1da8070812b005404385bd012a133c24d80991fee1cd204cc5bd0b7e0c6204ac015010e0acc00d85bd011e12f40d88331031a06543ff836a802b021c15985bd0432127c04a8db102e208dc00a40878b7a021c10c8db1012a14742de874b0cba092204ac2190b7a36c424f85510006204c06180710029021e2df8087057e42dc2de82210e961f540858bae81131d2c79940878b7e0afc15990b70b7a1d2c76f8273175e0e24073855e80ff000c038407d811e0a0c00a40458016023201fc0290ea1007e5e58d8c803b24a400e801f000a01fc022401fa16e263c00e88ad007e037c042801f0cb20c5403e84cd15ce3fec18f407d8366007e49490b7131e00fc06f801f069217b4563801d115a021400d901d15260c7c6ee87030d5a01f453c85e90112021c20d8167158210dc7348eb11bca1f5c20583a10359022600e88ad1526377438186950bda42dc4c7808502b9021e098892880fb00744568a931bba1c0c34a86ad216e263c04285ed063e0d240cf813b02be0574733812b0dea2ab200fcac9202e007c549403f807e01162df8a92807f011410882ef06b642dc4c7801d115a006c49485bb03c2165c10081bd01b229e4261833902760834564864f0afe00fc0fa82ec808b021c5638315010e2b1c00d807d216e021c56380451582263c00e801b1592)))) (q (q (ReplayFast.packedGroup 6 0x171c0148033011e3024000804b007e071c1518fc10d7a001c3348293193a0ff4099892a801f171c019808f000200a41c58007001e00f40248bb9046a2d3a024c07d000e012c01f800d0b7e42dc06780ef015d00f601481c70545003e01980071a1a012c01f808f0052071c1d48049054601f401980070b8e343401481c7011e012c01f838b075200f485b85bf1812000409a80ef209e044406783a501c603ac16682bd09a201441308fc31a0e2d8c0078b6880a300047938045162e0e7464740498002071c5dc8bcd1766082c05e403d9d0e0a9c01e82e3073e0c940da87e6806700a40e38032808f0ea464a40338b8e34340194045811e010e2998000805300a4003808f000214cc02180b3008a01f459e85c71a1a06b402380971905011603e80430166001c014808f000214cc2e38d0d035a011c04b8ba5003a0fe42ad83a9008a03341078b65025617e45b0404581660114585404780fa2b9449a404580fa02cc04780010a6600741fe8b19056a2cac597854b0bf2353c79c87c4808701f40038029011e0004299815517a62f942d585c70716010c5ef83f90039010e03e8bd717ca001c021801d07de2f741d480f117b201441de8abc808701f45f28ba107fa0072019c7c901b100a65f080b318be32742e3802903f6018400c803316d900a60598b3918be32740478029076a025c0a1811b177100a60598b3918be171c64e802916d900ce59c80298e4e09f2011c07d076a001c5db85330039006e13880199212006c2df801904ce025c3a582b70e6a000c0e98171006e1b8457287ab18a5006e00c83b50e96429476f83b50b7e006404b809b0e960adc2c080030aa634641ac8c5d18b60fd45d6401980fa09b400c801d00360ed40038121125a07c41e68ab1214a064c565841b1585006e22686188033025c5e1400180322cec000838b18f5000600c8b3b071a326c1ba8001193e006c5f1802307520ed40038c8116de0ef4014806b05ce318401b8c7903f6044c6088384804701f400c8b3b071a326c1ba8001193e16a464b83f90046001c00682ae804730fc2e3400180322cec1c58c7b000232442018023192e0fb485b90ff214a052c0c4808b08a614ea011c0011922006459d838d1936005c1c58c7b0926006c5f181b707520ed415c8c8116de313c014806b01d201ec60d8c7901963182000c01916760e3464d8017071631ec249801b17c6048c15f80a718c22afc20085af1ea200047f8401b803202cc59d4019803203fc00c802305de005c04b82c1193e171c024827c8033012c011801b045a31845f18123004a424c64d801708ee16bc1f98241183604d463d80471a2a3f847ed85970031006e00d8c11002e0afc64f801b16de2f8c01280230096424c64d8d5f0d861a34024804514d1006e00b802317c6048c012804b2126326c1da83ad00663184116847707e607a460d8c7b00360b92019c0170046001c1da8c97075a32045f1804b2126326c0198d5f0d761b0435e86650e621d643348d4d18f6010c64f85a907f204843d140439902325c00b801b056232440a78c4e8067010404b824f050630da011c38918f6001c01183b507522dbc0248c81004211ec068806b03f61a14046824f1605008e03e8007071231ec00b84a9192e42dc6c2809f214a00348278a09011232441f68403003a010c6ec8aa8802f005c001806501aa2f8c02d909319362eec59d80230e8e1b0c350867d0a6a0174019849c80cb03545dd81311675016e5dd80d5167604c403e805b192e2eec00b8015193e302425482ef01aa2cec3d38c1b07fa08641d4832705b1016e5dd8017002a327c60480d5167610dc1ff81050f4e07ec0638c1a802f31845dd80d51676008c02d8c1b04063ba433c86bd002e2f8c111824f0391005e06a8b3b1776318402d8c1b040600c40978017193608ac2d7849503d2042404a4017802e0e2463d405b802e31ec02380d5167631841c48c9b041e16bc02d822d1a2a238c09a405b98c2326c2d780d51676083c5dd812f00b6171c5738d8d121201240f181d300ca31c432d80b680b7035459d8bbb125606f4019c3fb0fee012200bcbbb01aa2cec630812f004600cc00b8be31e16082423384630246302402d853506ae093c33b8c91044619942ab849f1da237bc2008f17217203d41d08ff302f205ca00bc07d01ce326c1ba80d517762cec630812f002e07ec1018c1b043603b407981ff018e0ed402440f39d0e307c16440ed800e0ef464083a9018d005e03e80e71936035459d803306ea2eec630812f0a6a19dc33280171da234cc2468c1b042a086c53d88d8802f035459d8033177614d433d873f0cee039c64d8c61025e10042018c91002e327c1fe85ad0845005e03e8c6101aa2cec5dd85571e2e26fc00b8c4f02b2306c10a849f1bee086c143817c81cf0dd47ce80d597760e3464d838b18f6124c06a8c6101ce02cc5f140d5977600dc1c68c9b071631ec0fd824b18f22f8c60d802b01da03543a38ff1082e08ea076c037071a07ec12582b301f903565dd824b17c600ac63c8c1b006e0e3464d838b18f607ec62787471fe2444c06a86ba81cf00ac065c5af1df5025615b8c4e80fb047c2df807d0cba131c0948389022a04fc1d480950f0e10bc15080e6812b001c07987c3025200fc16e808900aa03345bf8b81077a025448f407d8f86) (q (ReplayFast.packedGroup 6 0x80205ec169150e245c1e680551b3901be417806e815302a404e81e7083a027401340a99506107448840a1812e1d2c0c3891d034601540508aa7021a2a5c0c780a908322a7a054c74b030e064c02f8a8d01e60baa050c74b123a02840c980a8816b2ba41358e108153011c0c38ad11519029606885808143247420d8a9e813b0f340034097800a273412288d3000e0f344e581930832273a013c0270e9607d42df81a9012e028404e8175035e04f46c091270e91009e1378027013a05d41ea83d7106206fa013c5bf015202f40d48097013a05d40d780a5004e38a2052c097035e06a41a3809d02ea06f403b80a10ad600d2050c09d02ea025c0d7843d0151027604e85bf0e9607d404b81af014206a471486fb0da2073405282111ee208bc71a8e6703fd02963a581f5012e06bc0d48e29014a20bc0de40a1814202a63a581f48143025c0d784431b0a42940d480a11fce0bbc14f82852036396422f40a58dfa1dc404b81af022e09ba050c6fb0de2110c04b81af1f6a08440a2822f2041025e2df800b08a2087c0fa80a304de025c227814902ea10e4636409d8016087a04bc1a9067608441a28c29043d02162d28184809b02b4287864d034e0d2c38186fb0e021a54391877503be0f0429b804d092613bc27686b9096e173c3ad81850cca16241bd407b844a02cc1154075869e163c3a1401b803609d2039c01d15060f340f3406f80e629cc0c5808d1cce110c54583cd0a1e01d4553807b00de04e409d843313060e446ed871f0ee63eac3cd8a1480df062c48d807300ea02347338a8b00de376c39086a9152a42dc0428aa680df01ec0c5891b00ea2a9c7338a8b00e629cc212882b104e02341c884471306050454a80ad079a143c0d185d30c8a10fc0808253201207742db84ed09de15a435386ab00de1c7c3ba86710a7102164c1814103b901ee3168ffa80eb01d4284809c80eb11444c1818b033e02347338a8b015a0f3450a808501a61a4438f8ddb07221782039c18b011a17a40a98e6708862a2c21983cd015a0e446ed87250d2e01cc2288617130628540cf80a880e702347338a8b0316054c2f4844308660e446ed871f0ee6143c1e68aa71f562854199818b011a08bc11b8a3f1b061b5c3918ddb1cce2a2a020c04b007d00f6005804301bd007e06f8233079a2862005c08f0016007c61b8075049e42dc0524031871a008a00fc01f012e002a00fc01f01f2002a00fc74b003e093c001808f187a31040ea80b30175007e047801f05de00c4014401f8002002c3a5801f175e04cc07d83fb0169007e17780310016000412c801f1b3600f414b8040803f002c12782ef0002007c02090b705050106099885a803f1d2c12780c11182049c00f81fc807b1d2c177824f0cb6366c07482970b5e30d2018c2ef0002002c12781a1025a3ecc0fd84c515ca1d2c02082b7006201ec6cd883900e600f488c833d0692243a03dc24f018223040cc812680632ebc6078b2f188e00c40ac86770a690106033800b81ea02cc04780f50e96093c0058003034213341c48c3b187a0284003823d019e39bc044808b14120d144e1400b8016010407a400b81ea002c1608b4f011e00041318bae801703d40058133011e000c61e400b81fe002c3a5826301fa02cc4e1403d919613c403d400b8e96093c0478c11000601b4059800b1876041401e8b6905ea3b7a082c08f1822000c5af813300021d2c5b883fd01f503fe047800081fb07d427880bc81f724b4278801c81f3019c01140f5811e3042079c04706be061a078c0a3155503b657482c480fb01f4267401d80fa0072002c07d0009033e03e80ce81d301f40b740df80fa037a073c07d01f1038e03e821a81b301f40cd40d580fa289a068c07d19f9033603e862a819701f455d40c780fa25da05ec07d04b502e603e88fa816f01f454440af80fa24d2053c07d03c9027e03e8980812b01f452e408d80fa2a8a03dc07d118d01ae03e8aa080cb01f4529406180fa06aa02ec07d12cd016e03e8a3680a301f448c404980fa2a6a023c07d1549011603e8a54805f01f4527402d96da023c000848100162dc425383fd01662d4c0168b5d1d921e1436287eb18f20812016c00b16da01f4059808f000e0ba40228c1101bd002e3d0804716da2c2c1fd8b6b0752023c5b2800100162d7c2d7820f08b202f4149812b0ec619d45b08345060d002e5b6808f000212041fd8b6b07522d941fe8b7116162b7c00182b316a631445ae80e51e0a073c35d86c30d7e1c2433e87690a6a0174005802d005e067c1cc813d04fe0a543ca8d56808f01f40234041800600a201ec03d16d60fd40248b0b00822db41c4842116c5010603e803d16d60fd4020404980fa0e34023cb6d0083001c022801c807b01f407d808f00020fc400e83a908b214cc5b6838d0f420b4405c807d07122db402283f10039004e014800317c2004c0118b6d193a00a404780011a9600f4360875907520ac464a80d71899004e011808f00023a5c5f08b6d193a2ee4622874f07fa00f43618013008d00f64d08c7e806732742fc8c6e804700a404783b5004601046068121214a116c31783d10115008e03e83b50066001c01482ef176e008c00e80450b7e1d2c54b8ab11bb207c2019c3b5075a11745fe845a8047023c0008023028500a601481c7216e4232007c00f1a1a) (ReplayFast.packedGroup 6 0xd1c3e087bd127a0bcc8388e5500a2250a026c05d006a011401d801d0e9601340308005034a377c38087750e061be437d8659069642947fd8437128a25242e880691c3a040c03283cd1286186c0c983910852251a032c00500d6250c0c98419128d018601d874b003a011401a804d00ba19647fd8007000a0f3403089d902da275a030c61b03260e440b5806513c101364a78005034a377c38186ad0cb2013202ec74b00ba03dc49f802f006a011400e8005011e006c086822f047e063473b8d0f05de03b202ec035005e011432c803b003a06943a580051bbe1c0c37d86ad0da2360c117805d00c201368528ffb13ce10dc02689f280c300bc002801d034a377c37d86d11b0608bc02e802f000a00740d28ddf0cb23fec0868007031e0f3403089e113b2064c032c41913d1018600285110df61b443c881d70c9a0d2c0b685d1027a061409b8431137501760058053011e006a01ac0450cb200ec00e81a50e96016c12481bb003a3fec0f980350305016e7f28045808a00ec09a841d03e5011685b81350076011420e8944808b04d401d801d000a441c0d2805b083a01144eb819305b901163808775000a19341e6850f00d63864022844313c1016e09a803b0e9610744f340458dfa1dc437d834b0ba202141b64041853a0b5c0ca832c807716fc002874b11c21914013801d034e011485f803b1172010446d803511ad0106002874b11c2191401384431cce386446a403b803a009c002874b11c2191402290bf0dfa1dc401d8fe50f3604d402088d6808b007401d874b11c20d1c04c40418216236a01dc00b119900be03a806f203a020c017803b147a1064479403b805e01d403788f3083a28fc26683150c3900be0418045216e00ec01381a7005e193445e8e29006a0102022c74b11fa00ee01d80450e9601cc52b4045805e016c0d2803b00ea020c02e8e29083a00d43808807101229443ba8e6714860f34022405d810600ec20e90b712d1016e01d8073038101461e68050808323e473384431c3223d201dc0410cb20a2c47e80830076069c7f28ffb117a00d447c4041807601d403784cd005e0c543e890190b06016c02e82f302320b4c0208bad0dfe0b043738e0d0451017603a806f062a133430e81c30106106451a405b80ea01bc18a81c30106040404882f31fca258a01dc07500de070c32c800b041a13340e983151b1a00ea026c10121ed0116026806a805f00bc3a58044805f02e402e805b01061074017806480bb01d4037805d0386019202ec073017100be32c864700c2069c7f28ffb00ba02e4017834702020bcc11883ef04a101d60fd806f006e012406d4073883a020a037c06f216e24ea037c06f0b7e0072037c0070e9626dc71487030df2095400283cd135a064c73389b113663744041406b8a1e1c6a033c9c900f1017e13982d5029a0a6202cc0cf000d01260358049011e019c260805f0b7216cc00d805906420b3a02fc067009201ac02f808f003608fc32c82e080bf0e340358067099a0a2c6a18049011e0e248528fe51d5e1964037859702ba001c00d800116b60a5c783805f00e60b0c4b54073927e314c4e182ac80df01ac03390d90092023c8528eaf0b220ea405a40678e9642dc033806b071a01bc03e873500e605fc0038ae5004e364464989c30b5a2322039c08f00ce012413c806f019642dc071806b056a01cc1a98367107240e43168e2c80e701ac15a80d900fa126c024838d07a20d645d2808880df023c033804904f2038c035838d221d019e04780490032019c138806b071a1d2c05d80a480d70054024806b00de0054024806705d101be00a824c80bf2c2c5988b250f5a2cca024c5bf0e960e2400580490442087485b823300a60b2c01a81e11ff6110c32c87d7011100d671487030df21ab41a3843f0ba200d487b83f706ed0126003800b01be0f341c4807300ea4294086818f00be01bc4748a1b08320122037c38900dd01d60068a1c80e7002c06f83cd001a012420e88e8801b0034037c3a9016101ae15d808f00ce09e202ac3a918ad01460268dd88093007c0034047807a001a00ec055003a1d2c023807300d6029c073805100de3f94086809f031e04f420c8049032620c404080b707aa02b4834874905be08e404a406f80aa0144037801c80e7015400e8443214a0154028806f883a023202ac07300de064c02a81970832009a02ac0a100de064c733807300ea191402a8077122e246c2e88fe5214a0b1c461813d01261d2437c80970752186a04bc8f3015610140bb407780aa10640394055812e01bc0c98075153a245404790a5021a01540c88037000e04941d48c2680eb168c504407383ce01cc54a8097048e01540378e6701421d2c7f2810d12fe2a440c6819114fe00dc507872f03de288c5974073848e01bc0c9841b151d01be039806f150a2a0c20c891080df001c03990b70142191428783cd0362065c0f3843f015201bc0c58169021a174409e809300ea01dc013818f0e9206cc08086af05ae0a240b140a9882e065a039c0a900e6062c04e8a8a80e702a403790b701421d2c04b90a5021a16544188081086e01dc0c6818f08260f541ba80bd000e01cc06083cd12fa244409e90690e921abc11c816114b2032416f40c1836207dc013813d0fa641a410e87450e921b54357823903ba06cc14c81d90f2e))) (q (q (ReplayFast.packedGroup 5 0x3c0048011038e318c3e7800b160e000406186c10eb2037c06b8b5507520112008c011057e071c07c82788023005c007824d002a0814008801f06123454004838e803f005c0078009049a00540e38c63040a075c849801b045e002c008801d003e0c6c540802f1fc209a401580e501861aec070829b08da15342a787dd0c9a0a0200fc011003a071c0048017001e093400a8c2f040a006c117827901460bbc3a58299018e069c169864d1cee1c0c380802f0d2a1dd413280671d0e3454186827301aa311200bc005002300440e38009009208b2008c0ff00220afc07c808f0092004415f81c70012089c0ce80470027012401980128023023c00b8011003e00240248b38803f12240088009004a0ed459783ad003e2cda012c1c700920024113819d005900460478017004a07ec0248011076a002c0078bb9189a32541fd83d8804b002c0fd802503921b0c35081c700920024113819d005a31bc0128049001e2ee4626802716d900b604780468023002c0fd802503921af43348011000d007e0fd825f0f961afc3b4800f001217f469b8b1b1682056c00f40278262095a00fc3fb1a8100460fd8533028e3c82007c027002203e4013800f00230acc00f400f8092003c00580490012071c04782b1021e2c1c0e886c30d1a0042013c0490012071c11682b3004601240e38009045a023c00581fb0566043c0e586c30d1a0ac4008c00b011e071c13c80df0092043c00486f30072001c01680110262049200fc009038e0014006c0490f9100263c78005003e009c005874b203a0e2c85b904f001a014c2b08031187e00245048347011500c600580df009203bc80e804b007e01ec01882ab013a10aa018c0630092164c3a582c50486041a013c01f038e009c00f878f000a1a1c73c81c700c6044407580ef0b7e012c01f80490716003403d8041006218ec02c40318e9642345ad8735017e07e2013c2bf006201c200fc049004e1e3c002800b009a037c04780391d7e1aec3328217187e0e2c85b800d000e342400f803d082e1dda026c78f000a009c61f8049009a026c1da8df900461d2c22e8581031a063c693404d838e01c2022c007011e043c0058039008600ac0168eeb18fd009e1c58045011e012c01f80490016037c01c813311d60fec00380270016037c0e283cd075202c4474404580921e3c0e3800500c60d543a58e7b0083023c162828d1fb63634708859280770124002803701b500d610280058b7e016c01a8045003a1d2c01d800500ba013449f80f7046e0104028894f138207b408c83bf018a2772028c04d008a1d2c49f80f700ba08dc02080350b4600ec00e81a5000a) (ReplayFast.packedGroup 4 0x18c0204011801e004461f830d062a059a007c01b005e074c0078009004216bc00d82ef002a075c017822d00961a1c00081fb1cf2413c0778013002e007c166878b15c6022450486dd0cd212e4149811c803f1a1c00f80008043003c00d82ef005e1a1c0e9822d00960bbc00a81d70002002401285af0266246c05781bd0a2214cc383401b801e0bbc00a86870002006c00482a3000a009c00fc1eb0199006e1ac802b0035005603d8034801f003c00a801f058200a200fc00f175a005400c8b5f049e1a1c000803f18a6055c0108c5f003e31742fe8207000d007e0008c5f090201543308656801f1d2c34380010006008c03f8f331dbe0ed4489800f009e007c2fe808a8047000c0118070805f09ec01d402da15e00ba015c0dd005d009e31d802e801300245f0402580122e8200fc00917bd005e0048bd0802b00245e9401380122f72008c3150009003e0048bd4801b0c440024009811e003c00481c7001a005a007c00b0022037c0008015002e012415f800b001e00240e38c630f9e152c61785f901f2004c15284af138900560248017002a0044000800b01be00240e383b5075a001c01c8b55007a2d340c08c7e802b071c00b801f001e0024008801518c63144617800b160e000406186c30d42037c0038039004e049200fc049002e)) (q (ReplayFast.packedGroup 3 0x24003c043000d000602480050016037c0478661000a023c03d81d70016037c00082ab1312009c28887910da21bec0068d0d0e9616bc00480b305822be437990b70b910036002800b0556037c02b8a15217e1d2c85b817a8003001400587d115ce3634471898511e2160c002800b01be1914154857b0ace023c0008fe5214a001c0868053086e00f41e6852d031a064416d80090b62021c5024005809200340bf8004801b00141848311001a00dc0b34005801e1a1c00280110b8e0b044848278800b003c00880130166074c002816501e2074c00e801901661a1c0ed805f005e00b2009c011001e0054151800521a2) (ReplayFast.packedGroup 1 0x16fc024800b001a00040018009011e001a000c001000a01b2006c00501bd000602480050002000c047800b01be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22916 : (runProg 6 (evenMask 217) (s22916,get4 s22916 0) p22916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h76 h88 h90 h94 h98 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u114 := (R u102 (R u100 (R u98 Z1750 98) 100) 102)
  have u66 := (R u102 (R u100 (R u98 Z1751 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s22916 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4343 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z974,Z5351,Z974,Z974⟩,⟨Z2189,(R Z7246 u94 94),Z2189,Z2189⟩,Z3200⟩,⟨⟨Z249,Z4788,Z249,Z249⟩,⟨(R Z1151 u24 24),Z5707,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u49 Z2542 49),(R (R Z7544 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3363⟩,⟨⟨Z472,(R Z4983 u76 76),Z472,Z472⟩,⟨Z1413,Z6615,Z1413,Z1413⟩,Z2788,Z3617⟩,⟨⟨(R u15 Z726 15),Z5145,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1798 100),Z6974,(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R (R Z3012 u106 106) u114 114),Z3847⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4526 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1016,(R Z5400 u106 106),Z1016,Z1016⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z7349 u94 94),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u102 Z289 102),Z4854,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u90 Z1265 90),Z5744,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2633 113),(R Z7580 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3418⟩,⟨⟨(R u79 Z550 79),(R Z5030 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1454,(R Z6753 u94 94),Z1454,Z1454⟩,(R u127 Z2847 127),Z3682⟩,⟨⟨(R u15 Z761 15),Z5197,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1905 102),(R (R Z7039 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3063 127),Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4735 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,(R Z5481 u106 106),Z1063,Z1063⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z7440 u94 94),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3264⟩,⟨⟨(R u79 Z343 79),(R Z4909 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1334 90),(R Z5840 u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u100 Z2681 100),(R Z7640 u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3493⟩,⟨⟨(R u15 Z634 15),Z5062,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z6810,Z1510,Z1510⟩,(R (R Z2908 u88 88) u104 104),Z3730⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5246,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2002,Z7142,Z2002,Z2002⟩,(R Z3118 u108 108),Z4123⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4761 u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1095,Z5607,Z1095,Z1095⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R (R Z7510 u24 24) u88 88),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4936 u76 76),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1375,(R (R Z6047 u24 24) u88 88),Z1375,Z1375⟩,⟨(R u113 Z2733 113),(R Z7709 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3559⟩,⟨⟨Z693,Z5087,Z693,Z693⟩,⟨Z1629,(R (R (R Z6948 u24 24) u88 88) u94 94),Z1629,Z1629⟩,(R u113 Z2956 113),Z3799⟩,⟨⟨Z948,(R Z5293 u106 106),Z948,Z948⟩,⟨Z2122,(R (R Z7212 u24 24) u88 88),Z2122,Z2122⟩,(R u127 Z3162 127),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4363,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z984,Z5361,Z984,Z984⟩,⟨Z2229,Z7299,Z2229,Z2229⟩,Z3208⟩,⟨⟨Z268,Z4798,Z268,Z268⟩,⟨Z1171,Z5729,Z1171,Z1171⟩,⟨(R u49 Z2548 49),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3375⟩,⟨⟨(R Z483 u26 26),(R Z4990 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1421 90),Z6714,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u102 Z2799 102),Z3642⟩,⟨⟨(R u15 Z734 15),Z5167,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 (R u98 Z1847 98) 100),Z6981,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,(R u63 Z3030 63),Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1020,Z5407,Z1020,Z1020⟩,⟨Z2316,Z7375,Z2316,Z2316⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z305 15),(R Z4883 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1277,(R Z5817 u106 106),Z1277,Z1277⟩,⟨Z2647,(R Z7605 u104 104),Z2647,Z2647⟩,Z3452⟩,⟨⟨(R u79 Z557 79),(R (R Z5039 u76 76) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,(R (R Z6779 u24 24) u88 88),Z1471,Z1471⟩,Z2859,Z3691⟩,⟨⟨(R u79 Z786 79),Z5206,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 (R u98 Z1955 98) 102),(R (R Z7068 u24 24) u88 88),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,(R u44 Z3085 44),Z3978⟩⟩,⟨⟨⟨Z139,(R Z4740 u76 76),Z139,Z139⟩,⟨Z1072,(R Z5491 u106 106),Z1072,Z1072⟩,⟨(R u102 Z2382 102),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3269 63)⟩,⟨⟨Z357,(R Z4919 u76 76),Z357,Z357⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z5851 u106 106),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2691,Z7665,Z2691,Z2691⟩,Z3517⟩,⟨⟨(R u79 Z648 79),Z5068,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1520,(R Z6837 u94 94),Z1520,Z1520⟩,(R u49 Z2920 49),Z3741⟩,⟨⟨(R Z885 u26 26),Z5257,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7177 u94 94),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R Z3122 u108 108),Z4138⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4769,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1109,Z5650,Z1109,Z1109⟩,⟨(R u49 Z2514 49),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3320⟩,⟨⟨(R u1 Z426 1),(R Z4944 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,Z6203,Z1390,Z1390⟩,⟨Z2750,(R (R Z7715 u94 94) u104 104),Z2750,Z2750⟩,Z3578⟩,⟨⟨Z697,Z5100,Z697,Z697⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z6953 u24 24) u88 88),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,Z2971,Z3813⟩,⟨⟨Z952,Z5298,Z952,Z952⟩,⟨(R (R Z2133 u97 97) u106 106),Z7229,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u127 Z3166 127),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4466,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z998,Z5367,Z998,Z998⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7312 u24 24) u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3220⟩,⟨⟨(R Z272 u38 38),Z4811,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1180 u88 88),(R Z5733 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2596 49),(R (R Z7555 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3392⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u106 106),(R Z5004 u76 76),(R (R (R Z507 u66 66) u76 76) u106 106),(R (R (R Z507 u66 66) u76 76) u106 106)⟩,⟨(R u90 Z1431 90),Z6723,(R u90 Z1431 90),(R u90 Z1431 90)⟩,(R u63 Z2815 63),Z3649⟩,⟨⟨(R u79 Z744 79),(R Z5176 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,(R Z6988 u94 94),Z1871,Z1871⟩,(R u127 Z3045 127),Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4654 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,Z5417,Z1025,Z1025⟩,⟨(R Z2344 u111 111),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z317 15),(R Z4888 u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1317 90),(R Z5822 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2668 u36 36),Z7627,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3460⟩,⟨⟨(R u44 Z580 44),(R Z5046 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1496 u94 94),(R (R Z6797 u24 24) u88 88),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2870,Z3697⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5216,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u102 Z1960 102),(R (R Z7086 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3093,Z4002⟩⟩,⟨⟨⟨Z149,(R Z4746 u76 76),Z149,Z149⟩,⟨Z1081,Z5501,Z1081,Z1081⟩,⟨(R u112 Z2390 112),(R (R Z7500 u24 24) u88 88),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z374 u24 24),(R Z4925 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1355,Z5856,Z1355,Z1355⟩,⟨Z2700,Z7685,Z2700,Z2700⟩,Z3536⟩,⟨⟨(R u79 Z659 79),Z5073,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6902,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2932 49),Z3765⟩,⟨⟨(R Z889 u26 26),Z5265,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R Z7202 u24 24) u88 88),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,(R u63 Z3127 63),Z4170⟩⟩,⟨⟨⟨Z218,(R Z4777 u106 106),Z218,Z218⟩,⟨(R (R Z1124 u88 88) u94 94),Z5660,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u49 Z2524 49),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3326⟩,⟨⟨(R u65 Z441 65),(R Z4951 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1399,(R (R (R Z6359 u24 24) u88 88) u94 94),Z1399,Z1399⟩,⟨Z2768,(R Z7727 u94 94),Z2768,Z2768⟩,Z3589⟩,⟨⟨Z710,Z5127,Z710,Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6958 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2988 u26 26),Z3823⟩,⟨⟨Z964,Z5305,Z964,Z964⟩,⟨(R u44 Z2140 44),Z7236,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3183,Z4309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4494,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,(R Z5390 u106 106),Z1005,Z1005⟩,⟨(R u44 Z2246 44),(R (R Z7317 u24 24) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u102 Z282 102),Z4848,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1259 u26 26),Z5738,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2621 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3412⟩,⟨⟨(R u15 Z518 15),(R Z5009 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1445 u76 76),(R (R Z6734 u24 24) u88 88),(R Z1445 u76 76),(R Z1445 u76 76)⟩,(R u127 Z2837 127),Z3665⟩,⟨⟨(R u79 Z751 79),Z5190,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1896 u38 38),Z7015,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3056 127),Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4726,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1052,(R Z5447 u106 106),Z1052,Z1052⟩,⟨Z2354,(R (R Z7410 u24 24) u88 88),Z2354,Z2354⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z334 79),(R Z4904 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1324 90),Z5830,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2672 u36 36),(R Z7635 u94 94),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3467⟩,⟨⟨Z618,Z5057,Z618,Z618⟩,⟨Z1503,(R (R Z6803 u24 24) u88 88),Z1503,Z1503⟩,(R Z2884 u24 24),Z3706⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5236,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1970 102),(R (R Z7092 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3108,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4751,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1085,Z5600,Z1085,Z1085⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R Z401 u104 104),(R Z4931 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1364,Z5866,Z1364,Z1364⟩,⟨(R u49 Z2719 49),(R Z7702 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3543⟩,⟨⟨Z689,(R Z5081 u106 106),Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6934,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2947 113),Z3773⟩,⟨⟨Z922,Z5287,Z922,Z922⟩,⟨Z2095,(R (R Z7207 u24 24) u88 88),Z2095,Z2095⟩,(R u127 Z3151 127),Z4202⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4783,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5690 u106 106),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3352⟩,⟨⟨Z455,(R Z4961 u76 76),Z455,Z455⟩,⟨Z1403,(R (R Z6399 u24 24) u88 88),Z1403,Z1403⟩,⟨(R Z2778 u38 38),(R Z7731 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3613⟩,⟨⟨(R Z720 u94 94),Z5136,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1788 u36 36),Z6967,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2992,Z3832⟩,⟨⟨Z969,Z5312,Z969,Z969⟩,⟨(R u44 Z2148 44),(R (R Z7241 u94 94) u104 104),(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3195,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4350,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z978,Z5352,Z978,Z978⟩,⟨(R u44 Z2191 44),Z7291,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3201⟩,⟨⟨Z258,(R Z4792 u106 106),Z258,Z258⟩,⟨(R Z1153 u24 24),(R Z5725 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2543 49),(R (R Z7545 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3366⟩,⟨⟨(R Z480 u26 26),(R (R Z4984 u76 76) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1414,(R Z6639 u104 104),Z1414,Z1414⟩,(R u102 Z2789 102),Z3618⟩,⟨⟨(R u15 Z728 15),Z5146,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1799 100),Z6976,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3018,Z3848⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4534,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1017 u88 88),(R Z5401 u106 106),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R Z7350 u94 94),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u102 Z293 102),Z4856,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u90 Z1267 90),Z5750,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2635 113),(R (R Z7581 u94 94) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3420⟩,⟨⟨(R u79 Z551 79),(R Z5031 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,(R Z6757 u104 104),Z1464,Z1464⟩,(R u127 Z2849 127),Z3686⟩,⟨⟨(R u15 Z763 15),(R Z5201 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1906 102),(R Z7046 u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3071,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4736 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1064,Z5486,Z1064,Z1064⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z7442 u94 94),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z344 79),(R Z4910 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5842 u106 106),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2682,(R Z7641 u94 94),Z2682,Z2682⟩,Z3495⟩,⟨⟨(R u79 Z645 79),Z5065,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1514,Z6814,Z1514,Z1514⟩,(R (R Z2909 u88 88) u104 104),Z3735⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5247,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,(R Z7156 u104 104),Z2016,Z2016⟩,Z3119,Z4126⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4765,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1096,Z5630,Z1096,Z1096⟩,⟨(R u49 Z2509 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3317⟩,⟨⟨Z406,(R Z4939 u76 76),Z406,Z406⟩,⟨Z1382,Z6071,Z1382,Z1382⟩,⟨(R u113 Z2739 113),(R Z7710 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3560⟩,⟨⟨Z694,Z5089,Z694,Z694⟩,⟨(R Z1630 u24 24),(R (R Z6950 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u113 Z2958 113),Z3800⟩,⟨⟨Z949,(R Z5295 u106 106),Z949,Z949⟩,⟨Z2125,(R (R Z7213 u24 24) u88 88),Z2125,Z2125⟩,(R u127 Z3163 127),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4366,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z985,Z5362,Z985,Z985⟩,⟨Z2230,(R (R Z7307 u24 24) u88 88),Z2230,Z2230⟩,Z3211⟩,⟨⟨(R Z269 u38 38),Z4802,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1176 u88 88),Z5730,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2550 49),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3376⟩,⟨⟨(R Z484 u26 26),(R Z4991 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1422 90),(R (R Z6717 u24 24) u88 88),(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R Z2801 u114 114),Z3644⟩,⟨⟨(R u15 Z741 15),Z5171,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 (R u98 Z1848 98) 100),(R Z6984 u94 94),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,(R u63 Z3035 63),Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4547,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1021 u88 88),Z5409,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2318,Z7393,Z2318,Z2318⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z308 15),(R Z4884 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,(R Z5818 u106 106),Z1280,Z1280⟩,⟨Z2652,Z7609,Z2652,Z2652⟩,Z3455⟩,⟨⟨Z567,(R (R Z5040 u76 76) u106 106),Z567,Z567⟩,⟨Z1493,(R (R Z6793 u24 24) u88 88),Z1493,Z1493⟩,Z2860,Z3692⟩,⟨⟨(R u79 Z787 79),Z5207,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 (R u98 Z1956 98) 102),(R (R Z7082 u24 24) u88 88),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,Z3086,Z3982⟩⟩,⟨⟨⟨Z141,(R Z4743 u76 76),Z141,Z141⟩,⟨Z1074,(R Z5492 u106 106),Z1074,Z1074⟩,⟨(R u102 Z2383 102),(R (R Z7497 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u63 Z3271 63)⟩,⟨⟨Z360,(R Z4920 u76 76),Z360,Z360⟩,⟨(R (R u90 Z1340 90) u94 94),(R Z5852 u106 106),(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u100 Z2692 100),Z7666,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3521⟩,⟨⟨(R u79 Z656 79),Z5070,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6881,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2921 49),Z3746⟩,⟨⟨(R Z886 u26 26),Z5260,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R Z2028 u104 104) u111 111),Z7180,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R Z3123 u108 108),Z4142⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4771,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1112,Z5652,Z1112,Z1112⟩,⟨(R u49 Z2515 49),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3321⟩,⟨⟨(R u65 Z434 65),(R (R Z4945 u76 76) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z6219,Z1392,Z1392⟩,⟨Z2753,(R (R Z7716 u94 94) u104 104),Z2753,Z2753⟩,Z3581⟩,⟨⟨Z702,Z5116,Z702,Z702⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z6955 u24 24) u88 88),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,Z2977,Z3814⟩,⟨⟨Z960,Z5300,Z960,Z960⟩,⟨(R (R Z2134 u97 97) u106 106),Z7230,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3175,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,Z5370,Z999,Z999⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R (R Z7313 u24 24) u88 88) u104 104),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R Z3225 u94 94)⟩,⟨⟨(R Z273 u38 38),Z4827,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1181,(R Z5735 u106 106),Z1181,Z1181⟩,⟨(R u49 Z2597 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3395⟩,⟨⟨Z512,(R (R Z5005 u76 76) u106 106),Z512,Z512⟩,⟨(R u90 Z1433 90),(R Z6724 u104 104),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u63 Z2823 63),Z3651⟩,⟨⟨(R u79 Z745 79),(R Z5177 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1892 u38 38),(R Z6989 u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3049 127),Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4661 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1046,(R Z5436 u106 106),Z1046,Z1046⟩,⟨(R Z2345 u111 111),(R (R Z7407 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z320 15),Z4892,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1318 90),Z5826,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2669,Z7628,Z2669,Z2669⟩,Z3462⟩,⟨⟨(R u44 Z581 44),(R Z5048 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1497 u94 94),(R (R Z6798 u24 24) u88 88),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2871,Z3699⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5217,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u102 (R u98 Z1967 98) 102),(R (R Z7087 u24 24) u88 88),(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,Z3099,Z4006⟩⟩,⟨⟨⟨Z152,(R Z4748 u76 76),Z152,Z152⟩,⟨Z1082,Z5506,Z1082,Z1082⟩,⟨(R u102 Z2394 102),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R Z377 u24 24),(R Z4926 u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1356,Z5860,Z1356,Z1356⟩,⟨(R u49 Z2701 49),Z7687,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3538⟩,⟨⟨(R u79 Z660 79),Z5075,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6903 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2940 113),Z3767⟩,⟨⟨(R u90 Z901 90),Z5266,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7203 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u63 Z3128 63),Z4178⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4779,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1125 u88 88),Z5661,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u113 Z2530 113),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3327⟩,⟨⟨(R u65 Z447 65),(R Z4955 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R (R (R Z6373 u24 24) u88 88) u104 104),Z1400,Z1400⟩,⟨(R Z2774 u38 38),(R Z7728 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3591⟩,⟨⟨Z715,Z5130,Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6960 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2989 u26 26),Z3826⟩,⟨⟨Z965,Z5306,Z965,Z965⟩,⟨Z2142,Z7237,Z2142,Z2142⟩,Z3186,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4502,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1010,Z5391,Z1010,Z1010⟩,⟨(R u44 Z2252 44),(R (R Z7318 u24 24) u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u102 Z283 102),Z4851,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1260 u26 26),Z5740,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2622 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3413⟩,⟨⟨(R u15 Z519 15),(R Z5010 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,Z6740,Z1447,Z1447⟩,(R u127 Z2840 127),Z3668⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5191,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u102 Z1899 102),(R Z7020 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3057 127),Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4730,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1053,(R Z5457 u106 106),Z1053,Z1053⟩,⟨Z2355,(R Z7412 u94 94),Z2355,Z2355⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z335 79),(R Z4905 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1328 90),Z5831,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2673 u36 36),(R (R Z7636 u94 94) u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3488⟩,⟨⟨(R u15 Z621 15),Z5058,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,(R (R Z6804 u24 24) u88 88),Z1504,Z1504⟩,Z2886,Z3725⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5240 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z7093 u24 24) u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z3110,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4752,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1086,(R Z5601 u106 106),Z1086,Z1086⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R (R Z7506 u24 24) u88 88),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4932 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1366,Z5999,Z1366,Z1366⟩,⟨(R u113 Z2727 113),(R Z7703 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3553⟩,⟨⟨Z690,Z5082,Z690,Z690⟩,⟨Z1606,(R Z6935 u94 94),Z1606,Z1606⟩,(R u113 Z2952 113),Z3793⟩,⟨⟨Z934,Z5290,Z934,Z934⟩,⟨Z2107,(R (R (R Z7208 u24 24) u88 88) u104 104),Z2107,Z2107⟩,(R u127 Z3152 127),Z4206⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4784,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R Z5691 u106 106),Z1129,Z1129⟩,⟨(R u113 Z2536 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3355⟩,⟨⟨Z459,(R Z4963 u76 76),Z459,Z459⟩,⟨Z1404,(R (R Z6507 u94 94) u104 104),Z1404,Z1404⟩,⟨(R Z2779 u38 38),(R Z7830 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3614⟩,⟨⟨(R Z721 u94 94),Z5137,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1789 u36 36),Z6968,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u90 Z2995 90),Z3842⟩,⟨⟨Z970,(R Z5320 u106 106),Z970,Z970⟩,⟨(R u44 Z2149 44),(R Z7242 u94 94),(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3196,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4358,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,Z5355,Z979,Z979⟩,⟨(R u44 Z2199 44),(R (R Z7293 u24 24) u88 88),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3202⟩,⟨⟨Z261,Z4794,Z261,Z261⟩,⟨(R Z1154 u24 24),Z5726,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2545 49),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3372⟩,⟨⟨Z481,(R Z4988 u76 76),Z481,Z481⟩,⟨(R Z1418 u26 26),(R Z6647 u104 104),(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u102 Z2793 102),Z3619⟩,⟨⟨(R u15 Z730 15),Z5147,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1800 100),Z6978,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u63 Z3024 63),Z3849⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4542,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1018 u88 88),(R Z5402 u106 106),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2295,(R Z7351 u94 94),Z2295,Z2295⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z294 u66 66),Z4857,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u90 Z1268 90),Z5751,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2636 113),(R Z7585 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3434⟩,⟨⟨(R u79 Z555 79),(R Z5033 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1465,(R (R Z6765 u24 24) u88 88),Z1465,Z1465⟩,(R u127 Z2850 127),Z3688⟩,⟨⟨(R u15 Z764 15),Z5202,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1917,(R (R Z7054 u24 24) u88 88),Z1917,Z1917⟩,Z3073,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4738 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1070,(R Z5488 u106 106),Z1070,Z1070⟩,⟨(R u112 Z2377 112),(R (R Z7489 u24 24) u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z4914 u76 76) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z5844 u106 106),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u100 Z2683 100),(R Z7642 u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3496⟩,⟨⟨(R u79 Z646 79),(R Z5066 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1515,(R (R Z6832 u94 94) u104 104),Z1515,Z1515⟩,(R (R Z2910 u88 88) u104 104),Z3738⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5251 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2024 u104 104) u111 111),Z7159,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R Z3120 u108 108),Z4127⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4767,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1100 u24 24),(R Z5635 u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u49 Z2510 49),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3318⟩,⟨⟨(R u1 Z414 1),(R Z4940 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z6087,Z1388,Z1388⟩,⟨(R u113 Z2744 113),(R (R Z7712 u94 94) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3572⟩,⟨⟨Z695,(R Z5095 u106 106),Z695,Z695⟩,⟨(R Z1631 u24 24),(R (R Z6951 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2961,Z3810⟩,⟨⟨Z950,(R Z5296 u106 106),Z950,Z950⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z7214 u24 24) u88 88),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u127 Z3164 127),Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4426,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,Z5365,Z986,Z986⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7308 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3214⟩,⟨⟨(R Z270 u38 38),(R Z4806 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1177 u88 88),Z5731,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2594,(R (R (R Z7551 u24 24) u88 88) u104 104),Z2594,Z2594⟩,Z3378⟩,⟨⟨(R Z485 u26 26),(R (R Z4995 u76 76) u106 106),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1424 90),Z6718,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2806,Z3645⟩,⟨⟨(R u79 Z742 79),(R Z5172 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 (R u98 Z1860 98) 100),(R (R Z6985 u94 94) u104 104),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,(R u63 Z3036 63),Z3864⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4550,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1022 u88 88),Z5415,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2319,(R (R Z7399 u24 24) u88 88),Z2319,Z2319⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z309 15),(R Z4886 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,(R Z5820 u106 106),Z1287,Z1287⟩,⟨Z2658,Z7610,Z2658,Z2658⟩,Z3456⟩,⟨⟨Z576,(R (R Z5041 u76 76) u106 106),Z576,Z576⟩,⟨(R Z1494 u94 94),(R (R Z6794 u24 24) u88 88),(R Z1494 u94 94),(R Z1494 u94 94)⟩,Z2862,Z3694⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5214,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R (R Z7083 u24 24) u88 88),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,(R u44 Z3087 44),Z3986⟩⟩,⟨⟨⟨Z146,(R (R Z4744 u76 76) u106 106),Z146,Z146⟩,⟨Z1075,(R Z5493 u106 106),Z1075,Z1075⟩,⟨(R u112 (R u102 Z2388 102) 112),(R (R Z7498 u24 24) u88 88),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,(R u63 Z3273 63)⟩,⟨⟨Z366,(R Z4921 u76 76),Z366,Z366⟩,⟨Z1341,Z5854,Z1341,Z1341⟩,⟨(R u100 Z2693 100),Z7683,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3522⟩,⟨⟨(R u79 Z657 79),Z5071,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6884,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2927 49),Z3756⟩,⟨⟨Z887,(R Z5261 u106 106),Z887,Z887⟩,⟨Z2040,(R (R Z7188 u24 24) u88 88),Z2040,Z2040⟩,Z3124,Z4146⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4772,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1121,Z5655,Z1121,Z1121⟩,⟨(R u49 Z2518 49),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3324⟩,⟨⟨(R u65 Z437 65),(R Z4949 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,(R (R Z6354 u24 24) u88 88),Z1393,Z1393⟩,⟨Z2755,(R Z7720 u94 94),Z2755,Z2755⟩,Z3586⟩,⟨⟨Z704,(R Z5120 u106 106),Z704,Z704⟩,⟨(R Z1657 u88 88),(R (R Z6956 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2986,Z3816⟩,⟨⟨Z961,Z5301,Z961,Z961⟩,⟨(R u44 Z2137 44),(R Z7231 u104 104),(R u44 Z2137 44),(R u44 Z2137 44)⟩,Z3177,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4482,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1000,Z5371,Z1000,Z1000⟩,⟨(R Z2241 u111 111),(R (R Z7314 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u102 Z277 102),Z4836,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1235,(R Z5736 u106 106),Z1235,Z1235⟩,⟨(R u49 Z2598 49),(R (R Z7561 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3397⟩,⟨⟨(R u15 Z513 15),(R Z5006 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1435 90),Z6727,(R u90 Z1435 90),(R u90 Z1435 90)⟩,(R u63 Z2826 63),Z3661⟩,⟨⟨(R u79 Z747 79),Z5178,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),(R Z6990 u94 94),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3050 127),Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4670 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,Z5437,Z1048,Z1048⟩,⟨(R Z2347 u111 111),(R (R Z7408 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z328 79),Z4901,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1322 90),Z5827,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2670 u36 36),Z7630,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3464⟩,⟨⟨(R u44 Z585 44),(R Z5054 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1499,(R (R (R Z6799 u24 24) u88 88) u104 104),Z1499,Z1499⟩,(R Z2881 u24 24),Z3703⟩,⟨⟨Z811,Z5220,Z811,Z811⟩,⟨(R u102 (R u98 Z1968 98) 102),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,Z3101,(R Z4058 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4749 u76 76),Z158,Z158⟩,⟨Z1083,Z5507,Z1083,Z1083⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7503 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z378 u24 24),(R Z4929 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1357,Z5861,Z1357,Z1357⟩,⟨(R u49 Z2706 49),(R (R Z7698 u94 94) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3540⟩,⟨⟨Z676,Z5077,Z676,Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6906 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2943 113),Z3769⟩,⟨⟨(R (R Z913 u66 66) u114 114),Z5267,(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨Z2083,(R (R (R Z7204 u24 24) u88 88) u94 94),Z2083,Z2083⟩,(R u63 Z3137 63),Z4186⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4781,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5662,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u113 Z2531 113),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3328⟩,⟨⟨(R u65 Z450 65),(R Z4958 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R (R (R Z6375 u24 24) u88 88) u104 104),Z1401,Z1401⟩,⟨(R Z2776 u38 38),(R Z7729 u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3594⟩,⟨⟨(R Z718 u94 94),(R Z5131 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1765,Z6963,Z1765,Z1765⟩,(R Z2990 u26 26),Z3829⟩,⟨⟨Z966,Z5310,Z966,Z966⟩,⟨Z2143,(R Z7239 u94 94),Z2143,Z2143⟩,Z3189,Z4311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1011,Z5395,Z1011,Z1011⟩,⟨(R u44 Z2258 44),(R (R Z7319 u24 24) u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u63 Z3232 63)⟩,⟨⟨Z287,(R Z4852 u106 106),Z287,Z287⟩,⟨(R u90 Z1262 90),Z5741,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2623 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3415⟩,⟨⟨(R u15 Z530 15),(R Z5011 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1452,(R Z6741 u104 104),Z1452,Z1452⟩,(R u127 Z2841 127),Z3670⟩,⟨⟨(R u15 Z759 15),Z5192,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1900 102),Z7031,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3061 127),Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4733 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1057,Z5458,Z1057,Z1057⟩,⟨Z2358,(R Z7423 u94 94),Z2358,Z2358⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z340 79),(R Z4906 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1329 90),Z5835,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u100 Z2679 100),(R Z7637 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3489⟩,⟨⟨(R u15 Z622 15),Z5060,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1508,(R (R Z6805 u24 24) u88 88),Z1508,Z1508⟩,Z2896,Z3727⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5244,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1978,(R (R Z7094 u24 24) u88 88),Z1978,Z1978⟩,Z3112,Z4121⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4756,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1093,Z5605,Z1093,Z1093⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R (R Z7508 u24 24) u88 88),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4934 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1369,Z6015,Z1369,Z1369⟩,⟨(R u113 Z2731 113),(R (R Z7705 u94 94) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3555⟩,⟨⟨Z691,Z5085,Z691,Z691⟩,⟨(R Z1627 u24 24),(R (R Z6946 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2953 113),Z3794⟩,⟨⟨Z935,Z5291,Z935,Z935⟩,⟨Z2108,(R (R Z7209 u24 24) u88 88),Z2108,Z2108⟩,(R u127 Z3153 127),Z4210⟩⟩,⟨⟨⟨Z244,Z4786,Z244,Z244⟩,⟨Z1141,(R Z5692 u106 106),Z1141,Z1141⟩,⟨(R u113 Z2538 113),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3357⟩,⟨⟨Z460,(R Z4965 u76 76),Z460,Z460⟩,⟨Z1411,Z6571,Z1411,Z1411⟩,⟨(R u102 Z2782 102),Z7839,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3615⟩,⟨⟨(R Z722 u94 94),Z5140,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1796 100),Z6969,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u90 Z2998 90),Z3843⟩,⟨⟨Z972,Z5341,Z972,Z972⟩,⟨(R u44 Z2152 44),(R Z7244 u94 94),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3197,(R Z4341 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4361,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R Z5356 u106 106),Z980,Z980⟩,⟨Z2205,(R Z7296 u94 94),Z2205,Z2205⟩,Z3203⟩,⟨⟨Z264,Z4797,Z264,Z264⟩,⟨Z1168,Z5727,Z1168,Z1168⟩,⟨(R u49 Z2546 49),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3373⟩,⟨⟨(R Z482 u26 26),(R Z4989 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1420 u26 26),Z6713,(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R u102 Z2795 102),Z3620⟩,⟨⟨(R u15 Z732 15),(R Z5165 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1817 u97 97),Z6979,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u63 Z3025 63),Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4545,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1019 u88 88),Z5405,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2300,Z7371,Z2300,Z2300⟩,(R u63 Z3241 63)⟩,⟨⟨Z300,Z4858,Z300,Z300⟩,⟨(R u90 Z1271 90),Z5752,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2645,(R Z7586 u94 94),Z2645,Z2645⟩,Z3451⟩,⟨⟨(R u79 Z556 79),(R Z5034 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,(R Z6768 u94 94),Z1470,Z1470⟩,(R u127 Z2852 127),Z3690⟩,⟨⟨(R u15 Z766 15),Z5205,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1923 u97 97),Z7065,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z3082,Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4739 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1071,(R Z5489 u106 106),Z1071,Z1071⟩,⟨(R u112 Z2378 112),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u63 Z3268 63)⟩,⟨⟨Z353,(R Z4918 u76 76),Z353,Z353⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5850 u106 106),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u100 Z2690 100),Z7664,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3498⟩,⟨⟨(R u79 Z647 79),Z5067,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,(R Z6836 u94 94),Z1516,Z1516⟩,(R (R Z2911 u88 88) u104 104),Z3739⟩,⟨⟨Z864,Z5255,Z864,Z864⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7174 u24 24) u88 88),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R Z3121 u108 108),Z4130⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4768,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,⟨Z1108,(R Z5636 u106 106),Z1108,Z1108⟩,⟨(R u49 Z2511 49),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3319⟩,⟨⟨(R u1 Z415 1),(R Z4941 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z6159,Z1389,Z1389⟩,⟨(R u113 Z2745 113),(R (R Z7714 u94 94) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3575⟩,⟨⟨Z696,Z5099,Z696,Z696⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R (R Z6952 u24 24) u88 88) u104 104),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,Z2965,Z3811⟩,⟨⟨Z951,(R Z5297 u106 106),Z951,Z951⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7227 u94 94),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3165 127),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4450,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z990,(R Z5366 u106 106),Z990,Z990⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R (R Z7309 u24 24) u88 88) u94 94),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3217⟩,⟨⟨(R Z271 u38 38),Z4810,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1179 u88 88),(R Z5732 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2595 49),(R (R Z7554 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3380⟩,⟨⟨(R u90 Z491 90),(R Z5001 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1429,(R Z6720 u94 94),Z1429,Z1429⟩,(R u63 Z2814 63),Z3647⟩,⟨⟨(R u79 Z743 79),(R Z5175 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z6986 u94 94),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,(R u63 Z3037 63),Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4622 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,Z5416,Z1023,Z1023⟩,⟨Z2327,(R (R (R Z7400 u24 24) u88 88) u94 94),Z2327,Z2327⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z314 15),(R Z4887 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1316 90),(R Z5821 u106 106),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2665,(R Z7614 u104 104),Z2665,Z2665⟩,Z3458⟩,⟨⟨Z579,(R Z5042 u76 76),Z579,Z579⟩,⟨(R Z1495 u94 94),(R (R (R Z6795 u24 24) u88 88) u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2865,Z3696⟩,⟨⟨(R u79 Z792 79),(R Z5215 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1959 102),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u44 Z3091 44),Z3990⟩⟩,⟨⟨⟨Z147,(R Z4745 u76 76),Z147,Z147⟩,⟨Z1076,Z5500,Z1076,Z1076⟩,⟨(R u112 (R u102 Z2389 102) 112),(R (R Z7499 u24 24) u88 88),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,(R u127 Z3291 127)⟩,⟨⟨Z371,(R Z4924 u76 76),Z371,Z371⟩,⟨Z1343,Z5855,Z1343,Z1343⟩,⟨(R Z2695 u114 114),Z7684,(R Z2695 u114 114),(R Z2695 u114 114)⟩,Z3528⟩,⟨⟨(R u79 Z658 79),Z5072,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6887 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2930 49),Z3763⟩,⟨⟨(R Z888 u26 26),Z5262,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z7191 u94 94),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,(R u63 Z3125 63),Z4158⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4773,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5656 u106 106),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u49 Z2519 49),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3325⟩,⟨⟨(R u65 Z440 65),(R Z4950 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z6355 u24 24) u88 88),Z1394,Z1394⟩,⟨Z2764,(R Z7721 u94 94),Z2764,Z2764⟩,Z3587⟩,⟨⟨Z708,Z5125,Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6957 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2987 u26 26),Z3817⟩,⟨⟨Z963,Z5304,Z963,Z963⟩,⟨(R u44 Z2139 44),Z7235,(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3182,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4486 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,Z5372,Z1004,Z1004⟩,⟨(R u44 Z2245 44),(R (R Z7316 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R Z3227 u94 94)⟩,⟨⟨Z281,Z4838,Z281,Z281⟩,⟨(R Z1256 u26 26),(R Z5737 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2610 49),(R (R Z7562 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3399⟩,⟨⟨(R u15 Z517 15),(R Z5007 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1438,Z6731,Z1438,Z1438⟩,(R u127 Z2834 127),Z3663⟩,⟨⟨(R u79 Z748 79),Z5184,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),Z7012,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3051 127),Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4706,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1051,Z5440,Z1051,Z1051⟩,⟨Z2348,(R (R Z7409 u24 24) u88 88),Z2348,Z2348⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z331 79),Z4902,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1323 90),Z5829,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2671 u36 36),(R Z7634 u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3465⟩,⟨⟨Z586,(R Z5056 u76 76),Z586,Z586⟩,⟨Z1502,(R (R Z6802 u24 24) u88 88),Z1502,Z1502⟩,(R Z2883 u24 24),Z3704⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5221,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 (R u98 Z1969 98) 102),(R (R Z7091 u24 24) u88 88),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,Z3106,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4750 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1084,Z5508,Z1084,Z1084⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7504 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨Z380,(R (R Z4930 u76 76) u106 106),Z380,Z380⟩,⟨Z1361,Z5862,Z1361,Z1361⟩,⟨(R u49 Z2707 49),(R Z7699 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3542⟩,⟨⟨Z688,Z5080,Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6932 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2946 113),Z3771⟩,⟨⟨Z917,(R Z5285 u106 106),Z917,Z917⟩,⟨Z2084,(R (R Z7206 u24 24) u88 88),Z2084,Z2084⟩,(R u63 Z3140 63),Z4190⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4782,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1127 u94 94),Z5686,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u113 Z2533 113),(R (R Z7533 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3351⟩,⟨⟨(R u65 Z452 65),(R (R Z4959 u76 76) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,(R (R Z6395 u24 24) u88 88),Z1402,Z1402⟩,⟨(R Z2777 u38 38),(R Z7730 u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3595⟩,⟨⟨Z719,Z5135,Z719,Z719⟩,⟨(R Z1786 u36 36),(R Z6964 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2991 u26 26),Z3830⟩,⟨⟨Z967,Z5311,Z967,Z967⟩,⟨Z2146,(R Z7240 u94 94),Z2146,Z2146⟩,Z3194,Z4318⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4522,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1012,Z5396,Z1012,Z1012⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z7324,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u102 Z288 102),Z4853,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1264 90),Z5742,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2624 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3417⟩,⟨⟨(R u15 Z531 15),(R (R Z5029 u76 76) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1453,(R (R Z6750 u24 24) u88 88),Z1453,Z1453⟩,(R u127 Z2846 127),Z3680⟩,⟨⟨(R u15 Z760 15),Z5195,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1901 102),Z7032,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3062 127),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4734 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1058,Z5462,Z1058,Z1058⟩,⟨Z2367,(R Z7436 u94 94),Z2367,Z2367⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u79 Z341 79),(R Z4908 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1330 90),(R Z5838 u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2680,(R Z7639 u94 94),Z2680,Z2680⟩,Z3491⟩,⟨⟨(R u15 Z630 15),Z5061,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1509,(R Z6807 u94 94),Z1509,Z1509⟩,(R Z2906 u104 104),Z3729⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5245,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2001,Z7099,Z2001,Z2001⟩,Z3115,Z4122⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4757,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1094,Z5606,Z1094,Z1094⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z7509 u24 24) u88 88),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4935 u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1371,(R (R Z6045 u24 24) u88 88),Z1371,Z1371⟩,⟨(R u113 Z2732 113),(R Z7706 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3557⟩,⟨⟨Z692,Z5086,Z692,Z692⟩,⟨(R Z1628 u24 24),(R (R Z6947 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u113 Z2955 113),Z3795⟩,⟨⟨Z941,(R Z5292 u106 106),Z941,Z941⟩,⟨Z2121,(R (R Z7211 u24 24) u88 88),Z2121,Z2121⟩,(R u127 Z3154 127),Z4234⟩⟩,⟨⟨⟨Z247,Z4787,Z247,Z247⟩,⟨Z1142,Z5706,Z1142,Z1142⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R Z7543 u24 24) u88 88),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3359⟩,⟨⟨Z470,(R Z4980 u76 76),Z470,Z470⟩,⟨Z1412,Z6587,Z1412,Z1412⟩,⟨(R u102 Z2787 102),Z7852,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3616⟩,⟨⟨(R Z723 u94 94),(R Z5141 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1797 100),Z6973,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u90 Z3004 90),Z3845⟩,⟨⟨Z973,Z5350,Z973,Z973⟩,⟨Z2155,(R Z7245 u94 94),Z2155,Z2155⟩,Z3199,(R Z4342 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22916 ok22916)
