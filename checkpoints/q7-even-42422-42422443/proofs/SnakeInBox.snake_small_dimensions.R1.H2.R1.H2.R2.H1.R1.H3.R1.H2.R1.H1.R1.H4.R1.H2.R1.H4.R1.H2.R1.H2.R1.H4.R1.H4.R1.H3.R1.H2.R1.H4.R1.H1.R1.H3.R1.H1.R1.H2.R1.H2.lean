import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s29658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 111063291478076) (lf 57349)) (node (lf 90068884478223274941366282) (lf 9298059812248247402512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688525) (lf 7896107279136445759534) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248952557) (lf 76969572139016) (lf 17248952557) (lf 17248952557))) (node (node (lf 24740957921293) (lf 3252619) (lf 1099008059235991656) (lf 24740957921293)) (node (lf 1482805) (lf 7527109335172172431384) (lf 1482805) (lf 1482805)) (node (lf 1098999269451923604) (lf 7600923349557583544374) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8255135803) (lf 9395552268) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182836931262867980292) (lf 123158389325868) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738222026805) (lf 918833285130780700) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827035) (lf 8265123241897275113548) (lf 1827035) (lf 1827035)) (node (lf 1056893) (lf 846758097833099284) (lf 1056893) (lf 1056893))) (node (node (lf 85835946946058649289785356) (lf 8264825971336519286800) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13758931077) (lf 1008905279020367916) (lf 13758931077) (lf 13758931077)) (node (lf 7181262891) (lf 105015306682418) (lf 7181262891) (lf 7181262891)) (node (lf 3490077) (lf 909820589123387434) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3227987) (lf 9003074060844199149628) (lf 1089541)) (node (lf 1351112876580225036) (lf 1008889885857382424) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 130305886822541) (lf 7084369478396991160372) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 1062930883167813640) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973575) (lf 3383707) (lf 1140973575) (lf 1140973575)) (node (lf 16443154611) (lf 8043681219631762702360) (lf 16443154611) (lf 16443154611)) (node (lf 5973401625) (lf 8265042167208377647162) (lf 5973401625) (lf 5973401625)) (node (lf 68726792364093) (lf 909804095509299212) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691175943) (lf 900827140072210486) (lf 3691175943) (lf 3691175943)) (node (lf 33538661785629) (lf 1080966172666970140) (lf 33538661785629) (lf 33538661785629)) (node (lf 876645) (lf 122607492284424) (lf 876645) (lf 876645)) (node (lf 1157563658807279808) (lf 134150351650836) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1319063) (lf 819734300642869264) (lf 1319063) (lf 1319063)) (node (lf 7896134315035445444742) (lf 918839882200645676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930637) (lf 134153237332024) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326251) (lf 882803390479368242) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 1062957271447437380) (lf 4765048839)) (node (lf 1433745) (lf 6641611576436974796824) (lf 1433745) (lf 1433745)) (node (lf 999912930287337614) (lf 8265006135112823734324) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 974903) (lf 12616957960) (lf 974903) (lf 974903))) (node (node (lf 18143082815497) (lf 878297595049787416) (lf 18143082815497) (lf 18143082815497)) (node (lf 135252682399894) (lf 9298140881439586730008) (lf 135252682399894) (lf 135252682399894)) (node (lf 9224371956933029609626) (lf 8043699256020504772672) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 7305793435686459179020) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 48932092846101) (lf 1080973869248479299) (lf 48932092846101) (lf 48932092846101)) (node (lf 516143) (lf 981896874993221660) (lf 516143) (lf 516143)) (node (lf 1089999768121016514) (lf 12818939916) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3178761) (lf 1062952873400696870) (lf 3178761) (lf 3178761))) (node (node (lf 4362346525) (lf 8855220860888101011472) (lf 4362346525) (lf 4362346525)) (node (lf 13490503876) (lf 1080977167783411756) (lf 13490503876) (lf 13490503876)) (node (lf 1080994218402152652) (lf 1098986074036666436) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3424565) (lf 13153894456) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5033517067) (lf 3309933) (lf 1062960569982320714) (lf 5033517067)) (node (lf 92484965266054652776169490) (lf 7896017195049270280216) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 133605092909203) (lf 8043708256622689763380) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852466233) (lf 129749620555784) (lf 7852466233) (lf 7852466233))) (node (node (lf 10134659219) (lf 109964249595932) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 138546786959388) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890977997) (lf 8265069196502723313736) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105595) (lf 134149814779916) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 1135024766928781398) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 900815587817930796) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 105014769418282) (lf 7449927719) (lf 7449927719)) (node (lf 3522835) (lf 11408965674) (lf 3522835) (lf 3522835))) (node (node (lf 417827) (lf 8855256889685120040976) (lf 417827) (lf 417827)) (node (lf 129206509478091) (lf 8264952088618760306734) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 15839256684) (lf 16040943823) (lf 16040943823)) (node (lf 3440961) (lf 115455700910136) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548869) (lf 3195211) (lf 12617187388) (lf 548869)) (node (lf 129205167055019) (lf 9298167898639304491024) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551661581) (lf 9298059828740921819182) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896979) (lf 9395339272) (lf 7986896979) (lf 7986896979))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325524299827) (lf 8855274908481676066840) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151126) (lf 9298023804341949300790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 1098955282677284876) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147925139) (lf 900827139535339566) (lf 12147925139) (lf 12147925139)) (node (lf 33539064504365) (lf 1008905279020367900) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555800609) (lf 9298167931624653324364) (lf 53332555800609) (lf 53332555800609)) (node (lf 1056881) (lf 7231970434992514236436) (lf 1056881) (lf 1056881))) (node (node (lf 270363) (lf 783705503086903312) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 900819985864507436) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726059) (lf 107764957872184) (lf 15906726059) (lf 15906726059)) (node (lf 3473695) (lf 93465468403754) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 111063828348996) (lf 1409392645)) (node (lf 1433647) (lf 810731499300421656) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 7084387492795500675124) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389566517) (lf 882798990016725000) (lf 8389566517) (lf 8389566517))) (node (node (lf 5301723143) (lf 3539327) (lf 5301723143) (lf 5301723143)) (node (lf 16443154581) (lf 7600977376260437671960) (lf 16443154581) (lf 16443154581)) (node (lf 5973286937) (lf 8265060181606887161914) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672121417788) (lf 76972793724940) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282175639) (lf 1135014320695902262) (lf 12282175639) (lf 12282175639)) (node (lf 106115557187765) (lf 1008911876090232860) (lf 106115557187765) (lf 106115557187765)) (node (lf 942115) (lf 122608700391432) (lf 942115) (lf 942115)) (node (lf 3219847) (lf 846770192460890150) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 918813493921415184) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 1080969471201902636) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 12819333180) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506477) (lf 129754318340146) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13745036271623) (lf 3539297) (lf 13288276038) (lf 13745036271623)) (node (lf 16174669969) (lf 7379481339386699038744) (lf 16174669969) (lf 16174669969)) (node (lf 1728595) (lf 7600959377255090946100) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 1062952873400696840) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971768328) (lf 900827138058944536) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953558553) (lf 95660598984732) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057755) (lf 8855365002464456196160) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 882782499758440460) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84628054252200188107210760) (lf 1135017070347386952) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564847) (lf 981897974504865820) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 105013293023252) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 108857557303334) (lf 3293449) (lf 3293449))) (node (node (lf 6509830169) (lf 7084360451406527102992) (lf 6509830169) (lf 6509830169)) (node (lf 1646790) (lf 1080983764853276716) (lf 1646790) (lf 1646790)) (node (lf 1957999) (lf 14966931530) (lf 1957999) (lf 1957999)) (node (lf 3522871) (lf 1062957271447273528) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13624254603) (lf 3408241) (lf 15838576728) (lf 13624254603)) (node (lf 100617462112403) (lf 9297969744653746339864) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832787605) (lf 8043744285419708792884) (lf 14832787605) (lf 14832787605)) (node (lf 13872528069060857757784) (lf 134148204068872) (lf 13872528069060857757784) (lf 13872528069060857757784))) (node (node (lf 12013723795) (lf 95660598984739) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 864786790262095900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766861) (lf 8855401035659521736776) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105535) (lf 1062926485121859596) (lf 2105535) (lf 2105535))) (node (node (lf 85232590957988797898440714) (lf 684626310076760080) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1663171) (lf 981880382318559276) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 1004413778987139114) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 1098971775351849002) (lf 3277077) (lf 3277077))) (node (node (lf 15302295684) (lf 9297996761853464100880) (lf 15302295684) (lf 15302295684)) (node (lf 129207314800843) (lf 8855256906177794457646) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 16375513183) (lf 16040714415) (lf 16040714415)) (node (lf 3547567) (lf 1062970465587003448) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 134153036005436) (lf 1204357)) (node (lf 128655344124075) (lf 819738698689249304) (lf 128655344124075) (lf 128655344124075)) (node (lf 12249124504285601103884) (lf 8265069182209072152622) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577896691) (lf 76972793364488) (lf 16577896691) (lf 16577896691))) (node (node (lf 79174300680324) (lf 3219847) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325255864341) (lf 7600923333064909127704) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917328870719638) (lf 8043699250522946633782) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 765688909446594572) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147925125) (lf 1080959575597277230) (lf 12147925125) (lf 12147925125)) (node (lf 68723570860077) (lf 900819985864507420) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695200) (lf 8855446079352376918102) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969217) (lf 846758099712180244) (lf 8657969217) (lf 8657969217))) (node (node (lf 221207) (lf 864770297587531792) (lf 221207) (lf 221207)) (node (lf 127007486189767) (lf 1135007169977434156) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772246187) (lf 778296) (lf 15772246187) (lf 15772246187)) (node (lf 3211559) (lf 882803388063350834) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155205) (lf 3359067) (lf 13154058308) (lf 1155205)) (node (lf 11142328850567594852366) (lf 900803493190008856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1695823) (lf 8264979113515059462196) (lf 1695823) (lf 1695823)) (node (lf 16443662517) (lf 93465468026888) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892722831) (lf 900827137522073616) (lf 13892722831) (lf 13892722831)) (node (lf 30239992635415) (lf 8855355973274968883224) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626206978123) (lf 9298239979323086733370) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245757) (lf 7305757406889440149516) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 900827140743299136) (lf 12282159239) (lf 12282159239)) (node (lf 105565801365684) (lf 927851479636181020) (lf 105565801365684) (lf 105565801365684)) (node (lf 1990885) (lf 129755190755336) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 458790) (lf 3285391) (lf 3285391))) (node (node (lf 1564823) (lf 1134986279256424464) (lf 1564823) (lf 1564823)) (node (lf 48933166964745) (lf 1008916274136809516) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091627) (lf 1004413780731969604) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506479) (lf 12616958008) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9739988966106397196292) (lf 3260771) (lf 1062958370959196230) (lf 9739988966106397196292)) (node (lf 16174817425) (lf 8855220865286147522584) (lf 16174817425) (lf 16174817425)) (node (lf 12470404365078690807826) (lf 8855337974269622157364) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577650871) (lf 13288128520) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 981891931351760920) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 105557411594268) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605853) (lf 9298167925027583557696) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 8707754992490189996044) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 87971199107220) (lf 1008918479804039244) (lf 87971199107220) (lf 87971199107220)) (node (lf 96718788228421268288241696) (lf 1008926169741606940) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443613413) (lf 12819005460) (lf 16443613413) (lf 16443613413)) (node (lf 3260685) (lf 16375513126) (lf 3260685) (lf 3260685))) (node (node (lf 10805780625) (lf 7896017190651223769104) (lf 10805780625) (lf 10805780625)) (node (lf 58829979639883) (lf 1135039055815114796) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 14966997074) (lf 7584210991) (lf 7584210991)) (node (lf 3391803) (lf 111057654333496) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624369291) (lf 3506545) (lf 15838576744) (lf 13624369291)) (node (lf 102816619585683) (lf 7527091320773662916632) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482309) (lf 8265123228703135580212) (lf 16443482309) (lf 16443482309)) (node (lf 13872528069060052320312) (lf 7231790286609372577804) (lf 13872528069060052320312) (lf 13872528069060052320312))) (node (node (lf 1220629) (lf 109955994976291) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 981880382318559260) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353229) (lf 9298140907827865796680) (lf 16980353229) (lf 16980353229)) (node (lf 2056383) (lf 1098955282677825548) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 6715299469142098378768) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 819754091852234796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584161865) (lf 1062954526829281322) (lf 7584161865) (lf 7584161865)) (node (lf 3473689) (lf 846770195413827626) (lf 3473689) (lf 3473689))) (node (node (lf 10847144912192639614982) (lf 8855301925681393827856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634004080183119200394) (lf 9297996778346138517550) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 70926084186217) (lf 12818645080) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260741) (lf 7305793462074738245692) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 1098981670956761148) (lf 1204363)) (node (lf 33538124898317) (lf 918817891967795224) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793849485) (lf 9298140893534214635566) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880275) (lf 846758097832804360) (lf 16577880275) (lf 16577880275))) (node (node (lf 112159649513604) (lf 3473789) (lf 112159649513604) (lf 112159649513604)) (node (lf 12685058227) (lf 9298023787849274884120) (lf 12685058227) (lf 12685058227)) (node (lf 6510288983) (lf 8265006138411358617658) (lf 6510288983) (lf 6510288983)) (node (lf 70926889558125) (lf 801717706465624076) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910023) (lf 900818886352986164) (lf 1677910023) (lf 1677910023)) (node (lf 68723839311925) (lf 864793387331960860) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564941984) (lf 9298240000213807661152) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050817) (lf 9932832788) (lf 17249050817) (lf 17249050817))) (node (node (lf 516111) (lf 1080943082922541072) (lf 516111) (lf 516111)) (node (lf 127008023109831) (lf 1008908577555300396) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722712109) (lf 12818513976) (lf 62129722712109) (lf 62129722712109)) (node (lf 3162411) (lf 846774592386596914) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1613957) (lf 3244381) (lf 134153572876356) (lf 1613957)) (node (lf 16040452239) (lf 981868287690637336) (lf 16040452239) (lf 16040452239)) (node (lf 12322920488879339913230) (lf 7527136372163099492404) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135041812513980596) (lf 458760) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892706439) (lf 83567380234264) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730988573316399126) (lf 8855401009271242670104) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825607806998102042) (lf 8043681241621995257920) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719069) (lf 8117414146134136815628) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 13745439023113) (lf 963880284506996808) (lf 13745439023113) (lf 13745439023113)) (node (lf 138551351550132) (lf 1080973869248479260) (lf 138551351550132) (lf 138551351550132)) (node (lf 1892547) (lf 122604942196748) (lf 1892547) (lf 1892547)) (node (lf 3416479) (lf 12616957990) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627507527822) (lf 7379481334988652527632) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259970569) (lf 981896874993221676) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091597) (lf 945863686705791044) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227955) (lf 103361072824376) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1812045835) (lf 3211625) (lf 13556842570) (lf 1812045835)) (node (lf 30240126951443) (lf 7084360455804573614104) (lf 30240126951443) (lf 30240126951443)) (node (lf 16309215443) (lf 8265060178308352278580) (lf 16309215443) (lf 16309215443)) (node (lf 7986815033) (lf 851976) (lf 7986815033) (lf 7986815033))) (node (node (lf 5570207763) (lf 1135014318682636312) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 117653515894812) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 8265060189303468556360) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007735) (lf 9395961868) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 1008919579315667022) (lf 1269787) (lf 1269787)) (node (lf 17248559293) (lf 1135039055815114780) (lf 17248559293) (lf 17248559293)) (node (lf 2007269) (lf 105013293416468) (lf 2007269) (lf 2007269)) (node (lf 3440913) (lf 1099008059235991590) (lf 3440913) (lf 3440913))) (node (node (lf 15100813457) (lf 9297969740255699828752) (lf 15100813457) (lf 15100813457)) (node (lf 99740291179273090748661770) (lf 7527082325669036064814) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 14967079004) (lf 16175194347) (lf 16175194347)) (node (lf 3522875) (lf 14764703800) (lf 3522875) (lf 3522875)))) (node (node (node (lf 15944059559947) (lf 3228021) (lf 129749620686936) (lf 15944059559947)) (node (lf 1089973376620331187) (lf 8855256894083166552088) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 134155184259268) (lf 9298167918430513791028) (lf 134155184259268) (lf 134155184259268)) (node (lf 8389615707) (lf 8707529812508821061644) (lf 8389615707) (lf 8389615707))) (node (node (lf 83417800140907063963435012) (lf 112155286855724) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150620029082) (lf 819754091852234780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 8043708269816829296716) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 765693304271880212) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 7526956208386795044880) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907840344261) (lf 918833285130780716) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742795) (lf 882810542271004722) (lf 7315742795) (lf 7315742795)) (node (lf 3375389) (lf 882798991359115306) (lf 3375389) (lf 3375389))) (node (node (lf 58827831877675) (lf 7896107262643771342864) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132458688581) (lf 8265006131814288850990) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723052) (lf 134153237332072) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3211591) (lf 882808888037507132) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 7748542341442337062972) (lf 90117)) (node (lf 90068884532266470469812234) (lf 8265060158517142978576) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551710733) (lf 8043681231726390607918) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753663541484) (lf 846753699786227720) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 42333143965709) (lf 3375481) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579221) (lf 7896044216647034552344) (lf 31339638579221) (lf 31339638579221)) (node (lf 134155184144532) (lf 8043645207327418089526) (lf 134155184144532) (lf 134155184144532)) (node (lf 16980599027) (lf 76971719835660) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931263069331460) (lf 131948911886371) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35738222026797) (lf 927840484519739420) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827031) (lf 8855419052257054507084) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 9932570644) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127537679366701088780) (lf 8855121781696298680336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8412634141899923931268) (lf 1080962874132037676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 1062954527366152242) (lf 16040960235) (lf 16040960235)) (node (lf 3522845) (lf 11409227818) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3277139) (lf 7453376426261984362564) (lf 872488965)) (node (lf 1351139264859291660) (lf 1080947480969052184) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 130306960629901) (lf 7379517383576880857140) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224480056519836713138) (lf 6979633160) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 3408255) (lf 3154255887) (lf 3154255887)) (node (lf 134702322573461) (lf 8265042148516679974936) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288969) (lf 8855337977568157040698) (lf 6510288969) (lf 6510288969)) (node (lf 114852675792889672658419804) (lf 9395699724) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838921751) (lf 918841538581725238) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810925) (lf 1135009369000722460) (lf 68723570810925) (lf 68723570810925)) (node (lf 876647) (lf 12818251784) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 990873288056700948) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 837748699420786704) (lf 1319055) (lf 1319055)) (node (lf 8486430125394151096454) (lf 927847081589604396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930605) (lf 134155384815672) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375405) (lf 11946098738) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 1062957271447568452) (lf 13355835527)) (node (lf 1974447) (lf 6715398552731947221016) (lf 1974447) (lf 1974447)) (node (lf 1071978770998050958) (lf 8855301945472603127860) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896951) (lf 103359999082504) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224988445433233416) (lf 878301993096364056) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953558581) (lf 8855446045267516456984) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 8265060184905422045248) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527037) (lf 107761535320076) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 48932092846089) (lf 1080973874818842696) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581247) (lf 1008918473160097820) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 9396019212) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 1098981670956531750) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 9297942718657935556624) (lf 6509830173) (lf 6509830173)) (node (lf 13490503876) (lf 1008923970718318636) (lf 13490503876) (lf 13490503876)) (node (lf 1135039063399416012) (lf 1099000917779185732) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3359031) (lf 107758045659192) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597722763) (lf 3342701) (lf 14093713490) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 8043591147639215128600) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 8265069185507607035956) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8657903673) (lf 134148203937800) (lf 8657903673) (lf 8657903673))) (node (node (lf 10403094675) (lf 112163272884252) (lf 10403094675) (lf 10403094675)) (node (lf 67623924883483) (lf 810743593928343580) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103322218715) (lf 8855365006862502707272) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 8707809035685718540300) (lf 2105591) (lf 2105591))) (node (node (lf 3959644179) (lf 1008926176385433690) (lf 3959644179) (lf 3959644179)) (node (lf 680003) (lf 918829986595848236) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 1004406082405629994) (lf 7986798631) (lf 7986798631)) (node (lf 3178773) (lf 93464394399786) (lf 3178773) (lf 3178773))) (node (node (lf 1482885) (lf 9297978747454954586128) (lf 1482885) (lf 1482885)) (node (lf 113813212455051) (lf 8855247898978539700270) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943791) (lf 15838576735) (lf 16040943791) (lf 16040943791)) (node (lf 3473729) (lf 6980042808) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 120958896275516) (lf 77978150488493595035746308)) (node (lf 129204361715851) (lf 83565836730392) (lf 129204361715851) (lf 129204361715851)) (node (lf 59929625468941) (lf 8043699246124900122670) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255332435) (lf 945832893064773640) (lf 8255332435) (lf 8255332435))) (node (node (lf 81000834017453136196747268) (lf 3506553) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64324987412501) (lf 9297996766251510611992) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215052822) (lf 8265042165009354391606) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315739) (lf 765688906225369100) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516071190661) (lf 918841538044854318) (lf 99516071190661) (lf 99516071190661)) (node (lf 33539064504349) (lf 1080962874132037660) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450695256) (lf 9298239989218691383372) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056865) (lf 7305757411287486660628) (lf 1056865) (lf 1056865))) (node (node (lf 270359) (lf 810727101253779472) (lf 270359) (lf 270359)) (node (lf 98531217785703672605851654) (lf 918834384642424876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 122608700391480) (lf 16040943819) (lf 16040943819)) (node (lf 3490079) (lf 1062942977796276266) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 7748542345840383574084) (lf 4630618117)) (node (lf 61026049810471) (lf 819738698689380376) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097464460) (lf 7379535397975390371892) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13724936101522781798452) (lf 891806189405683720) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301985295) (lf 810727101253836816) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675319574676) (lf 7896125281440327368728) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12691792317210438467608) (lf 8265123232001670463546) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 114852675792886373586534460) (lf 1062926485121597452) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429659287) (lf 900827140340645946) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472891) (lf 1080969471201902620) (lf 139101174472891) (lf 139101174472891)) (node (lf 106994141370981130044981282) (lf 1564680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 97860293378086) (lf 3227907) (lf 3227907))) (node (node (lf 1269903) (lf 963849490866208784) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 1135012667535654956) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623630630988) (lf 1004418178241675324) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359023) (lf 134152364916786) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271621) (lf 3162467) (lf 13288407110) (lf 13745036271621)) (node (lf 1581201) (lf 7527055291976643887128) (lf 1581201) (lf 1581201)) (node (lf 50033618214931) (lf 7896107282434980642868) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 891820483057057800) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956877) (lf 918841536568459288) (lf 9731956877) (lf 9731956877)) (node (lf 4362543159) (lf 98959536521244) (lf 4362543159) (lf 4362543159)) (node (lf 53332555816989) (lf 8265123235300205346880) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131196) (lf 9002893890470824935436) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107194376) (lf 927853686511222860) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1581121) (lf 1008919572671741980) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 122605479067668) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 720934) (lf 3326217) (lf 3326217))) (node (node (lf 4362346513) (lf 7379508356586416799760) (lf 4362346513) (lf 4362346513)) (node (lf 1646788) (lf 1135026961187029036) (lf 1646788) (lf 1646788)) (node (lf 7584211051) (lf 122609103208522) (lf 7584211051) (lf 7584211051)) (node (lf 3178809) (lf 13288128568) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11476787339) (lf 3441009) (lf 16375513176) (lf 11476787339)) (node (lf 133602945179827) (lf 6863008534118911098904) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443400389) (lf 8265105214304626065460) (lf 16443400389) (lf 16443400389)) (node (lf 13872528069060857757752) (lf 666609713215078412) (lf 13872528069060857757752) (lf 13872528069060857757752))) (node (node (lf 12013756563) (lf 95662008287276) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 900815587817930780) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305037) (lf 9298122893429356281928) (lf 15101305037) (lf 15101305037)) (node (lf 2056439) (lf 1098955282677694476) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 684626311150501904) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 1008901980485435436) (lf 1728707) (lf 1728707)) (node (lf 135255904018630) (lf 12819185706) (lf 135255904018630) (lf 135255904018630)) (node (lf 3293461) (lf 7231970447087142141994) (lf 3293461) (lf 3293461))) (node (node (lf 56628540203047) (lf 7379562399781945344016) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768011) (lf 9297978763947629002798) (lf 129207314768011) (lf 129207314768011)) (node (lf 8855513644349823500462) (lf 16376389748) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178821) (lf 1098999263142838328) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 990895278289256508) (lf 1597573)) (node (lf 128654538793098) (lf 837753097467166744) (lf 128654538793098) (lf 128654538793098)) (node (lf 121509793849541) (lf 9298086850338686091310) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846332147) (lf 1062926485121237000) (lf 16846332147) (lf 16846332147))) (node (node (lf 918813498284261508) (lf 3391869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325524299797) (lf 8043645190834743672856) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951382) (lf 8265060179407863906358) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 9002776796880513089548) (lf 16846119099) (lf 16846119099))) (node (node (lf 810731505810817156) (lf 864790088797028387) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570860061) (lf 918834384642424860) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450662432) (lf 9298167937122211463254) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657838145) (lf 107762072190996) (lf 8657838145) (lf 8657838145))) (node (node (lf 221199) (lf 900799095143366672) (lf 221199) (lf 221199)) (node (lf 113812943986823) (lf 864793387331960876) (lf 113812943986823) (lf 113812943986823)) (node (lf 9224444023324234301610) (lf 1826872) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227943) (lf 990889780730855474) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 120959433146436) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 918817891967926296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 61028197556239) (lf 8855274923874838855732) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980549861) (lf 97860293378056) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222795) (lf 918841536031588368) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 9298077831044803428376) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694811) (lf 7527172407557188288576) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067180253) (lf 103363488743436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642887) (lf 1080969471201902627) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898730676) (lf 963880277192015900) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1876163) (lf 134153237331976) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 6979780646) (lf 3293443) (lf 3293443))) (node (node (lf 1826967) (lf 6641611572038928285712) (lf 1826967) (lf 1826967)) (node (lf 57729259986953) (lf 1080973869248479276) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873101) (lf 13154902084) (lf 132507057873101) (lf 132507057873101)) (node (lf 3522863) (lf 945859281344233528) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740205138888510980100) (lf 3309923) (lf 1098987168515031110) (lf 9740205138888510980100)) (node (lf 131954281660560) (lf 9297942723055982067736) (lf 131954281660560) (lf 131954281660560)) (node (lf 12470512451469747699730) (lf 9298059832039456702516) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1112522164304265398) (lf 1062958370958917640) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1543675923) (lf 1008913529116033048) (lf 1543675923) (lf 1543675923)) (node (lf 3825639449) (lf 109955994976284) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057741) (lf 9298239982621621616704) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445872510601273245884) (lf 111060070252556) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10268885140) (lf 1080976073842098252) (lf 10268885140) (lf 10268885140)) (node (lf 11806492703664705601568) (lf 1135026961187029020) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906676933) (lf 9932890132) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 129749620555814) (lf 3293453) (lf 3293453))) (node (node (lf 12953329817) (lf 8043591143241168617488) (lf 12953329817) (lf 12953329817)) (node (lf 50033081278475) (lf 6715425586424339398702) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960527) (lf 778328) (lf 7449960527) (lf 7449960527)) (node (lf 3440955) (lf 1062960569982206008) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13624500363) (lf 3539313) (lf 16375513192) (lf 13624500363)) (node (lf 133603213631667) (lf 7600878297068635340824) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832672917) (lf 8855419039062914973748) (lf 14832672917) (lf 14832672917)) (node (lf 2056315) (lf 81373255860236) (lf 2056315) (lf 2056315))) (node (node (lf 15944596496403) (lf 109955995164716) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260109995) (lf 1008901980485435420) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232520908) (lf 8855446071655795523656) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2023663) (lf 9003074034455920082956) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 6862873421732043227152) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 837768490630152236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960349040712) (lf 105015306289202) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490073) (lf 9002857878166480322602) (lf 3490073) (lf 3490073))) (node (node (lf 1400875) (lf 9298023783451228373008) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 7379562416274619760686) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323242088) (lf 134153237332056) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293509) (lf 107764756545596) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597579) (lf 3539279) (lf 990895279094595644) (lf 1597579)) (node (lf 59927477723179) (lf 927825091356753944) (lf 59927477723179) (lf 59927477723179)) (node (lf 130305886871693) (lf 8855446057362144362542) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880243) (lf 9932275720) (lf 16577880243) (lf 16577880243))) (node (node (lf 112159850864772) (lf 3506557) (lf 112159850864772) (lf 112159850864772)) (node (lf 103915996995733) (lf 7527172385566955733016) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287348761) (lf 8855301948771138011194) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329366109) (lf 8707664920497642422284) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 918841538447507508) (lf 3691192343) (lf 3691192343)) (node (lf 35738221912093) (lf 900822184887795740) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564941984) (lf 105012755791880) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 120956211920916) (lf 17248952545) (lf 17248952545))) (node (node (lf 778255) (lf 1134986279256293392) (lf 778255) (lf 778255)) (node (lf 118211393151111) (lf 1080966172666970156) (lf 118211393151111) (lf 118211393151111)) (node (lf 68726792478797) (lf 14965997624) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195179) (lf 846774593460338738) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 945863679793578052) (lf 1543577607)) (node (lf 131403384971407) (lf 1008889885857513496) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717255) (lf 7600923348458071916596) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 6979780616) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 107212584484888) (lf 13892968591) (lf 13892968591)) (node (lf 104465887019158) (lf 9298122867041077215256) (lf 104465887019158) (lf 104465887019158)) (node (lf 121510733373595) (lf 8265042170506912530496) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719037) (lf 846753702739410956) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 48929945346069) (lf 981894683016511560) (lf 48929945346069) (lf 48929945346069)) (node (lf 532543) (lf 1135017065582231580) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 882810539720867852) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 945859281344233510) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 7527055287578597376016) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 1008918473160097836) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127590605) (lf 1004418178778546244) (lf 139104127590605) (lf 139104127590605)) (node (lf 3277107) (lf 1062952873400696888) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2885787659) (lf 3309929) (lf 129755928952906) (lf 2885787659)) (node (lf 63225878454323) (lf 7379508360984463310872) (lf 63225878454323) (lf 63225878454323)) (node (lf 14430134419) (lf 8855355988668131672116) (lf 14430134419) (lf 14430134419)) (node (lf 8658002009) (lf 15838576648) (lf 8658002009) (lf 8658002009))) (node (node (lf 5570256915) (lf 2953076764) (lf 5570256915) (lf 5570256915)) (node (lf 33539064487979) (lf 119852807585820) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441861196) (lf 8855355999663247949896) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1007727) (lf 120955675049996) (lf 1007727) (lf 1007727))) (node (node (lf 1946378259) (lf 981902379597906006) (lf 1946378259) (lf 1946378259)) (node (lf 1153027620231151776) (lf 810743593928343596) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876165) (lf 516134) (lf 1876165) (lf 1876165)) (node (lf 3457297) (lf 801734195918815274) (lf 3457297) (lf 3457297))) (node (node (lf 15101075617) (lf 7084369458605781860368) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233316286277107722) (lf 7600869301964008489006) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 1564776) (lf 16175194343) (lf 16175194343)) (node (lf 3350935) (lf 852024) (lf 3350935) (lf 3350935)))) (node (node (node (lf 24740152582155) (lf 3277173) (lf 134148204068952) (lf 24740152582155)) (node (lf 1089971177462849682) (lf 9297978751853001097240) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 120960373522580) (lf 9298239976024551850036) (lf 120960373522580) (lf 120960373522580)) (node (lf 8389615675) (lf 801717702841647116) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182728842672787832836) (lf 113254932701228) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150619963546) (lf 837768490630152220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 8265069198701746569292) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 93468420816916) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 7600743184681767469072) (lf 51129237020685) (lf 51129237020685)) (node (lf 112713432342661) (lf 927840484519739436) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742763) (lf 1004410480989077554) (lf 7315742763) (lf 7315742763)) (node (lf 3391773) (lf 882798992432857130) (lf 3391773) (lf 3391773))) (node (node (lf 58827831894059) (lf 8043681215233716191248) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551710789) (lf 8855301942174068244526) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723048) (lf 666609712007053320) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3260743) (lf 8707746011679214305340) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 909830484728037436) (lf 155653)) (node (lf 90068884532267569981440010) (lf 8265105194513416765456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59929625468997) (lf 8265042160611307880494) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679251) (lf 882782497342062600) (lf 7852679251) (lf 7852679251))) (node (node (lf 42334217707533) (lf 3408249) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864371) (lf 8043618169236979400728) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 8265006136212335362102) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 76972793577484) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516071190675) (lf 131948912074796) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738222026781) (lf 963869282075574300) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 9298140910026889052236) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 990873288056438804) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280084) (lf 9297843639466133225488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 1135006070465789996) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 105015977410616) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 11409358890) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 108864805060676) (lf 1409359877)) (node (lf 11068532865973856059404) (lf 1134990677302804504) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062970472097464516) (lf 8264961099116549947444) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007157) (lf 93462246801416) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 3441023) (lf 5301739535) (lf 5301739535)) (node (lf 12685058197) (lf 8855337958876459368472) (lf 12685058197) (lf 12685058197)) (node (lf 53332287234073) (lf 9298059835337991585850) (lf 53332287234073) (lf 53332287234073)) (node (lf 114852675792889672658419772) (lf 76971719983116) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893331) (lf 1008913531129298998) (lf 10268893331) (lf 10268893331)) (node (lf 68723570810909) (lf 900825483422728220) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 14965735432) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 81370840498196) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 864770297587662864) (lf 1564833) (lf 1564833)) (node (lf 8486466154191170060422) (lf 981890277923356716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722466349) (lf 882810542942093372) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391789) (lf 120958225186866) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 1098986069003403332) (lf 13355901063)) (node (lf 12953444497) (lf 6862972505321892069400) (lf 12953444497) (lf 12953444497)) (node (lf 1071978770998018190) (lf 9298023803242437673012) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986798647) (lf 990895278289027080) (lf 7986798647) (lf 7986798647))) (node (node (lf 1224996691971784716) (lf 878304192119652376) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772813337) (lf 9298167903037351002136) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 8855355995265201438784) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 7748515293456293724172) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 84628054144109948558278664) (lf 1135017065582231587) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564859) (lf 1080976068271767580) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 14966423564) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 13153894438) (lf 3227913) (lf 3227913))) (node (node (lf 2214797329) (lf 6715425569931664982032) (lf 2214797329) (lf 2214797329)) (node (lf 13490503876) (lf 1080981565829988396) (lf 13490503876) (lf 13490503876)) (node (lf 1135037413930598604) (lf 14966898758) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3424567) (lf 990899676335603768) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10403029131) (lf 3285391) (lf 14764703832) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 8264952076524132401176) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832787653) (lf 8855364995867386429492) (lf 14832787653) (lf 14832787653)) (node (lf 8657772601) (lf 120953259130888) (lf 8657772601) (lf 8657772601))) (node (node (lf 12013707411) (lf 117660831105052) (lf 12013707411) (lf 12013707411)) (node (lf 94902964506261946789871642) (lf 819750793317302300) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14832853197) (lf 9298086864632337252424) (lf 14832853197) (lf 14832853197)) (node (lf 2105583) (lf 990868890010189836) (lf 2105583) (lf 2105583))) (node (node (lf 6107127827) (lf 1135026965952036954) (lf 6107127827) (lf 6107127827)) (node (lf 1614019) (lf 927837185984806956) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 882810541734133802) (lf 6912794663) (lf 6912794663)) (node (lf 3195157) (lf 93465468141610) (lf 3195157) (lf 3195157))) (node (node (lf 1876149) (lf 7379535378184181071888) (lf 1876149) (lf 1876149)) (node (lf 129207314784459) (lf 9297969756748374245422) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911055) (lf 15839518828) (lf 16040911055) (lf 16040911055)) (node (lf 3506497) (lf 129749620555832) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 12617318460) (lf 1106053)) (node (lf 129205167022219) (lf 783709901133414424) (lf 129205167022219) (lf 129205167022219)) (node (lf 12249124496039062568972) (lf 8265060175009817395246) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7718199347) (lf 76971719622664) (lf 7718199347) (lf 7718199347))) (node (node (lf 112709673787531) (lf 3539321) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538930286613) (lf 7379562404179991855128) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 8855337975369133785142) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 93467883945996) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268876933) (lf 1008913530592428078) (lf 10268876933) (lf 10268876933)) (node (lf 68723570860085) (lf 1135006070465789980) (lf 68723570860085) (lf 68723570860085)) (node (lf 12986944728738600517664) (lf 8265123247394833252438) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056833) (lf 103364025614356) (lf 1056833) (lf 1056833))) (node (node (lf 270351) (lf 819734300642738192) (lf 270351) (lf 270351)) (node (lf 98531217821732469624815622) (lf 1008906378532012076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 122609103093816) (lf 16040943787) (lf 16040943787)) (node (lf 3522847) (lf 9003074050948594499626) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3178841) (lf 909834882774548548) (lf 4630683653)) (node (lf 61026049810447) (lf 837753097467297816) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854107422429315212) (lf 7600896326860307644468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980549875) (lf 11408850952) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956875) (lf 810727102260609040) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 8043699234030272217112) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 8855446063959214129210) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 1098955282677432332) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 963877535123947578) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021045) (lf 1135012667535654940) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892581) (lf 778248) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 846774590507466790) (lf 3252619) (lf 3252619))) (node (node (lf 1826971) (lf 1008885487811002384) (lf 1826971) (lf 1826971)) (node (lf 40136939708425) (lf 918844280247222316) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016382146554406048989228) (lf 105015977771068) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408175) (lf 882808885621522488) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40133315338245) (lf 3195235) (lf 1062958370959065158) (lf 40133315338245)) (node (lf 1974465) (lf 8043564126041450856472) (lf 1974465) (lf 1974465)) (node (lf 63227757748243) (lf 8043681235024925491252) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781975) (lf 13153894408) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 927848735823216664) (lf 10805715085) (lf 10805715085)) (node (lf 3825655833) (lf 100059182366748) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605901) (lf 8855419045659984740416) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345000124) (lf 7453376395475658784780) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 87971199107220) (lf 963882483530252364) (lf 87971199107220) (lf 87971199107220)) (node (lf 11806208975238779568160) (lf 981902372551442460) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 1004406080929234964) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 852006) (lf 3178765) (lf 3178765))) (node (node (lf 6509830161) (lf 7527082309176361648144) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 1080987063388209196) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 1062960575552520266) (lf 7584211047) (lf 7584211047)) (node (lf 3277113) (lf 13556596792) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13624270987) (lf 3457393) (lf 14764802140) (lf 13624270987)) (node (lf 102816485367955) (lf 7084369463003828371480) (lf 102816485367955) (lf 102816485367955)) (node (lf 14161584277) (lf 8855401024664405458996) (lf 14161584277) (lf 14161584277)) (node (lf 13872528069060857626680) (lf 6567707499954620760076) (lf 13872528069060857626680) (lf 13872528069060857626680))) (node (node (lf 14161436819) (lf 98959536521251) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 918829986595848220) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386013) (lf 8265123239698251857992) (lf 16980386013) (lf 16980386013)) (node (lf 2056431) (lf 8707854071681992327180) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 6420151563962208682000) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 1080959575597105196) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 1004418177033715754) (lf 7584161895) (lf 7584161895)) (node (lf 3326229) (lf 103365502009386) (lf 3326229) (lf 3326229))) (node (node (lf 10846928735012479320070) (lf 7527136352371890192400) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478226456770) (lf 8264979110216524578862) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974385) (lf 122609640079442) (lf 1974385) (lf 1974385)) (node (lf 3195205) (lf 129749620686904) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 103361073053756) (lf 1138823)) (node (lf 128655344099466) (lf 864774695634042904) (lf 128655344099466) (lf 128655344099466)) (node (lf 130305886871749) (lf 9298122879135705120814) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662547) (lf 1098955282677071880) (lf 16443662547) (lf 16443662547))) (node (node (lf 918813498284261508) (lf 3416479) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716799950966136882) (lf 8265006119719660945432) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553853078) (lf 7379562422871689527354) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 6936777489418304241676) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 864790088998453300) (lf 1237015) (lf 1237015)) (node (lf 35738221977645) (lf 1008906378532012060) (lf 35738221977645) (lf 35738221977645)) (node (lf 140752589668572) (lf 8855446081551400173658) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050865) (lf 882786897804951572) (lf 17249050865) (lf 17249050865))) (node (node (lf 188431) (lf 918813493921284112) (lf 188431) (lf 188431)) (node (lf 127008023060679) (lf 900822184887795756) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 115461539381304) (lf 1941613) (lf 1941613)) (node (lf 3260711) (lf 97863514652722) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1220741) (lf 3490139) (lf 13154189380) (lf 1220741)) (node (lf 91277957943849737030778894) (lf 927825091356885016) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920488879339946054) (lf 9297996781644673400884) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104664461493) (lf 97863514603528) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892706443) (lf 963877532305375248) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 8855364980474223640600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 7600959383852160712768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180221) (lf 7748479264659274694668) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429905047) (lf 1080969471201927232) (lf 14429905047) (lf 14429905047)) (node (lf 138551351550138) (lf 981894675969933340) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925351) (lf 134155384815624) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 134148203675686) (lf 3318163) (lf 3318163))) (node (node (lf 1564815) (lf 6715398548333900709904) (lf 1564815) (lf 1564815)) (node (lf 57730333745221) (lf 1135017065582231596) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127639757) (lf 13154115652) (lf 139104127639757) (lf 139104127639757)) (node (lf 3162419) (lf 103359999082552) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205143286557491204) (lf 3342691) (lf 13556711498) (lf 9740205143286557491204)) (node (lf 1466419) (lf 6715425574329711493144) (lf 1466419) (lf 1466419)) (node (lf 12470512453668770955282) (lf 7896125296833490157620) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986913369) (lf 1098987168514752520) (lf 7986913369) (lf 7986913369))) (node (node (lf 1812111379) (lf 1080947480969109528) (lf 1812111379) (lf 1812111379)) (node (lf 4362543129) (lf 112155286667292) (lf 4362543129) (lf 4362543129)) (node (lf 53332555702301) (lf 7600977402648716738632) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056891) (lf 7748542315054057996300) (lf 1056891) (lf 1056891))) (node (node (lf 10738671766) (lf 1135019269370642508) (lf 10738671766) (lf 10738671766)) (node (lf 11806492703664705568800) (lf 1080987063388209180) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941733) (lf 14966489108) (lf 1941733) (lf 1941733)) (node (lf 3326221) (lf 1098999263142838310) (lf 3326221) (lf 3326221))) (node (node (lf 15100813465) (lf 8264952072126085890064) (lf 15100813465) (lf 15100813465)) (node (lf 58829979607051) (lf 7084360467899201519662) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449927727) (lf 1826904) (lf 7449927727) (lf 7449927727)) (node (lf 3473723) (lf 14093533240) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7453250302387237781643) (lf 3424627) (lf 134156257230956) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 8043600154838469885976) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443482261) (lf 9298140896832749518900) (lf 16443482261) (lf 16443482261)) (node (lf 8389615731) (lf 666609716570521612) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944596496389) (lf 109964249595948) (lf 15944596496389) (lf 15944596496389)) (node (lf 7010609527555859234970) (lf 1080959575597105180) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 9298167929425630068808) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 9932423188) (lf 2023647) (lf 2023647))) (node (node (lf 15944730714125) (lf 7084234350616960499728) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940561512599404548) (lf 864790088797028396) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925227) (lf 122607492333618) (lf 1925227) (lf 1925227)) (node (lf 3522841) (lf 7305793452179133595690) (lf 3522841) (lf 3522841))) (node (node (lf 32438747504683) (lf 7527172381168909221904) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 7527136368864564609070) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 134155384815704) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342661) (lf 7748515319844572790844) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597587) (lf 3162451) (lf 1062952873401057340) (lf 1597587)) (node (lf 59926403964941) (lf 963853888912588824) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629957) (lf 9298167915131978907694) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846315731) (lf 990873288056143880) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 134702859460787) (lf 7600959361861928157208) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973401673) (lf 9298023806540972556346) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366077) (lf 846753699786588172) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 963877534721294388) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311917) (lf 918836583665713180) (lf 68723839311917) (lf 68723839311917)) (node (lf 140752589668512) (lf 122605478772744) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248952513) (lf 9932963860) (lf 17248952513) (lf 17248952513))) (node (node (lf 86441664369572614215221262) (lf 783705503087034384) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023044231) (lf 1135009369000722476) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930661) (lf 12818645048) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244331) (lf 8707709977384637136946) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 8707809066472044118084) (lf 2617319431)) (node (lf 1071961176664260750) (lf 1080947480969183256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 113813078204559) (lf 7896071253637961613364) (lf 113813078204559) (lf 113813078204559)) (node (lf 974963) (lf 134148203675656) (lf 974963) (lf 974963))) (node (node (lf 1187857) (lf 83565836787736) (lf 1187857) (lf 1187857)) (node (lf 135252682399922) (lf 8265123213309972791320) (lf 135252682399922) (lf 135252682399922)) (node (lf 9224371956933029675210) (lf 8855337980866691924032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653533) (lf 8707709956493916209164) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31337759285257) (lf 1008916280780783688) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 927853678659469340) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 1004410478438940684) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 103359999082534) (lf 3482023) (lf 3482023))) (node (node (lf 2214830105) (lf 7895990169053459496976) (lf 2214830105) (lf 2214830105)) (node (lf 12101532535098123534344) (lf 1080976068271767596) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9298240007368016167116) (lf 122608700555332) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3375413) (lf 1098981670956531768) (lf 3375413) (lf 3375413)))) (node (node (node (lf 5033271307) (lf 3178861) (lf 134153975529546) (lf 5033271307)) (node (lf 32439284424723) (lf 7527082313574408159256) (lf 32439284424723) (lf 32439284424723)) (node (lf 16309248211) (lf 9298077846437966217268) (lf 16309248211) (lf 16309248211)) (node (lf 7852597337) (lf 16375513096) (lf 7852597337) (lf 7852597337))) (node (node (lf 5570453523) (lf 4496654364) (lf 5570453523) (lf 5570453523)) (node (lf 67624059232299) (lf 123151745122332) (lf 67624059232299) (lf 67624059232299)) (node (lf 12839366271999406604316) (lf 9298077857433082495048) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 974959) (lf 9396092940) (lf 974959) (lf 974959))) (node (node (lf 1946378251) (lf 1008923977362178134) (lf 1946378251) (lf 1946378251)) (node (lf 565315) (lf 819750793317302316) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1564710) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 6936777505910978658346) (lf 3490065) (lf 3490065))) (node (node (lf 319523) (lf 7379517363785671557136) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 7896017207143898185774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 852063) (lf 16175194319) (lf 16175194319)) (node (lf 3375425) (lf 15838576696) (lf 3375425) (lf 3375425)))) (node (node (node (lf 15944059559941) (lf 3309941) (lf 1062970465587101788) (lf 15944059559941)) (node (lf 1089973376486105234) (lf 7084387477402337886232) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 134155184259220) (lf 7379562420672666271798) (lf 134155184259220) (lf 134155184259220)) (node (lf 8255332411) (lf 76969572352012) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182836931263069331474) (lf 117653516083244) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9224227823600260169882) (lf 864790088797028380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 8043744298613848326220) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 765693306419363860) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569877) (lf 7895891089861657165840) (lf 51131384569877) (lf 51131384569877)) (node (lf 13490495621) (lf 963869282075574316) (lf 13490495621) (lf 13490495621)) (node (lf 7449960491) (lf 1004418177570586674) (lf 7449960491) (lf 7449960491)) (node (lf 3440925) (lf 891806191687614506) (lf 3440925) (lf 3440925))) (node (node (lf 58827026554891) (lf 8265042144118633463824) (lf 58827026554891) (lf 58827026554891)) (node (lf 42336231399437) (lf 9298023799943902789678) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200706664) (lf 76968364179464) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293511) (lf 9002893916859104002108) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 115461338054716) (lf 286725)) (node (lf 102816082649227) (lf 8855446040869469945872) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458639373) (lf 8855337970971087274030) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679219) (lf 891789696731021320) (lf 7852679219) (lf 7852679219))) (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661834773) (lf 8264979098121896673304) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587207) (lf 8855301946572114755638) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599003) (lf 1062926485121449996) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268876947) (lf 878301994572759086) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311931) (lf 981883680853491740) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 8855446073854818779212) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 81370840236052) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280076) (lf 79167790219280) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 864791188308672556) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726091) (lf 122608163455032) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 129753781469226) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 8707755023276515573828) (lf 4630585349)) (node (lf 1351139265865949196) (lf 783709901133545496) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 990904631520952460) (lf 8855256909476329340980) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389566579) (lf 846770192460890120) (lf 8389566579) (lf 8389566579))) (node (node (lf 5301723147) (lf 3506559) (lf 5301723147) (lf 5301723147)) (node (lf 16443220149) (lf 9298059816646293913624) (lf 16443220149) (lf 16443220149)) (node (lf 6510288921) (lf 8043699252721969889338) (lf 6510288921) (lf 6510288921)) (node (lf 114852675792889672658288700) (lf 990868890009927692) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893319) (lf 1080971125167358006) (lf 10268893319) (lf 10268893319)) (node (lf 68723570745373) (lf 918839882200645660) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 105015977410568) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 1062930883168370708) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 900799095143497744) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 1008911876090232876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792429613) (lf 1004413780195098684) (lf 68726792429613) (lf 68726792429613)) (node (lf 3457325) (lf 11946229810) (lf 3457325) (lf 3457325)))) (node (node (node (lf 108861718642823) (lf 3514795) (lf 8707773038774536716358) (lf 108861718642823)) (node (lf 16174817455) (lf 7084333434206809341976) (lf 16174817455) (lf 16174817455)) (node (lf 8781650092016033906830) (lf 7527172400960118521908) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 103361072824328) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784712) (lf 878307490654584856) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 3825655861) (lf 9298239960631389061144) (lf 3825655861) (lf 3825655861)) (node (lf 53332555817037) (lf 9298077853035035983936) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104127525053) (lf 882782498684698636) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 84628054252200188107210772) (lf 1135017065582231619) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564855) (lf 1135019264605519900) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 1004418175020449804) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 107759119400998) (lf 3260681) (lf 3260681))) (node (node (lf 4362346521) (lf 6862999522521609830416) (lf 4362346521) (lf 4362346521)) (node (lf 13490503876) (lf 1008926169741606956) (lf 13490503876) (lf 13490503876)) (node (lf 1135039063399366860) (lf 13556768842) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3506487) (lf 107759119401016) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11476770955) (lf 3375473) (lf 852056) (lf 11476770955)) (node (lf 102816619602099) (lf 8855247886883911794712) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443482323) (lf 9298086853637220974644) (lf 16443482323) (lf 16443482323)) (node (lf 7047159865) (lf 129749620686856) (lf 7047159865) (lf 7047159865))) (node (node (lf 14161191059) (lf 123158389325852) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 837765192095219740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 8265105225299742343240) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 76972793987084) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 1135030264486920288) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 963865983540641836) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1004410480452206634) (lf 16040911047) (lf 16040911047)) (node (lf 3227925) (lf 1062942977796014122) (lf 3227925) (lf 3227925))) (node (node (lf 1876101) (lf 8264979093723850162192) (lf 1876101) (lf 1876101)) (node (lf 120410282221707) (lf 8264961095818015064110) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911023) (lf 16376127604) (lf 16040911023) (lf 16040911023)) (node (lf 3522881) (lf 120953259130936) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 129754989428796) (lf 1138821)) (node (lf 102266259726474) (lf 810731499300290584) (lf 102266259726474) (lf 102266259726474)) (node (lf 12249124504285601153036) (lf 9298077843139431333934) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 111830139851395719213236274) (lf 990868890009567240) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 112709673787525) (lf 3187075) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325524332597) (lf 7527136356769936703512) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951430) (lf 9298059833138968330294) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 765688908372852748) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147957909) (lf 1080959575597105187) (lf 12147957909) (lf 12147957909)) (node (lf 33539064438813) (lf 864791188308672540) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471084095537184) (lf 9298140915524447191126) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969249) (lf 7748479269057321205780) (lf 8657969249) (lf 8657969249))) (node (node (lf 516129) (lf 837748699420655632) (lf 516129) (lf 516129)) (node (lf 118211393167559) (lf 1080963973643681836) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250155) (lf 1564728) (lf 16846250155) (lf 16846250155)) (node (lf 3162407) (lf 846774590507515954) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 909834883848290372) (lf 10000375941)) (node (lf 11142328850567594852390) (lf 864774695634173976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097415308) (lf 8043618184630142189620) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104664576181) (lf 93464394285064) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956871) (lf 878301992559493136) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 8265060162915189489688) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978131) (lf 9298167921729048674362) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067245789) (lf 7231970430594467725324) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472885) (lf 918844280247222300) (lf 139101174472885) (lf 139101174472885)) (node (lf 1925349) (lf 14965997576) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 103358120001574) (lf 3260675) (lf 3260675))) (node (node (lf 1237135) (lf 1080943082922672144) (lf 1237135) (lf 1237135)) (node (lf 57730333745223) (lf 963880277192015916) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016824868412175078228012) (lf 1062954528037240892) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3457327) (lf 909830483788398648) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 1098987168514900038) (lf 40133852274697)) (node (lf 1974417) (lf 8264925054926368129048) (lf 1974417) (lf 1974417)) (node (lf 63228026183699) (lf 8265042163909842763828) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781943) (lf 1062957271447273480) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970662170764) (lf 963877532842246168) (lf 87970662170764) (lf 87970662170764)) (node (lf 35737953542169) (lf 102258474057756) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398229021) (lf 8855446067257749012544) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872513899808129212) (lf 891789699013197836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 87971199107220) (lf 981896882039767116) (lf 87971199107220) (lf 87971199107220)) (node (lf 11806492703664705601592) (lf 1008923970718318620) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 1004410478975811604) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 15838576678) (lf 3244301) (lf 3244301))) (node (node (lf 6510092321) (lf 7600869285471334072336) (lf 6510092321) (lf 6510092321)) (node (lf 50033081294923) (lf 1135030259721961516) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 14093639762) (lf 7584211023) (lf 7584211023)) (node (lf 3359035) (lf 990902974870536248) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476885643) (lf 3482023) (lf 129757136912476) (lf 11476885643)) (node (lf 133603213615283) (lf 7379517368183718068248) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443400341) (lf 9298122882434240004148) (lf 16443400341) (lf 16443400341)) (node (lf 13872483031964266987576) (lf 666609714423037964) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 7748434236364146507923) (lf 98960543219756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 963865983540641820) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218701) (lf 8855419050058031251528) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056415) (lf 1062926485121990668) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 6641512492847125954576) (lf 12550627467) (lf 12550627467)) (node (lf 11953832472922519257092) (lf 1135002771930857516) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584161893) (lf 105014769811498) (lf 7584161893) (lf 7584161893)) (node (lf 3424537) (lf 846770194340085802) (lf 3424537) (lf 3424537))) (node (node (lf 10847144907794593103878) (lf 8265006115321614434320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8043708269824413548682) (lf 8855274920576303972398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856946281) (lf 115461539561554) (lf 62129856946281) (lf 62129856946281)) (node (lf 3227973) (lf 1099008059235991608) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1062952873400926268) (lf 1597575)) (node (lf 1053944579064422538) (lf 900803493189877784) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 112713566560397) (lf 8265123225404600696878) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 765693303332175880) (lf 16443662515) (lf 16443662515))) (node (node (lf 112159850864778) (lf 3441021) (lf 112159850864778) (lf 112159850864778)) (node (lf 11363716799950966136852) (lf 8855301930079440338968) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9076798001593970114710) (lf 7527136375461634375738) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 97865930522636) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910035) (lf 900818886352863267) (lf 1677910035) (lf 1677910035)) (node (lf 35738221977629) (lf 1080963973643681820) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709958095008) (lf 9298167939321234718810) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249050849) (lf 111060607123476) (lf 17249050849) (lf 17249050849))) (node (node (lf 516119) (lf 1008885487810871312) (lf 516119) (lf 516119)) (node (lf 118210990497927) (lf 918836583665713196) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930667) (lf 122609640030264) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309863) (lf 103366038880306) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3178845) (lf 129755526299716) (lf 13221666949)) (node (lf 16040452267) (lf 963853888912719896) (lf 16040452267) (lf 16040452267)) (node (lf 12322920488879339945998) (lf 7379562419573154644020) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980549813) (lf 103358120001544) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745222791) (lf 83565232750616) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 8265105198911463276568) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 7896107289032050409536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 846753701665669132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1253401) (lf 918844288233209928) (lf 1253401) (lf 1253401)) (node (lf 138551150198964) (lf 1008916274136809500) (lf 138551150198964) (lf 138551150198964)) (node (lf 1990887) (lf 1004400582834143244) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 882808885621522470) (lf 3326211) (lf 3326211))) (node (node (lf 1826959) (lf 6862972500923845558288) (lf 1826959) (lf 1826959)) (node (lf 48933166948361) (lf 963882476215304236) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091621) (lf 14966882372) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195187) (lf 990895278289027128) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1138699) (lf 3178857) (lf 120959835799626) (lf 1138699)) (node (lf 32439284441139) (lf 6862999526919656341528) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698602707) (lf 8043699249423435006004) (lf 14698602707) (lf 14698602707)) (node (lf 7986815065) (lf 720904) (lf 7986815065) (lf 7986815065))) (node (node (lf 3422724115) (lf 1080947480969371672) (lf 3422724115) (lf 3422724115)) (node (lf 11511056563710617616408) (lf 113254932512796) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 68725987057693) (lf 8043699260418551283784) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 909804096448970764) (lf 1056879) (lf 1056879))) (node (node (lf 10738671764) (lf 963883583041880142) (lf 10738671764) (lf 10738671764)) (node (lf 12953559201) (lf 1135030259721961500) (lf 12953559201) (lf 12953559201)) (node (lf 16443547845) (lf 122605479329812) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 134148204068902) (lf 3375377) (lf 3375377))) (node (node (lf 12953329809) (lf 8855247882485865283600) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385855918146) (lf 7379508373079091216430) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449731119) (lf 14764728412) (lf 7449731119) (lf 7449731119)) (node (lf 3506491) (lf 720952) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155085) (lf 3178869) (lf 1098993765584666706) (lf 1155085)) (node (lf 837769598330101906) (lf 8264961083723387158552) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16443285653) (lf 8855446060660679245876) (lf 16443285653) (lf 16443285653)) (node (lf 8389615723) (lf 666609717644263436) (lf 8389615723) (lf 8389615723))) (node (node (lf 29139004497941) (lf 112155286667299) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 1135002771930857500) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 9298239987019668127816) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 1062930883167961108) (lf 2023615) (lf 2023615))) (node (node (lf 51129237069837) (lf 7379382255796850196496) (lf 51129237069837) (lf 51129237069837)) (node (lf 13758963909) (lf 900818886352863276) (lf 13758963909) (lf 13758963909)) (node (lf 8255283307) (lf 1004406082942500914) (lf 8255283307) (lf 8255283307)) (node (lf 3244315) (lf 107763548586026) (lf 3244315) (lf 3244315))) (node (node (lf 25841543503883) (lf 7600959357463881646096) (lf 25841543503883) (lf 25841543503883)) (node (lf 1679437) (lf 7600923345159537033262) (lf 1679437) (lf 1679437)) (node (lf 1657386792662171752) (lf 129755190755432) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3162439) (lf 882808886963765308) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 873778601320824964) (lf 3195219) (lf 1098981670956892220) (lf 873778601320824964)) (node (lf 59927477723149) (lf 981868287690506264) (lf 59927477723149) (lf 59927477723149)) (node (lf 121509793800333) (lf 9298239972726016966702) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315699) (lf 81370839941128) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973579) (lf 3359103) (lf 1140973579) (lf 1140973579)) (node (lf 12148170901) (lf 7896107267041817853976) (lf 12148170901) (lf 12148170901)) (node (lf 48934106505241) (lf 8043681238323460374586) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727329235005) (lf 882782497342423052) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691175955) (lf 878307492667850806) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311901) (lf 1008908577555300380) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 105014769303560) (lf 843877) (lf 843877)) (node (lf 17248821441) (lf 129752305074196) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319067) (lf 810727101253910544) (lf 1319067) (lf 1319067)) (node (lf 8486466157489772093634) (lf 900825483422728236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722662957) (lf 129755190755384) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309867) (lf 107764085456946) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 107759119564868) (lf 4764803079)) (node (lf 1581231) (lf 1134990677302935576) (lf 1581231) (lf 1581231)) (node (lf 1071978770998051014) (lf 8043645206227906461748) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974935) (lf 882808885621522440) (lf 974935) (lf 974935))) (node (node (lf 9346855575561) (lf 83567380365336) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220161174) (lf 8855419023669752184856) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675162) (lf 9298059838636526469184) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 9002857861673805905932) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 48929945329673) (lf 1080973869248479267) (lf 48929945329673) (lf 48929945329673)) (node (lf 516151) (lf 963882476215304220) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 1004413776973873164) (lf 1990851) (lf 1990851)) (node (lf 3383707) (lf 990895278289027110) (lf 3383707) (lf 3383707))) (node (node (lf 2214830097) (lf 8264925050528321617936) (lf 2214830097) (lf 2214830097)) (node (lf 12101532535098123517960) (lf 1135019264605519916) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1135039063399416036) (lf 107764958167108) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391797) (lf 909834881834975288) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2885902347) (lf 3244397) (lf 8707809069770579001418) (lf 2885902347)) (node (lf 63225878437907) (lf 7600869289869380583448) (lf 63225878437907) (lf 63225878437907)) (node (lf 16309182611) (lf 7896134304032744914996) (lf 16309182611) (lf 16309182611)) (node (lf 7852597305) (lf 6980042760) (lf 7852597305) (lf 7852597305))) (node (node (lf 82814444134824463330082835) (lf 107214597963804) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 32439015923739) (lf 131948911886364) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 7896134315027861192776) (lf 15101305051) (lf 15101305051)) (node (lf 115457138689183988937637950) (lf 129751768203276) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 1080981571400237142) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 837765192095219756) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1826854) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 846770192461004842) (lf 3522833) (lf 3522833))) (node (node (lf 352291) (lf 8264961079325340647440) (lf 352291) (lf 352291)) (node (lf 120410416455883) (lf 8043591159733843034158) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194287) (lf 1826920) (lf 16175194287) (lf 16175194287)) (node (lf 3408193) (lf 16375513144) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42332338626565) (lf 3342709) (lf 1098999263142936668) (lf 42332338626565)) (node (lf 1089973376620322962) (lf 7379535382582227583000) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 134154513055892) (lf 7527136373262611120182) (lf 134154513055892) (lf 134154513055892)) (node (lf 8255266875) (lf 846753699786440716) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182836929063844724740) (lf 117660831105068) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1548349) (lf 900818886352863260) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 8265105227498765598796) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 97866467393556) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569869) (lf 8043465042451602014224) (lf 51131384569869) (lf 51131384569869)) (node (lf 15369609413) (lf 981883680853491756) (lf 15369609413) (lf 15369609413)) (node (lf 8255266859) (lf 122607492595762) (lf 8255266859) (lf 8255266859)) (node (lf 3473693) (lf 111062083518506) (lf 3473693) (lf 3473693))) (node (node (lf 90067113590792198824411146) (lf 8855337954478412857360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59929625469003) (lf 7600959373956556062766) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194349) (lf 801717702841434120) (lf 16175194349) (lf 16175194349)) (node (lf 3342663) (lf 7453376421863937851452) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p29658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce62ad81e908ee1ce23dbc2a90ab207a23bec7250fed1cfe00380010abe07ba39ec88f10ad1ce62ca82a508e6043c5058a190b4a16a45118a250e2a1b4a290c02700463b0a0fcc1f90a411cc644787988ac3008404d41998ac2066401287390e611cee00380030af6080239cc55b004207a477a8f310552197c7a84735825606e2398c0271e891cb639888228ccb15741c5457f8cbe3a222bec72910b115860cc8f4c8a47009c81a452180463a12130c7310f7507fe39487f88333028c02580a5017a06640ff855f0002001c0f787910e522024013826100420024001809b01220fdc03380691eee10847c3851f1efd09862af8001000e07bc3c887290f6e1e3c39287cb004210342ad81e90502008c0128e731d460a7c1528e9704c23aca28fc57907b109860038005055e0b5c182826089b7197c32e8ea4881b009c0118025004239c474f84db03d20aa420644db8ab2103632f8eca84b7202c440882083ff00840fc809100ce3e120fcc023004e00940108007000a00043dc9099050239dc1548ea91de2066e157860703da098c3c888910f6d0666051804d033606640c9818d004e008c0128007000600040fc825b0abe07bc3c787910e4a1ca441b88570f36207c10081ff0a42149c2bd857d0afe16042b987090bf2219c434886d0e7e1ce439e8831113e1dec40988430dbe06040c1840d0c7e195c18984da86a7223c42e425b86a607e405180a5017a009c011802500421ee404d809100d2096c2b0851f0af61604332451f80420244034809b07ee00240038003000208043cc879b0f3e1c94394873510ba1e4440781ef07b21cec28f85af0d4240bc20f905684b70084013825a86a707e40518193031a008c01280070006000429181ef0f1e1e4439287290f961e6c10081ff0af60b6c0c0877b0e721f7c013856305b6012c0108fdb03d20a041a945638ab615548214523800e000c000852304021cb43cd41f9814601340cd8199032606340138023004a001c00081f90ac6157c0f7878f0f221c94394883710ae1e6c40f884d10f21484293857b0afa15fc2c085730e1217e4433886910da1cfc39c873d1062227c3bd881310861b7c0c08183081a18fc32b832709b71df428984b909b521e605181990326063401180250012001c0018205061e06043bc877f0e7e1cf43e787a705ce089c33e85450a55158e0fc80a3000e00042b181ef0f221ca43cd884d014602f40138023004a0084003800310f20c3c10d82050b021ee404d809100d219923dcc7b9213121e6051819903260634011802500420024003800303021de43bf873f0e7a1f3c3d382270af60814173867d0a56150c2b081e88ac707e405180a5017a001c00185230ac60c3c10d82050f3e1cd4407802700460094010825b0e761ee674c829f1ced1cee01080090006026c04883f700d20f64332d02f0842416a2b1c1f9004e00842b1825a8b571cd44074563804a15867d3900d05363c7212dc1e90ab640d20fcc0a3009a066c0cc8193031a008c0128009000e000412d85ab0ac2157c0f7878f0f221c943948857109a426c16d82e103f206043bc877f0e7e1cf444f87a7044e151429585730c7a17bc2f886de8ac3028c0258193031a008c0128007000215840f7878f0f221c9439487cb21360b6c3dc45618146066c0cc8193031a008c01285610ac61cec16d82e103021de439f889f0dbe19947ed45ab84b6028c026804b0326063401180250012001c00085ab03de1e3c3c887250e521f2c42b884d21360b6c0fc818110f21dec3bf87390e7a1f7c44287a706a6089c2a2852b0ae618f430387090cd9426e3db879b000e001400182650a4e081243cc5ab0002028c00381ef0f1e1c943e5825b0096064c0c68023004a1ee60c0877b0e721f7c7ed83538332063415782d70e1a0d4a2d5c25b0146064c0c68023004a1cec2d582db044e06043d3886f0efd16ae051825b0e760b842b18561009602f40cd8199032606340118025043606043bc877b0e7e1ce444f88850b561b7a396c7290f2207b41578fda8cdf223c3c745ab8ac6157c29285230a3e001c000870d0b5619bc15781ed05ae1e3c44787ca8b571c24380802300421ee41fb85ab10be1cb443c862a8f73026c76c473b8a4a148c00380050006099410287b90d3322043ce425b8146064c0c68023004a001c0018001064206043bf873d0f4e089c2bd869903da1e44394879b040a0b8412d80010146001c0f687910e5221343c7872510ba008c1908025032606340c0877f0e7a1e9c11387790e7e227c14080bd00420024003873b0a56150c0f4477d80120014229473b8502066c0cc80270046008428f855f0ac2158c36f87010e12426c2d5469980460c840128193031a06043bf873d0f4e089c2bd877d0e761f043bd873910d21de439f889f0502028c003800300020acc1578257052e08142a587990f361c94394885d0f2207bc2af8561213a1a642d5909f8e1217ea34cc19b03321a6434b86dea13b02f401380230042426e1fb809b213307a42ad8ec8a12f032484ac843212721bc3ad45c7825e04cc00f45c38b8e14bc2e15091826204b400f508f824e049400f508d8146031a845c33b06a529b616882d3058e29b2844c0e5210f185c13d4fbfa10e3f4c2048fbea10f100c1fe8fc8a10b04a40a9436f86ba0dba841c1cf06a1) (ReplayFast.packedGroup 6 0xb0217ec34505f90bde1a282f685eb0d1417a446386d6118a1d2c3670749125e2818496892b140c24a44938a06124a15dc34705750afe1a382be874f0d9c1d343a386ce0e8a1cfc367073d0e861b383a087e30da41f843f386d20fca247c503091d1246281849086b70d0c1ad44c38a02130a25fc501097d130628084c08a2f13fc28b451589fe145228dc4ff0a351ce628187388f230d1c3c8511b828e4466420876f91121dba88bc02d06e520ae423882a8f8b22243e251159e823ca410e8e7ea22701ac10951118ed621f2887c5b10b6e1502886c6890d0609fa05bc0b70166007a1b9c35d06e5442e27b87130a1d14662768518a21304ac87c510782be0612882c1c3109206143c1c7e90f0543de0e790f6a2071a2417b451389ee144a880c5db0bb21502722c34702520aea70ec841110f22244434e0f9c8a383c0be817f1bf5383e70e81791c1d391670c8e0302f6391287fc6e30dd61b2287ec35d005a03fc8608372a1f70dac1b2847ea1f3140c3268395092943de27b87130a1e39c484550f586d216442a050f3805e1032878c4ff03aa1c5c28c42f9868a0be23d0c7db0f4143be13f801f040e05bc17d50ed8dca160c367426383c2098a875c68905f143a638c835aa1cf0154872c85b0e9320ec3a450e383a205523d5c34303a60cbc1ad44db89b61eaa870c0a304650bee1a282faa1bf0d1434482faa1bb16440398214a1b71c0431486a6a1b3156415081e8a1af179c2f18540a1ab077c02d82028a3b1c6c28e49f593ea2cbc0408bac99cf12a46734ef99df2050c09f8e6e9df33a9409e8e749c4b0ee42a483729843389477c813f1ec529565368a55059a0b546104a5594da29541658a58a1a700d40894d0b9a06342c2648d06a1a304ac24950cf833e06a40a750cd868a184c30b82f6a197077c0308202a193185423d43758a9a0dd23f9c83b0fe5431e0cf81a902a943162ac86388ed720ec3b550c3806207a2410c5510d8618e239fc35d080e05ec39f882121831fd43b6c7db0ed942fe1a1871f03b60d6a3cec71f0a351d6e38c86ce8c87073438784f70ba20d0405182d9107a210c450886f0f0a1eac44f875b10da42f411980c5018e17e42fd81f30abe00f402d80230af61514101879f0f3a20ec4408733109e1e4c005852b03e2047c321819d0dbe056433982faa17b17441a080a3046142ee449889510d142e62e885a30bf142de3838350a16b13dc3878510a167181c06b80ff04c642c63da8762a15f0d9c2828503074d055e38f8156a15b04fc07f47b5911e1ed2855d0ab0b46169468450ab977616845e7415789fe076c28e415382a606840ab50a981da118a15ac33f0569429e3a187ec910b0cec44250a5804e0dc2851d03108123b62850c06907dd427645087aa836b06940da80cea13713dc2888183213320fc844c8950ef5416e0e9904582560552817c4db10293f1e34286830a81026e2658bb8812f025c007809a9e8f3f1c81b8f4720513f1e7e383fd07f63b7a7e3d05b08123b4a7d0c19301893dfe0b084b69e8f100c1fd8ec29e2f17442fd44438a0a02ec2214f158d16117425f4efb9c9a396c2048e089deb3bd481b84071dbd3bd6202840b1d853b2e76d906f081240ca74bc4f7039e22142888e718fca21164238844910b073c1aa4007805e001c00f48798252217e0e9815490b31a040b382e6906f0d1434885d90df900de01b838290471884076827a900f14ac40385ae90430a2c06b8100903f1594020838c8e8722443a1480f8d121bf2404c7150d91201e42e888f10951ff61ae83748ff3074c0a847cb8b5e1fbc3cdc88110bd1e6634e862a8ed31da43cc47918ca204d415f478f900e1da644787ea8e7f153c01683748e7b036408047398ca204d42494729838606742878785114220f2392c3630c0a036422a46d390ca1da2368c0330705158e3388773108e222a2b0c687097d1036033809083f313fc28e419b86d2164403983f081c71a4417b40e18226006400380cd0121001e07180e10371000605e80a3000207e40128021000e156c2b084211e3e07a48388fdd0552197c83a4007804e009401080071e2640dc2aa87fc8333197c81c404d8e7a1e3a003c0270ac6009c01280211e2a066c00340018332028c026804b014a02f4000840c888717a4221451f8a0a17a422340098da21b84369400385464222000c02500021e6c004851f07ee105c78b80030f963bd228fc021012a019c0348ef51e2e15e43928efa8013156c010873903d20fdc20b82a900123d4432f8f3080131cfc3c887291012000c82e865f1f99000e00480030a3d1e6e01380250ff23c4a39dc12902991c962a280090006157c39f878f0f221c9439488570f3620242b9873b0b4a0f623fcc02700421fe43fec1e90552148e29190388ff315640139039004e148e32f8fc083db14142214007800e07a41549044800f15648224001804a3c74291855b0ff20fdc20b802103d20a7c0048007000600047a690591fb607b47d347f980421ce23fbc7970f7720ec3fe419b83d20a7c0cd8fc683db0abc2bc83d90f7607b20cdc02103d20a04003800500023e840cd8f46881b028c0fcc1f908190d4e1a9879889b7228443341f98ab6008c012802103f207a426d8ee1055239ca3e5c73f0f771e44448880889b7008c26d47b9911e201a206c40d03f1)) (q (ReplayFast.packedGroup 6 0x1c1428851df82be477633d82e8a3b7162410847358a061cd28ecc70723af422c35491d590ca1f7a8e9c1cb010a4682402c805108547460fa82e8a39f0ddc1e551cd809e031a8e5c1cf22ad44fe89f85f8a393073402784a5238f144c88c8148a38b17448cf51c3898a14528e0c71709de14528dfc3cd086d46f604091b2a33f1c448cf51bb8e2e13bc8a251b9832646828dbc04f094a03248dad0950a2546ce05181f5018a42f484e8756a3630d443b98148a35f424416051ad815610e28d5c5a32105457626b8646913f1a4c26146478386020488e915d1086064c84980c48c8b191c091848a8b5b19ec0af833d09ae1c140e184f7107a20fc3e7908910ca0ba41738185030e1aa4353889f00b615ec30380d7010616b442e87310f6a1e2c10082630c8a175442651538b9e454a8d4c0a508720ecc2fd51a7879a10aa8d2c53104f5468e05191a1a116458c06242758d1a05ac13a82fca33f45b48ced1470bf1466e0b984c0a3331aa43c1c7831139465e0b391958d020ba2897c187225e03128c9c377078546460b384b6a31f09c415d414f834606bc0a7518d82520b028c5c3910a81449e8938510a3133e840c35187a2c6422a8c2c11d0291460e383908aa303173c21b517f82c213448bec679096d45ee1ef84c0a2f31b0c241515d838645728bbc3df088545d61c283c2a2d71c0c8b5911ca27b19ec44485d103ea219c84e87cf227a08c28b9c4eb0a3545c61ef86d782e61a4c26045fd871e111437984948bef17f436b85f6a2df070c288516d838245a28b5c83f108621944369166a2d31c4484551678d521b6c2fc516583b207e28b1c75d0fc91e9e84582270f4e1f8a8b0c7132115457e2dd86330d91457688e915ba132061a8acc8450f61455e389908b22ab39c42885153814a10da8a8c86d0bf5453e0af8186a29b01a404c514b830e426428851498d0e13028a3c7e710e545160ec851aa287076428c5141810e1694113513fa272144a3b9c7730fc944f60c982e8a277144489cc84510e13dfe7bf80c6a26f20543ab51358bae08ca899cf7f0bf544c60c380c9225f424c3bf512d8cf212d285dd0bb0d5144ae0d78154a253143c893c6a9224b219441f5123a23a448684a80c6a23f219435450e183aa07e285cc84d107942de39b883ca16701ac03981eca12f073404290970a2142b63998786a14b425c88e509b833a2142841c0c50bf23dfe3af88729deb1774222452b90aa14aa765c5dd0c053a5e1c784949c4b19e441a48a9814a031a453c705114b135c28748a38fb22122450c0ed0c4209f244fc6a70a961aa2321c3450c85038601780e0912b00bc048472989ee1ca2449c1e1216522460e1909a911f009485648898e0642e2440c33b1d2d21ee77a8eca8a3313fc28c4875804e3892437c34121c11e7627f879c908f0cec85b437586ba0dd241dc35d21491cfe016873e906b13e47bf466586be19921aac33b06a908c61a082308407077c101420583be0812100c1df04010f761b083dc8a2313dc288438d86be0e3215bc33f056d07c60ee81f083df07740f74233868208ca1ecc36107b10ae619f82b8846b0d0411a422f868208ba132c1e104c91fa619d908286a30cec1a8434f86760d3a1a6c33b06990dc61ae837088a70d8c229438b86be0e2a228c36308a112de27c84b6886f13f421b47778fd21dda06fc7e901bd1f9e3f487e68fb31fa43ec47c98fd21f223d9c7e90f651dd63f487748ebf1fa43af419d908e06723c0c8470f01206642388188fb7211c41a475d908e1d723b9c8470ee5002e3ed800a8eab1f6c3aa474b8fb61d2a399c83b0e651d4e41d875290db21bc436481790de205a402c86f10091ebe43787ae8f4f21bc3d3460f9112183a3e0c8890f8120a64448828900722244014865912a224a419c8951065204e44a88128fa322543e847bf912a1efa3d2c8950f492136450884c8e6f228439b4831914220c2412c8a11049205645088148f9f22843e747c391421f0a42ac86510f51f3643287cc82d322040b44839910220e2405c88110151d3e440874e905f2244417478b911e1e2a391c88f0e452076447881c8dbf22a436f485391461b7a428c8a70dbd213e45286de909b227c36f460f90ea183a295c8510a55212e427852a8f1b2134295478b909614aa3c4c8550a551e1e429852a833b1e2c0ce47858f1206723bbc78d03391d863c3819c8e6f1e140ce41698eee05a206fc76101bd002e39b800a8e671ccc005472f8e5e002a395c72b00151c9e393800a8e471c8c005477b838613dc288883f112a1dec0af8185112619ec353883d11421f3c14582e685cb0cf417242e7867a0b9a174c33d05d112e627c84b8896b13e425a448989f61222245c4fb091510d627e8434887313f421c43db86c20f6a1ebc36107ad11561b184548a1f13dc287450b89ee142a286c4f70a19442e0e7910aa2070d1488145618a02158228ec4ff0a3943a61a190e8a1db1bb487650d18a064342875c34521d544760e690b4910b1c4c44250cb8b02432a850c369214142a631090a890b30cf442c481f86be207a01bc365006d1b461b286d09e2b140478a40e3868a038a11ec3490479111e282844687070d941c144bd8a0212f21fac36907e90fbe1b483ee87db0da41f644418a0a110221fc505087d11162828444857b0d1c15e42c1868e) (ReplayFast.packedGroup 6 0x2e426f3c34706920d0c5fe82cb17d537066c48de69b2b04f499241fd9b1207f46f34d89868a0d1c6e041fd9b1207f46cf865f1bed07f66bc92d90aaa4b949418d6b1bf235246ca802d0c0a03641ae8d5d03ba3674691855f10ea00f43f5866f0e461e2c0fe81eea64b0ee487e4df98cbe376a6c4cd890cbe36fa6bccd790a8e153c6df4d79868a0d1c6bc85491bf2370630b82a104f135e612a8d7905423702991c0110032024a990c0110032026298fc03d027a01423ccc6050f314c762458385088907ee6ae81dd068a0d1c1a18b87172607ac0fd878aa6370b2c16a8a42a63314c429d85c4a62f12b41ed531587664bda989c3490686094a872c05321ca15ca988c05d07b14c3e2ae8572a61b1e7c3a992cea6170b3463e5309804e0dcc8538052a60f035c6a453058f761e1a981c7eb06e54c0601387f50e960b3402a52ff859a0b545c352fd8a6a171297dc7c50ec14be629685350b814bde01f8054a5ab14ec31c4d79868a0d1c6e092d51af1085e2c88073042d4bd62bd878a95574bd467f84a7155516062c083d8a5eb12642508aae806f0f2401b52f3a222223a978c72d0ff54bbe25084a714094bb627e80ab033937ce0ff872692e325c416589749be34bb49778df30cbe37c2977c6670cc237e2976cd991b3a19746d052eba4320612974c0610b020f6a973c31317254b961a2834725c703b4310827ea5c310841c152df859a321a96ec34506920d0c53e8a4703ea28ba96dc34506924b3296cc3450692476a96bc55b21854b5630b8278a5a70d141a18330a5a3155486152cf80b6022a966c067041d0e361d9855d007e0e32965c14101fd4b2684a92a6a58f043c0a852c58ba217e2951c4a125454b0e19e867b10994b0638891a18396468295fcaff18a60c4c61551fb8c3e47ea95ec67b0d514aee316863321ad4ae631f849d0cd14ade0ec851ca56b068c0f651ff815647fa351c6a3241a226a92ec4c90cf21c140e191e3064a4972933c1cd014a499c28952b3807a009c02a90a706dd052e0b98693097d02be0e4804f029502b605680af003d13be0ea871709dd4ac68b18354a55f057c33d82e6a55b076c3ce52ab8e0a13242885217839a485a954c37709014a9e0e68512a3bf0c9c0fa91dea54b135c0c352a3823a18fc24452a189b2466294fd1250d5546661899198a1571f24424400780ce001a683cd0721562f32945c1c302c2132c8add15b0a1d49e60e19278a1030b3494542b7859a046c32082b69a0f42ac68c85a91a0d339e6738fed0cc24202673c65d0cce3fba55bcce71546127455b4ce78942339a94ecbb1095228ea54fc4a3153d39d60be817f1ce94a6e31f9293111621144158513031612225e5d29b1796132c570529b8992135c56d5299826a125a8e3c1c9238d4a5e2648a24a52b19e48934a9f8932129c54f52938c7e19b2945c11b25154a4624c8a1ca51f418477483fd20812d4e26984d5098e2d4a8cac16123294a3622b848ea5171c2c0e484a7238d4a260e383190e0e0b3c1a85209809e4822943c5e901761112942c30303ea465a941c29f23e94a06174908b0fa21f7a93fc06724fb16241095161839e45828c8c681232149ee0e590bd0e2242743ee8354a4f3057c34084cb24930ba49248186a3170ddc278868707be45ec8af84bd084a06ac22e85b523161102908c1bf0e06020c9085189837e1d743c09188a4eb020c93a5277814a49d60df9273a3c649c684a80c4a4271c3c0e69212820f041c086801ea2334464062413b839a13dc063875721261cdc421813b0a2549be22b8492a16f13dc24d811d216e144a936c03d03e149ae0278148a4d319e4354488981463dfc4445267886e205e40b8842a4cb095c42c526384ae0b9a930c1350929497e0958494a4bb449435351278e0a449a92dc1f521790f9e1f3925982e2130292bc15502a6043484752078b9e1d5c3ae881510e2481a927c3df249d495638181bf0b46494e0409082a4a344dc063524f8dc21b9426081ab03d949363c18186a49713948b852498f021f5a923c7d10f5946660af867b2332061a8b5c5a322d51dee26b877aa48b04ac74b524385d212dc3ed87d6a48306ac260523f82c60b9a91ec203007a48ee399879ea47315f43f651fd868a47f291bd1250a1d48d618d921ca4671dbc3f08354a46315a41d2517b8d0e45ea917c1db0e3e45ca916c1d923d9466e109820f0b22466a915c24f0b8548a62aa81e8a44f20a4420522583e60bea277c4ef0a35488e0cf835aa44342548f2521f906620fa90ed08b2437061c90cc7810fc9485e05280c4a42b13c421752138b9e029484152118b4247aa907c825107a144a30dc61b0ca5483642285108e5f046408b826304c21cba8eec15f23b9482e26d85f8a3bb0c4c8ee520982360522903c439075e17ea88cd0930f09052e289911902951e3e3c78372a3ef1744051881b102a1d7c3d9886723ed48162e880a3107a210c84e909310da47de85e91f70189218e37186eb0d9d1d563aa8862a3a71c1c18e91d2a407192437e5201879e47fe2eb8436a3fb1a3417c91fb8c361bf28fcc5d7046147de10e85f8a3eb00d40f451f38fca211428951f18d220bea8f7c457097e1bac24951ed8e2e14628f5c0a30ba2420a8f4c15f060a061a8c1c31f2305479e89b80c48b5b0c4c2d651e5814603128f1c4d723c3))) (q (q (ReplayFast.packedGroup 6 0x1caa176c2ed04f9507e0e484a70c82046c385941ea843139422b8478a83f144c420941d8ede1f1444393cb028e0a2c3365317894e4c5aa0dc4a717995066320811b2135505e38581c9094e144a51bca3b093228daa0ac4a709422f0aa09c7490f3d4fce01793f2a8231e5c3dd881ea81f100c21b53f789424612412c1cf27ed20064128800a81b0b545cf4a2b859628aa402c8050a254fa638493e885df0bbc10a5401838e5002a05c2c705a22e1aa04c4a31461501e5c285a116f150160a381910301500e0e784a327ed500625393f6a7ff039413d53fd89e2025a9fdc3b30772409a9fcd10b1ce21fa29fbc71323e61fa29fac68121714fce089801901214fc69078b7ca7df128c9b6d36d0a251e4e3a78792a7db190433853eb804e014c853d0a71075387670e8512a7d319042f98671110e21aa9f3c84327cb21b42f953e38fe64df29f0c62905a23ef29efc2fb02de02629eec027077200f499593dba716014a8e3c11d238d4f6691c83709b2b15246ca529b89324a6a85bc1c9216d46de0e291b6a673127499c479985261e6243ec54b10f94a562649294815f129405752a583864a92904c1c5241144f6188913ca347072c8d1477b861a1dea449c28b11254ef60e193bca76b07349da53a789964e9a907c499241d4e462a89390901f0d14407535380564d4a9ebc32f15a14bb61a092eca40302ac900515f89e2457a8aec32722b9455e0e691568403087410053d582620b029e9c31b22d94abe18992aea7a313ac28b51838382460a8f1c1c323c545ee274917aa79f0754822487586ba21d23cec1d70f391fa638987e88f571c643d5537d8a924df29e6c033082e4532100c05b0af608021f1c3e3016a1102930c65124c14f2e32082b4a793144440b8438a78f1bcc376862322010e8602283a0a78b162c1fa53c38ace0e8a9e0c0430371392e72593c127860ecc81a53c1a7823932725d3c52782392a9e2d02527870ee41d6904aa78339641d58e50a77f071c0a353bd8996143a467c8cf0a814eee0e081cb038e25a29d0c499274146a62e780a50fca1f8c3ae881910da46a406353b98bc215029dbc4e107be493c28d819f0346130437681eca76b028c938911ca46b070c389923491031c4c44053b38b461c0c2fc53b1814a173c21c44bb80e212ec1f953af80ce08529d6c6e50dda1b229d5c68904ce0cb417c81a905754ea62e79348a74f05849d153a5838606129d1c1c3030d47a60e091e8a7431c2c949520f8e16072490792a299fb140c28084d5099633f29cfc4ff0a06140459f8b4d098e2d3a9cec13f06ee285a9cdc5030a024e6630a8462a72f185c31c53958aa216249c848218aa22084361853b0b7d4c5e385928a8a4f12b42939316a72700640088090a7231b0c2df52cb81b24b2a9c7c46308fd4e363a18764a71719bc3a0538980ce084a9a2d389268a29929c4c499094e2982970c55300664b82852c1cd21494bd60ef854525e94e1e1528338a34b039414f91a525054e1613d82fca7070b3c9c0c1470ee60d429bfc0e502254df61dc883aa6030ee498047b7806a1edc9bc444f8e46113c3c5537b814a07348da80c69a97352c9bccddf26f219746ea53799bbe37d43338da2a6ef039413e53758b1216fa6abd1390bf1352e6ef93511a96199c6ab53738ab24dc615381e88547185c07282a304f9213e443884ea6df01042b2838aa5331cac4059298a6db3874338536b85320d6a9b4c1c9028e1dbc9b3c8410a250f5e2bc83ff095a0f5a97ec52d25f94d9662c8b010996315a9b1c7f106dd4d8623a86caa6bf1404282935d80e616441fa40a98c2e09f2053c0a701521c8a9adc55921854d66281850121514d5e1758330a6ab4d049a886c8a6a7101c3fe51118c6e1b32858c0ff222218aa560c637157b42c49a98abd09ae2b029a9c4cb09a22b128fcc0ab23f14d4601a87b6a183070c9a38510905f430407d47ed895620bc3f6534f81b21814856534d8e22173c0e5934ba2a20d529a4c70f223a4d1e89c85faa2a345443f15345894231aa9a1c0e521a542a61b590a8a68315548fa533f8aaa4cf615291f4a6771404282921d8b0e0fb2355c7050d5546e626c8083037e1c0c18f91b924394ce631f811d0e1a0b541aa87e10ede20a4443814909160ecc33851d78e0e19e48eb53379c3a19b294bc32d21d542c650f92971441203e38a880e84cb035c303828b01fe42c41325239a47215ca0f7c04103dd4c5e02e8401262d149e29384548ea31b4c3a853358de6180a999c68709794cc62c485c4a65f16242e0532d8b220fca044c05d08060222995c55f007a07ba94cc05d0af24a62994c55d076600fc1c543d98af20f6243ec2930f3205e443e876b0e794c9e2bd821d21a94c9634486caa5e3157c93652e5a5e2114294cc40307b137e637586e31bef18d43654def8ca24a626f3c7130a2137068c187370fb936fe0e0921c9b730abc6cf4da5827e01526c4c5870b8935e6386866d111a1f9c1aa4d658e1a0d525cec31f1739149629282629a771c8c3b141fb868a0d1c0fd827784ee09e400881fd8a6207a20fdcd8f1b820a6414081fd1b1235e49728d5d03ba07ec69d8db91b4a4b6c1b186050f32359443b857b0f16157c6df41fb86ba1ba42ca86f10d960a041a3865f1bde18146a092db1ade36b410d869d0f32379c43b81fb0596) (ReplayFast.packedGroup 6 0x449486d514b810613548a5520989524822aa0c0831d6554fe4f98325139154f602081f0914b1c0425388a4a86f0b4c2539436aa77137c9564783864a1e0aa9cc161243554de183831f131d54d60e381bd132154ce7ed95318cba3f7aa97cfd720d741ac32f9066aa5b073c289551789aa545a441c71311054db6385863f09324db2a95c63924315486a908a8ca9af535c16882d312e9535e4e482d512dd50cea1982d105962712a1dc26729ae0be24edd43b03f125c64b882d5059a276aa94d52906320c7c4c5552993360c5c4ec552789d610921cdc39b008d50160de80f728094e3e272938eaa4b40c483483fb20a90a8e45082a308f5548e1c98046aa430b4c61b551f861a2c6aa8ec1a1058153fe72b94ff1fad546e18f924caa3328541658a10aa2f057c9d15515918e0b2c461523789ae48da402c8050779544e12b8c92a95b0d9ca565511965232641898cd09573544455c8ac2aa23129c2508d109573126455c550f8ace0e9aa56c369295a54360588440aa171c2c3868cceaa1329e41658a96a5bf0b5496f4f49807e00f47a455079cae41241d99066aa0b32f416a8aa4aa07073c0e181c91429540672b90310772419aa7fc13d1e3150b6a168c42a9fb333c0e48a96a9f7159c1cf54f9802a00348488046a9ef334c595831319351efe3df87dea8ff0b545514ab7a8fe2aba54fca9f156d53d654a81bd165153ce16a82d114b553c62a493ea9117185c4454939a9e253cc24c8938a9e7128ca784c018946126460054f192ba127449e54ef8946126465b54ed89b2134468054eb8c664eb29f0c54d27d5486618c93e086a3070418b83512432060290dc1c1062e486c1a854e98dda1bcc29f862308be007aa73cae3063e2f92a56c5392959539618b831915ed0fc62c583f0a18b185c862406580ca018c0dc54e380660242a21c04307450e1e31f83872886122aa70c58d0425537e03781b8a9bb128c24c8ce8a97f423ca5f801ea9b70a6417e54d984ce4a5ca6bc1a9057d5356951844902954fd623d84830c2a18e29f6c00d002a0262445c62108fd14ae27284bc846b13dc9fa93bc83d719041a080ab25da1ec44458851046a4fb4336867d0cfe07ac2a3852a8f0719e426881610f0542e685c8512a8d3132c0b08728a29f453c2874bd3859a2f4a952c4d728d24a92a69c58d042120ae41587e4a9a318bc9d654cf8b46169462e54cd8386057ca2588a305c9532e018840ca83b1354448491f82361904a0e48c7918e0b3448f54c98c6e1b2aa63d201298b20643f254c3821e054aa60c12921c50d460e0831706a152fe082814ca97b14dc29d85eaa977068428d4783830a1e0c86d430186022b2c1828b7286030c5c1808acea97305bc10954398dda1b94a5c54378e0a03dc26b94388ec350dc3b054b98b7252de27886c8a96b1bb43798273295352a415f54b388b2124aa58c1a90ac152be23583c6a95b14f42f554ab86ee120aa54c1a905f9117622e83df0979529e2c185bea94b1bb437286cd0d9613c4a515439837a143c420883f0ede4224a1c8146a947160c2e053b98bca4ee2a50c26f05f1527e56f831f17a15276a498540a937004c00d8098a7030b3c9c05499864a2b423cec4eb0f394e060e393808c631bb437984590c62188aa4bc57129214e0607b83172701525613582bca9270dac1b3848e8c430dac3108540920324042a0549185964fb2a47c68102ce12d2a46c4a3093a2f0aa45c62108fd522622c90d0a90f1164247548583aa14729f7c1c31321455627484c09107073c18b9154831719049f6825727de220c0c587c32795520e095926ea7474e8c2865481a0ce40c41d59048a8ff12a466c547d83ea021c93c547b8392046c88d514f907e021c844914ea36304748d85237a46e4af2a00c2d528013f2e7ed8fcb07563f02a3cd47905aa0b445145479945e0b4c5ba5477863e2b72a3ac2eb042151ce3858512a8e3020c569546f83b6147288dd11b0a1951b613387909f0b3e141dc8f768d5706f438084d7094e48dc355529f8e1618a426b91e3064a4a7aa35c2cd171944168828510a8d3426428753a3a1324e8aa33cedd1dc3197c77053e98ae24fa2a32ce091dba518e1dc8ec2a8c303dc0a3545f86560cbc13e41efa82207baa2ec19f097d516e18d8ff6a8b3129c2548cf2a8af13ac28a544f89520474a275455810e13548a7545382364f2a393c7430e4d453e0e1830f229d455626a9154a8a31c4c8aad1550fd1513e1c3944d8c7e122aa25c70f0a25512608d81468a171c3c285452b8a5618aa9f3c57127cd511e2538a2ea88b2b3418f8b90a887065421c53e789464f9aa20c641059a19c29f3c70f27ce144a7f5c38f0bd53efe7df8eab1d3e0fec75046a18d421a747f5543f8d2e2132a1ec6811099114e06c8452826b04d41605051894a4a9a821ce6720860eb482841ef8aca07baa1dc1a10929412e1d8904a85db03ac176484783820c7c423483390661f7a926c161249a49a26fbc6ed0dca37daa1cc191030950de3e293ca8ef71c143bd543595360b54659543393b60b1c4e454318e1a46c2a17d42f184e0b34533542f85a60b1c53c542d85a62a5a8d8c1c7236150ae0328090a8531c2c9f754278b46169466e542589d21b22a11c17305f9158e320856324114cde2af932b009b01342b9472b8c524cdc289416982d2)) (q (ReplayFast.packedGroup 6 0x6fc19380812499467637686e10c0545a638491ba8f6313b495647ad8c6e0022174c70d039e221425191f283130c0c0fa87110ba20624118818d03264a020c4c7ad213a1f443ee82e9031245a2081d1f923fe20643d840fd8e2246741a740058206001407e50c18e1e430283dc193086d413e83d83b3209d4ce61b39338a92b0c1c5ac5489aaa25442a43c70f0e0a334aa3ecfc1076a3f6a98fc025263d1e662a5879890fb00a443e5453838a54d2a23c6492965431615090c4a87b1c24a855343853e4d0aa0ac64b292950361669452a8131924a43451983aa14628d6c5d723594f5e3249488826b194409a444f86c6113a397c11b0e5d4e8e6798cef09962ce251bd415146d4ce62b38540a5533f7475184091f8145362038ea2883310648a652498b160fb25cbcba1172e2b528cad031080e3b628a8d0dd084d20e60d484be8fdf20e43f74ed387f23b4a6abc70f1aae142a89dc70f227617e22c0c58114e1446e0e4911aa28f16048b44e079c0e0eac708513f838e4ce22c0d1472ac101860308580a273017469d888e80830104856504d865e4442315c6050c5540fe0e193a29bef1bb437286cb1bee18bc8804f859f8238e41dc8fda9c5b3e147164d159c8240341dc8ff294e70b2c5394ccb8a8a153481f4a79a11e0552287d041209a41e453c8e6083d707ac28786ed0dca331631b94b6990332045928b9f061e325264fd5532949326697f8a2e992f1c448a8916c9903320418d83051729320656983031635143ea61850e97eb043c8674ba583c6007a53ec2cd190128ae97f8a2a948f05840af8c9e8a1f50349548637065a0bfc1278241049607ac37686e50b921b242628d1509ce529419682ff1932143ca2384a7151e291c5498a7d28fa2852287c2ff065a529464c9517198a1c24287883d10861f3c418886d17ea4f5c5d08b93174a1a0498b94f10bf12fd689f8bf5164e325c66081f5232932666658c991652330c5fc8ba702c21a0404381f52491345637286ed03d61b242628241049e092c27391390fc621b43f287db0f021f74aa985c929ea472c68a51e9894e28ca68ac7cf0676502468a91e90e225364a6485f5178e2e6432b84f9287953d689c87e310da1f743e787e50fb61e042e490f728123454a6c9560a993021ca6451e9a3d2061c0b08caaa9b353645dd8bc717321a048f494f1880620d2a6cc5a52993340465492851819345668a8cad179a4a1460d52a983d64aa2a5cc7d50f5e47e2a56c1c705aa29c2a52d50329e9331666794fd2a1633127c3cedf201e08647c34b97860a0c6c5cb540d8dca45929f4c30f192d4f9e16a9518a27f169489f53a583ea47e2954c6ed0dca53228ddd44b0ae24d1a8a7c5710bf544e6aa9870d21153d8e16582d514ed3b3ea068a309993071c0e08a1697f7058426593a494f300fca784a718e220d52463c2cb05aa29c22f5d51505aa231a22fc50b087744e42fb4393a3e6221211ac3ad1d9d07aea6195650482093ca5686f3297255942dd8241049e160c0f5823503c652b431b8377294a0f141528567255217ac2a0845f08760e4c00f808d084d07aeab285bb2376090412794ad14f2092c2ca85c919922feca81870b27ce44fc96f863709e207aca524ccd8aa60f2a662ccc517522cacaae914f19353326aad8a15152a070c9f34bfb952a321416693e8926b0724499c70f227d08d63638f6283d71c2c0e484f7065a1a5414086ed0b922fec643893512662ea45958c9b0682190408d815f03ea08d40f58ccd29b233229f4cccf190a4fa465d5517942a2a3c54a8a2f14fa070ca8b555d998a13545955517810e545aaadc4a7095232ea9f3ca9727ce2a32aabc1cf0e26144c738916094f3530c53c54e9827e3c02a6cc45d27714e461ef8440a287451c8b44a7994f255942dd91430d8e093c2c19391048252b41bb83c50ace17ac1c9843b084e0234047829929d215028a1d565049e450a7b1c6c11ec5502658f8b5115ba4a1457951438c6e3d8e2dd94a494f31c3412591432aa6093c2ca85c90de63d8c1aa908b05aa29e4aae94d914593d8e127870d228655942dd8241295a165437686e50b921f7c3f187a510da3d8c54f9409253a0c6c31b84f10d9a160c2ca86f30532089c31880770a82559c2b384949ec7093cab28241295a1bcc7b194b9858206840d780cf1fc7023404790909ec71c343f288450496450caa985130b92165412791430496554c53c87e1110e09042c195572ab60c6c7da8fe3065a08447b194b90ae232b40fa8c1aa97330140fa8ca094f30b541658a78a1d7440ca5c90ea9e333b640bd8f18aacf06840d780ceaacb093c2c1956383ca1702ab0c7110bf128b618d83051459557650b955d1441557e2538a9aaabb4f9c5114a7994de29dc9f38a78aab71c3458a8b37292e2d52a04c5f92811556659b84a7142d5026a2c8a22a53b4a742539408aaaf1c345c68bb1292e2f328a1c6e5228555561b383650785554ea8181c703822882aa8d551060e0c7c58f5551995e0c145ab554f81da11faaa6c67902c2134425a48a3a3c6228c8ee554b83aa1b940fc55498aa24e5aa4ec3fd1f993fae2b38feaa7435224a4e472b8e161caa85cc4d30a21387624c863f21711f6638584991c3a4e823e4c33d0c820b1c12b86df0f921f64aa3d3cb03220b9aaa2c4e70d91452e0e6914aaa87) (ReplayFast.packedGroup 6 0x242caeb894aa14f429c02a553d8aca54f2afcc6eb0d9557de05195f5839a0312af9c1cd24e349c428855f1839a44eaaf7c4eb1ee9579627195e4abdb13c421255eba126210c28855e986d20dac495889f1275579e11f893092cb173c89d84d709962592af2c36906d64ccaaf1c5cf126557864219093242d577e10f9216a2d3128c8b4493186ca0d9caaa8e4b126157761b3836b2bb704ac24855d986264af228cc7170a31429604190a4abaf17a41b383690176111a28fc0bb0a3d228605488a101d61582aeac5a1227542ae0e488a521565032ae9c5510b81574609581508d7b1af435986fcab9f573c25484a314c9573e62784a714b553de25182d11049456e0af84d5061e021c8ad48058e1e15c42518804a24f070c26591049b9b10241fe8dcc87eb135c0e1912680e301c41fa45838b06161437e5437864a50daa4ac31b1335188e3708622a3f7021c8fd4cb1a9ee5254590831f196152561829494a3d347a45dd52d58a5e4b52ae6c3fb1f99506ea0d8a3cab9704bc24953258e324c9291cc55f247156cead98edcab930d9c1ca93d70a814f6601585490abe4f62ae3c3fb20d1415682a83fd1db1543e2ee950ea16b058485a55c58386132c28855c38b4a135489d5473839a51ca986d30d264d54661c795908e77074c39d418b8ae2062a7b4cfef1ed23ab2226c03f06c61df4391844d07193e8e2048fa31f3d51c6a3889a69f4b01cc2c882129f47102c7d284711f563e8c32e8fa6a5f707540948154a30f072c18d8081230d49368b180c2a43f046c97d940c86a7086c2d783532195480e0af8313030d47ee268924ca16b070c26590b5243e12d2864d0c90c7146fe3f288190b9e02948df80a50fca1f8c3ae886d018a55b403b859508550b962819202831b47ec13f40c982be0b92061c0c3031a0322338c7090fc21f8c443886d2a3219c20c5c4a30e1e062aae0c33f02361ddaadfc1a905f156f6383816109a236fa960c0a5258156ee26383cf096d49460529251276112de288921f096d528634694a0a9bf1a243ad5021807a3dce2a483b9261110ee21d911c9ed308747b447bda04208747b9430d861a1ef2906c70f241901ae107806b29bd56e62528512a68f174438793472aa556de38792052aa546f60df91bc9197232c00f55b585a20b5452e5233838e48caad6d5ad1e8d098e06e8262ab6740d42049070ab633bbcad7c65f1de5542e2c383f2a93b3a8ca4e8fc09933109ca85842e945728ac64c55ad8a7a14cc2de426984d20aea1c1c0390ab60e0aad5cb8b05962e82ad4c55f0ae528ae1a58a2aab4f071c0e58980aaef129c3859576ab4b15ec2d747558eaa4b3aab8d38d00a91d463a880fe8083077402055478502489a07ec7070b4655c407e47bd858e095c33d86292a8e1ef414a55a383aa0542aa3c7c30f9e551a2fac6a50db617d2738d5531ce229c2ad0c0a32231567e1a485e70df9456e0e1915aab3b16e430144bf8a2e067c23584bf0dc214523f7c4e907cd05b60b8816c89bb1fbc26e559b85420be2accc4eb1907076428b4a9395260b541658a7495272a4c1668c82a3ab1a9c8ea834cab2f2cdc55180f7189d0fa6345854107d21302ab2c3df0849227644e87e7211550262f283990889184630986150c2206c4249528d8dca1b8cab2416d82da007a1f5c45728124a3424886eb0c9a06a42e3854107d6130a295c3e50a55158e1668562aad31c5cab45595872217942225241887e11043769240913f05cc44f468b8d161a3c2a055938bba07b2ac8c0b10889563e14c81e8ab1b00c4048558b8bfe1bf2ac4d22d0b85561e38b8514ab0b106c416c069012912ae27d84f7027e12ac228881d1059018e031806903d9096e12d845189f213ec06c8450ab07108404b460d8e3614520b1c73100be080c0b1872284c7183413143db8af20f6aac0c02300a54c062af803d0fd64c04337926ca44f00e42ad81e88917512c913848aa1671774859927ca8a3073ca28532d8696094a3b0c0d501a6035c3b045638952158a7bdc07326593dd60ea85169c533dd47bd83b31c5151c604294708c3b193424a46198c3a186437e557f837a06fc4bc46138c26184437e557d837e0c9c040818688bb1a2c22e557b8d120bf2abcc1cb24a70c748455135837e494a6cdc0ab226936666cd8d9903710e4e3898392aaef1f9442292a6aaeb1b743384393839e0e4aab9c355032a1f843b7926aaae31b6c352556f870a4a1a9d7c589275d55b62e785f8a563072c958556b8c7e1284338556989da1452ab2c38f1d2e06bc22252b1a562031aaaec2590569513608e84a1289953d612980bb0bd253d4221526b838a49aa3b9c77314e1554e38792a6aaa30e3c94355358e124a9c4208843110e21b433495198dba17eaa8bc2d5110954562eb834109f21f843f287dd10524bb442684b309115446153935aaa17161c1fa5503873e53eca7ec5690df92ffe2e785d117fd0e1e24e8386a9eb437411e539989064e6423d54f18ba2453aa6cc1cb211553260e587112352422a26dc5d10466136c8a7c709229d040e0fa8102870f173c38485710bf621ac4388829070d52de95880c4870f20641c354b3a9662ddc5cf8319176952cea598c37063a314aa59c315064632faa52c5cf228d461e8c380c891eb23d400f52818a5a14d42df51f3873e0e9402181eca377)))) (q (q (q (ReplayFast.packedGroup 6 0x10d44b04447a986247400b8077098a1c3416884472bca2394a9c895a888f005c03b84c512c2239415cc3190c520b44386836906d6070490d91d502b2058433984c312b5005e15c8507002e0ad6aaa8938802f0ae4253836729261bcc1b4836b092206bc22395dd116637bc37181a11d4a1bac0d484c305722344466870b1176005c0e182b502c20954add82f90d02231221ac16109ce256a15cc533002616f415c895d086a128448d88d2886b16f43e1895111ce13944b185eb0572257426288b51182230c015816112ce14cc00984a1093a1c04469836f0fea1db421a8906916b16f42f589671202239a3e1c5eb0b7a0ae449e895c8bd716f415c895d06ca0dac278895111be1b0423f85eb0942234a2f5c533002610d608781e8857316f4262836506ce0da41b594930922577421a86e30dd61bcc0d481a1035e234c16684c3088e258c4ac87c312a217ac1e7896711ce0ae412a95fb0c6e4a5c23f892f054a3ebc1ad89088f870fdc00b8e248bd71a542de836729260da41b584910dd606a426184f28b7b13b427587c3116616f4aee894b11ca25844a68931063e2434aa088b48b7b13b42de88d9095255544a445bd916642fc49887c309d613b4299853d06ca0d9c1b4836b124637bc2f588e31f7e24a42de48e3802e238a491c53f0a6614f429c88cf124e2392459c36506d63f0cafd47c38a66004c45987c3123707a41b2836b054e40b23e1c8b3026e137c27584ed098a248c49288c30f8623044aa894f005605844a589310e0e246c08789070da612749b1491b929624c427584ed1236255429f85332a55252e0ea894a924b248c45981d5124a255418f893112971c7c1ad49258a6614f4492493d8a7a0fdc29989258b8a237a485c7110bf5237e1b2836706d6249448588df0806252c762492586ce0dac49e892507fa3b8c2438ed09297121c76048df86ca0d9c1b4836b11bd242e20483fb121524f61b2836706d640f4243902692170d9c1b4836b1d9a121c76a48b3894212744594017abba3ac400b895f11665554465c4a7127922ce1b283670782232200bd5dd003a005c00d8013116613ac46548b3886a13ac0de836729261bcc1b4836b092206bc22381a90dd6130c19f81a10dc6253c4a5895509f2058438086790a3a45944a988b312160294a0c4eb189da577400e80170036004c75884f111953ac627884a712a1389625388e692bf12a4aee84a311a524a61b3836b0922068428e490d929a0d941b4890c924f0c7c0e0870d098a129c16a895d108e13ac26f87e50fbe25344ad87810fb621940b081871c4a100c934492586ce0da41b58924924713ac27689231176127caaa88e0924b417c24390469247238c1b28369290a56b23e1c7c311820ff446149078cf214fc29990fb120e189431c86a70502226c07f87db01b212d2480c53f0a6614f429c83271201243695b95ac920f0d9c1b58f0b090e3c3a46fd02b090e408a461c36506ce0dac7fa84871fe123061b3836b1d62121c75a48afa5d653623e3c083276909464af825111691f0e1b3836906d63ffc2439002856b5774253836706d612440d7836929261bcc22388cd03521bac26188d10c76045421a82b50f861f743e381c302c24bb44608d652bcd10d61b3836b09220684a4986e32bba37bc46184a7124a14748b284eb09da249c45788df124624a48dc92112bce241a15cc2b906ce0dac24881af06d2524c379844703521bac2618def0a7e14cc29e8539094e239c492896312b206f40b0833f281a0b3427c921f0f8602ac3ee890d2bce0d3418d890085730d9c1b58491035e0da4a4986f3088e06a437584c3022a18ecaee8def090a007400b801b0026234446188cd1176234c46581c302c2128c38583cf0a2256ec420883d0db61f1440a82b9240207bc21a4185838205840c250618cf21c1c353503b82ae24c26dfc0811b7d40b6087847ea00b5784aa94f81867e0cec16b4ed7801620441ee4ea586b617aa72bc6c10b8922c694788b1205a100c763492ba1e218e2484c305126122c61fd88b091eb1c1495248b188123b5a287c36506ce520448495fb0a1e555472b801b003a005c00988f50a7a0da481d88b11e9224ac10a83fb1f02086c8024e579d4a395a7a4c267057a0aec37595be9d4b3f5c8338f791e952486741821f1e79143e72b95550a1e2482495c3691255143e48495fb06ce3d2428788b12aaa006c00e8017002623d4013836f29861fd4464874b00a602f4470809101020b34752503b86ca0dac7e1c2a7054a11fa458c01b0a7a004c1b483f72ac6093c04a90548a1f006c00e80170026555447a890906d222c44a1850f0b4a24aeae390608a1f5554458894306ce3d2400d801d002e004c47a890906ca0da449b850f125610b47e185a309e225227e1cfe520f23d4c7bcd30126f9143e1b2836727c2143a495c01b002657fa458c01b003a005c009955511ea242412788b1125624dc048836506d210a2495c01b00260da41fb8085012a575c774490986ca57ec7e1836b06ca40ec1b4902d2aaa007400b801b0a7a004ca2d95e712622424126824b11ea084c4a188b11ef207d4af4892b095a0ca485f8ff7127a08649da545baaaa007400b801b06ca004c47a82d51192054c152945b11c157fe05e8090abfb11d421655fb8a66004c0f455d787f63b5a485c5d10b9e) (ReplayFast.packedGroup 6 0x2bb2605c6ef035a0bec1fc850116822ee46538c0b02fa07d46b1481f87f213fc280850519f233ec2658b3c890f0fe427f85011a022d0c256817d1b550fe68578dc907f236dc8d790af1b92100468685030a0a154c2438d451b8a170429a93ed074d121e8d790af1b9210046ef8d4525c20ea46ea84870cba37aa243cd5f1a9611ac6e884ad01b2121c972881ea15f4cec8d44d0da15e14142808d0d07da37228d8c03d1abd42be2008d451a1f093c04b4d0da35e343c2008d4507f236dc01985350a763ac42818501049e4c8c04a8463002a37448578dc51a1a3752687d1af0b0e3722686c4ff0a06140425684871a1e134c68651afa35237941ff8dc8a353140428290a11bca102c6a2519999fa4e7a225c44b0c05462e1a284ff0e2e1a242b344e389c64512494c70523912336466943b057e1b84494516f8c02562a8b1c2a72b3545562699450a26708c436d91d0a25b0204939512389a6472a88dc6872849443e38185a12589441e3a692cea20b04749c1510192ca1b8c81150fb89d652aa878c4a1236143be8b191e483170b1c0c5500381463fd2430c5a10b01217626890028f67068c0fc4753839a028c38784f70ba2206c40a91f70f661d7c41e8867217a08cc06380c52aa6144496285fb007a008c205857b0a8a0eec2d7885d10c21cc433787490ea64c9c9788055259e057cae047c789aa1f1a871c45709213ebe08d811d1f5d435e844957ca15b07d4a5c91dea14f01149e0509189a246ea847c70f22dd41ee0419188a0bf02048d0504d8e324132823c8490fce545a81ec44f260540ee05c801ea05b0c6c8e5502b89e20022762d24f1d89409e165834ca047115c93784e72961400e0b0912d1066211a7ffc161038612da7fac1cd22453fc6982838a88ab036422a42b5899a173c15a4fe38386570a7e3c4df0a3606849374fc389a657527dfc1c5009e3dfe7bf914e9f5f5044a9e4da5804a36922b3c56729f90fa619190da8027004c1f4468b80261a2a1f5c01307d505b6009816c9efb004c8d74a79802629e26fbc0131bed3d6e0098fe2974b004c5d24f0f802653e2785c013297d3b8e00993b89dab004c9e34ed180264aea056c0130159041e0098106800f004c0034ecd8026435a762c01323153ad600992569d63004c8874ea58026440274dc01321dd39c60098fc69c4b004c84846698026423a2e3c0130b8d007e009801e8a83004c2a045f38be61b743344def899648d24a8c1c312a1222e298888a91eb070c47a4dc183960d52472c70711c9242e2e8890a92cf0724adc46118a0618424b2c6872a89258e0e78e70823f047caae49618e2654b24afc68722a9257609390e292b7073cad34269825a09a24acc423012d255e389948688bb139422e40b7802602da4aad38f0905254e0e1910492a31c1491b488b8a6e222a48fc2c7123d1cbe0f0872e929f0d2c9f3494d8e1a525a4a5c2d528612526385929a914b06f44524943859a482249ec0b92a4524ee386949092730b4ca0f40b1816207b249bc0850b4a420a3e1c70f0f8520d6265883492631744387920b217924be38d9456925b129c88d492b857a0aec371892983420d6a493c1d321d10b8638785cf2266485a159c37708590ac617082b10566426a492d57b0661248e3839578923b1c54ace491b814a4ac2486c5cf0b012426231847c8ee7072c3888772920f072c53849018ae219c247fc1af0479239e0e594a491cb0c1ca6c48e38b9e5582470c24f0b81237e2e781cf228d236626a91ca91a70abc74d48d18e06168c35248cf8bc608f2466c6eb0dc60ca491182f8919733d459b84d119d920be016882e919300b406c882f905e0dca462cc4f110230da461c319168d159626b88808083159402048c19d66402c0bd8f0c9177070c0e081bf13dd22d69dd834c91671c449a54773a35229c2287c1c70ee64efa009c0130a1d201e0fa82571eb51f0e0e691ea8e4f0ee47be467f867605846e04677804e429a2f5c6770cea1e322dec571268d158e32082cb0cd914fe37586cc8a7b1c9c02a45398e1215c42b14533838e29c2276c84d0cfa19fc403444b8b2a47621c4c389089642b2223c4f1090110d60e983cf865643a21b5c70b27790d9e0e695b686cb0c6416887e885eb073489042b98ba245a215ac8190fb60f3c83d917c82cb0b5442341138626441a049c16522590076994944c802f0bd417b819f0dc20d6a009c01d06ca004c1b58017022657740494251a8be43a2089c113056a0dac00b836508f6043c23c853f0a6624aa089c017003a0d94009836b012711e423d82a90225005e00b82b90569006e9068870802f005c12892b70036004c275809284a30ae4128849d06ce55542768017088e01dc2628943129223842d084352075111eaaa82b904a2137c24e893a886b0704388951a86cf0ae4128849d09d60d9a1b4c31f2b790d9eaaa893685730d9c1b584910342524c371836503f20f0c4af95dd11962322128c43511ca111c4ae81c3057224c400b807706ce0da44b08539017a094429e84e52a1a23fc4ab85a312c914f64ae89610e0a23940e184c506d20dac4a684f30b42227c8cc892c8a73005c00d80130121111e15c903a886b005c278949a857314f429c85330a7e0ae446784a712ba13b449189608573005c03b84c529862474223895d0e260b4447282b92436)) (q (ReplayFast.packedGroup 6 0x377c0688dd908ce048c6a587b7034e11c42438d8b129234a46dd8141095e4b2c8d89570834f357c0db81b3034e06b428191b1077221d43fa93010e9636946cc45039a4a199c6974501a942150227fd3890a5e430a27aca3d12722e3a257c3b51049121e0688dd908e236f2219c76906e5085600c82148247048c6c94151930212644be41239abe352c1488ddf0502048c9138dc301f634d2091c6f503660b046a582830f6e377c0688dd90dce069c0a88a6d06b611c436290c51a4235ec07dd30110e903463db80fb1aaa03440a08dd481a3355426285030a0210cc2419399002203442ac93710dea06cc160812307ee377c2198d8b095e1fd43b6802d1b0e05f40808281050e13d46ba443382460ddc07d8137036e06cc27f8503034e06b454f8d9881f710cc09181b3034e03ec3db8d29029a0ddc27f8503153e34ba07dc0fb005a352a07dc7b706da131424186f503660b046a58ddf0a92048c1fb87fd0fea1db421980fb02f605f4243850501ae03fc1418d248a0b35dca888d36890f1bd40d982c1054213d207dc0fb000a034406b80d905024e6c8438d7c8867352c2eb80f10a0a10cc9ac8ddf02460ea41bb84871b1635d42a480d7105e43f40bd817d051634e46c395111b45121e0918377075203c4282843326b200946ef83f7143e1d1c3a586d30fea121c06b828301fd287e01291b100a9175e078850508664d640d381b3029a377c0db84ff0a0606b454f8d7f1b32035c1418d951b7a11ac32f8df48867069c0d9814d02460fdc27f85031b2e10cc6dd8377153e37b2282c0f114c6357c09183f707520ddc28292b31b15141607881a70366053422485051abe00f401283a900aa1d040ee80d906c61c8c0918377143e12b42eb935f07ee10cc6b3805b158234f2531c1a70366053427f8503153e37522ebc12307ee13fc2818d8d086636c41bb8a9f0bad287e37a81b30582069c078814d09fe140453a8ac1157a287c31b817b14c60b1c69c4ac18ab213fc2808031158207a2293c7b9103a149a4a4c949005a009c68e49499a9e00946944909855e098a162c2c51909213e9c680fa904b36f41dd8d28903f33c42658b3a8ddf128c24c8cea8a0b131423e44f58ab2185c25cc27b002207a2257c549005a1ff2243cd2126fa35ea219cddf1ef2357a1fcc5cf0e1e454c81785f887df00ec29e4249814a173c8d5418f838e4412091c3f9098a1bbc0d984ff034e06b437a8501031e12bc5dd8d01024631641f7844926b2121c17f8909252e41344a48ca91686330c12482bf19264b1c1648aae8493070427f85011a021a0419e850519f6140c67f84f50c7e1c341a687e50fba1f6c3e7884d09724a142198c0d20be0922243c4c512121bbc373911087df1edc27f83f9095e2424262812318b218dc23e41238246131437786e707de1b2448443ef850213fc28083f9095e34042828909168618cc9a8935b03d2121c007801107de4e6c69f84ad1a8d121e0bd8d548247121c09184ff07f212bc5dd86ef036606b437a890916861b0c1908d7705f232a415f9512890f1edc28085032152048c2808505243a13fc1fc84af177624245a186c3064235342438da68247242427f83f9095e063c09182d1109d048e1fc84ff095e140c67f88250246324c40f8aaf0dea4632412c4ff07f212bc2808d010dde1b9c26286cd12920bfc0c78b43049a330c0e08824929305845a1484f849a330a412c33b09fe141467d84f5069a1f94976819d104a303240fc4ff07f212bc40f8b42904b0294124c2491405207e07b8d4a8df356d454782d31871175e6e584ad1bd912be37c84af031e0fe440f85d70fd3090c57646f9895e063c1fc81b30dea1be41268b270596315a37cc4af07f2063c56a86f90f93093459346f99212131437786e70df20bfc18a86cd0c6e329a37cc33b273e0fe431f870b093214045a086f90dce13d428287e90fba180c426921d0962372a257c3f90a02132c67e84af198214045dc831b03661bd424c882505960b0464844af849a063e3db818e88c704749b4418f87f2131437786e7103e242467c919908c62d142e7870f031e1b242ca84af1432126c49a44af8dde242437384c5103e173c387818f0d9a0bfc36485950a020fe45a0919909ea12bc8a38b2706562c7419e86811c3912be17f850107f22d0448484c50dde13d40e78b27209a0cac6538b1d0d021f2439d8b12831f14041fc8b412332242427a86250c6e329c24c863f1a0625243ec9293095e063c4274d0383661bd41638c5785822c4a231c46318ae355267ccd5508c60fe427f8b4318af05ec6a2490987f213fc2808d0d1a1234042688b4288c7355423184c509fe315c68189091a0e3792484c50107f213142318c571a06341448484ff1a1633e45a34d0d9a0a2d1c2648b409a0b132c26b8d049a071bbc37386c926424e6a62bcc570a0214148508dc898af118c6e883f90a0212b46818bb918ae341467cc5a31bc9315e28083f9098a1bbc0d986e7034e1b2431b8c57168203dc0a68aac994f0fe427f850126c924265dc84c9177d118e6058463098a140c28093211211302e29d85310b81118e2e185010a0a42841fc86f90dde06dc28181ad0aa21b0c2e0853b0b124c8417d84631aaa08f46058da71ad205f46534c0b98161bbc0d682fb07f2121c25684cb1ada329e58e8ad503ea) (ReplayFast.packedGroup 6 0x2c927b1c70123a932166aa82c098ff2a9c63ec2d5197d29ee1688c7c94ef0b441638c7e859f0b541658a7a858b3d8c64242c3858a0b3c53282c314ed0b3e16482cf1849445e13782f6a22300640b793849f9f100c7e750afa15e2bfa882d19520c90c3660e8be717c20c345f64c8b991633d287ec5c70925439625384a3151942ce0e48a8ea15f2c6c59d830d16211a8e38286a2a14f2e7c1688b769d632e7c1658b8885cb16dc38a8eb11ce20b92850ca3b05aa2e9a6c5cd8b090d407e5c2901f16e93d9e7b394991755254618989509ffb3ff45d3504797620e4c5cf504397024fc45144fb59f6a28ba5cec26721d50c161828b9ca03f0c7c56550078d0e121a800c6ed0d9d3ff6a3b8bce9f6b28fc18f8a0a9edb2ed418f8ad29ecf0c6418b8ae0869f4674365410b8e1a0d3a082c10b020a007a7afd04516a53d6ea1c891c924b249419c4f09970212645be4e3f8c063b2c9e24d89882a3622465c5491951207e71f8fad027a3c22264c8cb0992207a067c1d9019d3c9e0d480751c493c2e6f58afd063a2c3277ec30f15f93be6181831b16393b26181831b15f53b0638291289d433d6cab34e91a16649f400a83a6892319342b5412f825e12426bec64d1af93a368a68fd89d17345410d8e2c9c5f38bc19c46fb8dd21bec3014e578abe01349784e4f9c9e3cc2729c6e32669393e0138ca89b470a646d14e31853a4e5a717c29b1b4538ae745821b1d3938a61bb8aaa9c4f00cc1bb8098993b163c1084b23993a2c8c58c83111659387670e821f04363a32710ce27043a380a70eceb3043a3db270ccf611d4608747ee404186be010252eca5d094e31621d6c21f04363a421d5c3ab043e08647b343ab9f7608747af4235846a0eb410e83aa9c2f0a646d84e079f763a742048fac9c0b04ac3294b2386060c745914c9d86360c9c1878c9c9beb37d465f8311192937ee38a86ca9beb0c741818ca49bdb377c53782cb151937ae18a832106462cb26f2c6b50b0a17126efc2d5261537660f18f0a9abf556c54a48c79abe231c5474dd58282050c70b4d6d8b0e07b215fcd55057d358e6b68d629b7b0cd4a6d833885df01bc1774d7b9af627f25e9cbd305a636f26e8c1a503620532248c45b0921346638587011a31372e50882c7141d372657e82c7161d3716084801e9b771bac6dd46498e2a192424341019e063f547518fcd02023f626e1c5830b7d36f61638a4285e3163c1784dbb8b2635526dbd459154a128c5614db18d26508a17ec29905fa05bc0b58ba49b57154496a85be9b4f16ec2da8d548c93159c1d286491d610bc617882109b470bf419a4c8b9942322c1868c4e9b3302045854d97a41e27526cacd55090d363638f90e0846b363470383b90469364e7309041077241e26c6cec11d920ecc70242c598820b1454a4d8b85ca19342a04d8789ae2c026bdcd7b139535fe0e6872b8c820b1c3954d7d872a15aa6a3d38b00a932166a38c849af7264c500943712ed35de0e4897484eb09d417e86910a8135d683a865f20e134866908e21028239826b6cef91bf605047064d699d563a841ff8ea69acf13c42164d639df238026afc2d5059a31fa1d1c56707453556327864b0a81054697781509a9f16242a04d4d86ee170a6a5c6b50d7e121a63ec2c718f9351e1668a949a8b0c9c54c497d834606bc4be814c9a3b3474686c1431a1912360f594a6808b01142464d2f9a5e351480f86612029351632f8667203134f669e8eb28e4f197c7fe43aba0864fec72783ab1ca50eb671483ad0e4e38aa1d6c3ab075a38c269fc5c50d06150269ed00b20023c3408090069a73021c04289929a6f02045924d35a8ce3a8a697cfbd1f7219747da4d298cba3d9235ec5830d7a1712692c2fb0d2214020cdc19b1e8d322664482cd153134062aa937499ff340467f4ca7994e3aea690c143027a3c9a68ece190282390a686c13d1e21342e71b94e91f69341e717813d1df914060f285009983340c6608b249a070c7418d8b3a9a030c74a4a4cff93220c9c4f94cfd96720c6c65e4cfb8aa2395a67cc6b70c2533061938cbe995300f42af90e4994f197c75f4c9397e60b545244c919e923202635ce710d912f4e5e98a4098af0b1c6424c4ba8162dc41658b749773269416589a08a4f05042934bada5be54223a8cf0308ee3f7a1a9c57b06a5149e1578892820303640bd80290a4e1d8c080408980521d4404441b38366128c24e8c6a96a752345d784991761132626b84c916692b060b78a7582d6007a246c48d246129b605680ce83730d1c09481b894c7411ca0b4a1f8496267a4bec105021602da466c26706522332295c4570a55252622b84e5029520de26f926f0dc6146a417cecd104b02dc11e480f807e0ecc3fec13d004a01523dbc54f222d1db664582cd15451da6344832b0d991d1e38f91648dfb1bf45d98bad0b422ed237ed42719b616a467b46f598820cac61840d181a2429a2b3c0d10acd1b9e068916e8b0703442c146bd81a21af2035c0d100d50636068818c8da70344acf406581a2019230cc0d10c31184e06886128baf0344a81450581a2203a003c0d1000d140e06891fc895f034441b40e181a20382243c0d10df906e606881b886e72d4c686417581aa05d408041b78a920dca0d9cc4f0932312a0d6c0d70e65069e0b091268247107c36840d1a6f2))) (q (q (ReplayFast.packedGroup 6 0x54046f64e919df6518cad94b0f8102253e4a78b0f059a2852721ceab1c853a2e7458f869bbf377c21486031d9644a400a93c49c873a4443a83cb0606093472190a32869390e1e588751d220934767824306060fdc72184291f4a3e0c8344e919d223aae181950094df0e844b882c514de424c42194729d2321d41e58303049a37b409a80311ca60af41608f7d21b204b40348e492a4a50d2724d3432355385e2f683f7194121d62f68f851fb63f047988e390a9248e443a4ddfa33a392c76583a299433e146504da3857a0aec6aa81af0b0e3c9a681cb231b5133ee193831b191133b64d282d512d50bc630082f10ace3a42282c5b10bfe084474885690a092a8e55182d305a22a52202cfc5080a101c2048fe8880b3aac2028ea6998f385c19c42fd866a0bf419c4ca19fb63f0479893d91d452fde5688083134917667578f6b043a3fea280c6f9118e079415e826b1d4907f6121919d0df6180c2b385d92446534c0078015003201bc663850105f204d40fe827a9547310416a8a6494df07348f2921726362fda31cd01d1ff639246658f408c2306fc4c044ff839a070c4b443038796093453784ff079609346af86010bfe16541278f85253a1554181933f0c221b1c8bc461185fe256c1a687df0f4a089c54f930b1b462a8c15386110c712a8e241847f098a115c8eb84a719d90c0e27f824f079609342aa929d04863e146af8a9f0c0217fc55185b10b72336468184a7060633ec31b935b1d190c0e7c29305060632846f886891b152a8e1e5824d253a3e146af8aa31b460c7498293511a152a8e5518aa7063a448c71b8fad25663cba6d1c4a719e913fe12684ff079629be54f8d5f026a0b142518a6e95772aec24c8ac49a533abc75d8e7f01f6380a27fc4ff07963e14127882d19b1340e4ad89771546292404290ef110920b6954914d006220b227fc3cb253a09346af824f09fe4d4468195cf062a4c149f98d289a073e141528f5b19824c1227fd19d07962a7c09a929d049a357c1fb8f850486093c68195cf062a377c27f8d29a42a0ce227fd0c309fe563429891110661340e8ce83f71f0a093c0f18f5b1a06377c1538d29285610346d14d2988523e946944f5b8c6e3d6a6efce371f5a3cbc68592b294df377c1658a6ea61725dc0408a16a1cf439c2b953059f7a19747dc4fc98c5a18cc2a0427f84fe4b8cae54fc59f923f142058e9ea6073f74980cfd908163a8a8a6d14d1f813f362018fcca5db38e4975c13f1e054b969608a34a5bf1b042e152cb863634ba963c1d30e3a0d6a95dce5323194ade23b95fca54b0a0419c5211834a06c40aa512b86b20bc42434f8b834644aa741c397008d082e105823c8b5b16b434743a1826a0e7c1d085690581390e7068ee71d8e3a0c665c5492421248699593dd0f2e02149f1483b99963a3c41d89211f16390c9528229077248447d288b0907720ec7c58e4307724a9241dcccb1f162484721933726561e5c3f992a50b4a20ea952cec7043e3fda721ce0d043e390a908d30110753e2e773821f20293da62f48f68808b0af402282ba9f0708747c14e8f9d1e48447c58219202d484610f821d1edd3a3e7478ee904363ada7b4c0bb047938ae8f885409a533da47158ce7043a34a266cd55f19b108261049210a5371554997528f890e159c3295285942644f45064ead9aaa0af2715cea90cba3ab21d5c3ab1c563aaa93ec68927bd02660338098a4e7087c6b1526980d21092689c4a11a25495e9c68004a49f0f34207502faada40bc9d852378b461c0c84852358fc621b490f4dc582223712918d55118c53b061bb921481c3032c07046ab8b46072438584d7114a0c9c3558ec11086197c36d93e4a3cf4ec405291e6a44708dca70401b803617da8fbc32323ee4eca90fc5a30bed47de36d88d0a1cb174449940eb81d60bea6afd0e51abd3a367468fc094eb3b8c21f42f785ee0be41038a74a33350f41aa4319863232fc1928b249da714ec8cc431986320c5c59d43fd87fa3b4c8fb521b9d9a08f2908c0b7119d483656e815f1731331ea8786029187230c61c8b01063e3172461c8c3198e0c9459348c3862e230a905c4eb085d482635b86ad1b2948067bd84429da7101c7694e3f9c7e10a2112c087044909d61c883e10a8105ae0b582749b771bcc6dd51fd8aa2160c35685bea00f1c648034613a97a184a8fbcec3080240a28efcdeb23ab0c9c18d8c4481cb0394aa751c98d8236aa8ddc4d5167546c636d91d89edb3db45cf4d95868e365278dd00b1db605e478d4f239dca05e479151af85320aea8d5d48b12a946a65198ba114c62eea49ac5d11269466629885bea22f3b8c2224ec98e1a3b22878cd551ef9417e13382f688c7126c2314fff8636417a7b3c4cb1ffd3b2616a90f08cff070433f4d19a99e501a180cd19060137ae6f58f669a330c54764448d849e12320bac02902e9341626a8d048ac71c342b1488b8a76222a346c68d222d229e3848d188d1f070c453452b8d1e14aa8c7c12d231d1da638c876889c71c5c2714ed786c23b5a457c1bf115d19fe27c867e8a530cfc90f444d8a52113207ec31d01f9058e0ef81628ec30cfc3b04dbf863636fa8b7c21d26192ede5dd8499176d066e1fb819aa147428c834514dab9a3f72894c4e5085d415e261846509810ff682b8edb07fa40ca893ca8d01ee) (ReplayFast.packedGroup 6 0x1bac37986f71b150856348905e83fb0c3c1938ca4831b163c1798215031903b634584c2809b1c541a74043885207f407686c70b7216dc6f2804d0b621a4c126882d07521c5472585ff1742362c94786490bae186400a80432b26542c0a5856117ea0cc2076c4bb009a10a40fe85b70b621a4c126882d0e2a2ee47c28e4b1a2a17fc43a80ed0c3e090c282899128c903b608786370556120436680ed221921d67258f850b6216e42db871510ea1a1c3448e7119fe0e6490e83fc897707f421486b3009a16dc41683a91c9617fc25d91f503d23744006864890eb48446c541fd885220b438a81fd026a3aaa0fec91d03fa21d4126882d17720134127815328ca0a94a19861f010a020453b8b00923b20b42148bb907521c5448e8e4b085e3b2c9e184e9176d07f643a882d075210a438a8bb91c9607f43014bf7810237220fececb1bee07f41d08e8b0c3d2e861a28dd1054a0cc2416c3cb105a2e842148bb9049e089c5fb8ca10d86519a650c04d25763282611cc23189d32861278bf7105a0f2c113824d17422ee428182a728cd2fde5dc8ba1049a20b41e5824f044e10a438a804d17ee16dc2d886930a06090c6508eb319021a2487582a10d993286360946697ef10a40268bf7231a1bac6fd935102a52fde5dc824f105a0f2c113824d174210a4026850317ee328267fd5ab18af3be49f48b2698470b4465d4bf78d1237ec9a890cf22c520b62148bb910592ede00a8e3e974310a45dc804d026e093c2f6882d18ae3aa474f8e011cfa1524013883b807a157c873482d8b724852214c429009a054c3d4d4c326811c7638e8ffc885301345db8429279e1c6c7554429976e10a44168bb9009a093c41d824d17423a44a61833917ee054c68a8deb0f52308c0418e45053e2b2a5dbc429049e093441d82430796089c7b68b61134e2e7c38691a297432efc56a8bbb2b562e8426b831f026a2edc87b4ccba3be3c2a41dc24d009a20eca618338907701345dc882d048620ea501ca0301022d0a41dc15310764d446658cd199ce087c6974ccb8cc2199c7784c23859651123d4c2ff0f5226944d895371e9254a238ec71d19a20c9c594471d863a0c6c5ab4639839a44b2214c82d177201348ce8e530852463431c871d04863e946118e8b2986187a611d387219e36f238ec6fb0e3918e60268e53231a2ee4214919d07ee20b412683cb1d62140c1218fa5021e433c6de82fb18462c8c31c8e21043a3dc47b58ccb1e51308e17d8b231a511c761d4871d1bbd20b66118bb91059315e1e582269847385c5dccbb9009a4b440878c229773093c04b8bb924d256325dcc24f012e01346118423049a093c879919d005e50ac1e5948526a2315c17d8bb919fe3454a8084a3291133fe6408d2e98af13c47174c2382a601325dcd19d123a37ec6fb935a952724ec62082cb184929ee05191d293eb39c4365493b85a2315a458c93b15991ea667f8bb88d2735548c6461f849a312a281ca7b0a0516ce4be823c8a07308c1658c368a03140c71544bba9860132178cdb11f4a227a113cd3913e902e605c88b1142902e618d8d44809b140425d824f049a15541e58227009a171405c85850b12025c17e833905e20e7e09891ae809b089c1e585010bfe1554026824d09761c6c12785b1012e3aec178c8c71bda343ca3240b9844e0f2c28085ff0aaa093425d824f25fa4c642e2858705e202e41cf8e4b1d9e187c1818ded286a02147a48df5012e34a2178c3cb049a12ec09a8ed4844f0f2c28085ff0aaa090c026824d0b2a12ec38d824f0b7216cc77d8a5512e228ac6f6894f1daa0a64725808119f60cd411383450f521e0434982f11b622a4a349ca2b129e33ec4b88081044e1ea43c083451b161a4c549d1c315253bee6aa82c1034245ca76aca2b1bda253c67d8d149d7736546aa86b329760b02549c1bf030e05845494eab8752467476586fb0bae392a687c971010a28aa650cc811a511406755804d049a343c25d871b0c063b2c729850110f63d1c26f924889773e1465083f71d76093c76a949d1d1a161c25d83cb049a090c2aa8fa50b8a1b1c69c90df19023a72772cdf5173e2e541838bb499433b542f68ca09dab093c04b804d0e363aec21185149d8f33047b64ebb9d56343c4164d399a7251c2416c24f0bda20b46504d0f9a1e3aae026920b009a093cac680692a4d398614c8ed49c9328cc721ca4b151e286438680a31ffd34de69b89ea817307b453a80b90749364e02781cd2242259a350ca0b05922b3234fc6a11fde1a7c7f448b1863a289241dc83b1b2620ec74790411ea6398483c8fa51162332a4c8c2191c5910b6569831317290e6e7d2842c812b04cc04a4303a9e6548204ac0b90735018ea94953f1321013618183cb10ea093402695011d9d01361268e430aaa18042ff887507960c0c127804d00c602541a39501286a465430f80851d8e3b9482a86bd0b0e3552537d47f1975187e4f5812d85aa25da04ac9711bda231c042946480c70f2c43a8e43049a155430085ff060616e42d98eab026a35546ca82bd0582187c94190c5025a2552026c3cb10ea390c12682430bfe0c0c12785ed00ee00c4724809500c629bc6f682ad0742412483390311e961574a9e8549009929be5378e4a9c93390c96883cb10ea09342aa83030b663aac09a82691aaa0af41508e489d57)) (q (ReplayFast.packedGroup 6 0x298c1268ad08f771b9437989da8a230ddc56a407faaee545a00ec01d049a2b7a00ec01d1416001c81d8ae10e321eac03f84c5098e2b6c343935502a5007638584a7282e21043e28887003a046c16689390c8250349b48acb0fee095412580f10c4a40ec155832f15c1007611f8ac9003a092c4c3401da82e210c84981c90146031c02495f5159a21b441e8815213a210441484a70e164b142e89347080610dc119856d03e204d43cb8ad90f76007203fc70b09ee237409b800703a6261c0e68511107a210c84e886d049a2b7c11f90e915920cac1a080a3276a42f496285d129e22b3c7fa807f04664d242af803d208a015456c87410c7e4bd433e884ca077261c2698705039a1444421886d221e40c611f8ac8a03f1a540e981d51bd62b448aa8adca03b161cae95013857a185c2a042038af6080a485d1431215330e8098cc3038e2aba809c1cf21654046a358a3a8d531c1c35450018dca40027fdc3cd22a53f1e84a80c29e47137c22b8fc70a361baca2e40b5835602d272ac1bf0106060a1d8c3b1075e0eec72a4f119e8224847fd43b1a0a60ec473440e1800e0382311c6e30c4500de2a980368b1f163c1094e759e2239d47914f119e223adc0bd9012a00f1b74a144ffd827e39e27fcc4f306e6402a7f8ccbb06362cda7f5c36917913f1665e8b3919de0da467b4f9795ba555c56843eb86fa0faa710d49f17512e4e55e84a909910c2626a8bc686030c041848b931c413e1e9738baa9f074f6c9784f7d8abe07c26b8c219043e35c2785d1cb187138de37286ed0d951b6636c866a9c2b159c1d24dd1807a38da6c3c05d07b535de2e881c322d13446a0490f499433fcc8068e411e723de47d8495d997a555c679468d99ea555c65f44978cbe38520e8cb372aae2c92065c2f3092d001ea608006811b038c34640079aee0f2c1258d1102a6043406581d102aa02349088f8b12ba001c6bb86911942320493e8ec69943032c6bb86910496054c08785031f6119a66f58f0a811f32845698317173d0236046808f0cd1328618a8321164910b62168dd1194110b662e8d8718b1032e1258153021e0cc41a28d1103a2032c4ae90c7000e10b44924f718596309a7b6cc4f186e31345bb8def15fd3dae31691169ebf38bc9ba4f0b9e16407a216d3ff0a624a0a0fec42d03fa2cec1888b1a885b10b45da4b9397260c2c5684f5b8dc61bac9b088629ea708f47b494fa99fb33f45d94f078dd61b848fe43098612388271fcfe71e0e05ec7544d779a2200cc2ad94c303d134460e8956702a9328658684d518f12f1e5e38e3f1775133e65084cf26c91a36346854098e316a41124a7799e6127468844cf94ee133c63849ef8bde50fa4adc82922ea51320d7c95b1aed03be4ad8f53038a27ba05ac1af01de02d2308c1bd0c213d4e4ad8d7715293d2e38285129c3b38747c34481838a120276fcedf1e3e05e48074f478032116c87e4f0ba3aa3c2a794c38f14e935de0e68d76890713c42414f278c9e1b4a6fad3bb142929ce5398a9094ef3284584453f8dc614fa266cdf518810dce53b837316862d5c2668b509e374a445104f0193aa12644e84dd189a61364584406d80da445a124c7030491342617993a09a0b37448354a779a0a29da2f2c64d1a110e662f283989dff0d0c8034efd8e0e494a105c0b30415163619593248477163411d438986c60e22158c33d05613bee7af929c9df306fc8974ed586be3fc2714ce29153d2e761968b9c9d97172c2e6878a950b129c2658a849d7708649674cfb9702129c51448ff99f6253a135c26b1aaa0b0476688fe94fb0b5453e4eb18dca4ad2755d13d163d3a7e62b817f02fa39ba136c26f04d9329e6538e9c96330204584430986420c041848b1884f32e1456584d7170103ae13d80eb04f13a462aa84b89183230478d4c579e023edc0bd8e9c972f315c5cb4e8b95a22b7456f8963130d1c9e3938ff89ce7021c04289969c7f133c56e4e2f8b1243ac8ed418d831a121a715d2011ed1386e0a081431c3513fe0e484fe9c430c046148efd16e9385e0408b789c0302144c5423b8476444a6fdca291702298c5ba42f38dc60bca6fac1cd13913796a978dd12a65377e26a90a49ba319843339072927b04c449e43919aaa150477183910ad5365e0e693ee9a8b028c29445238a4640d2694cafd05aa283a68bcc4305aa299a247cfeb091d29dea768a769a130e542474cff8ace0f22650cca126c9315662c849918a9328626384d5160d2fd60f684410bca0e925dcc98b09aa27525dbc0b5123b3b8c0f6485d88922172460c91d11812e868278e6282db068c28b40e581ca46aa076c16d01d92ade2518ab68c3715a430d4a779a12133c68b4991893231b248ec17d02fe39ca43ad25700a920be36d913a905b27446cb896e850f0a1c786901105163e5a415c1c30a251fde385866c851313ac24140e7890611e407390d2850f0a1c77f82931f550a1e14382891e411e4e97880230def1e4c9674691aa021a441da83bb1c991a4681a83b71cb11a2e95f868b2a3e2cea345c32506163292324ccbd19ee0c7c59c40038006208c23d461f8ba2214205ac0b52075175e83990390772397229fc6e50ad51246371853e87330e64248450585e6124a261c6710a6512ee415944c84db09b4417448186825682214c08301850d3e3fb953c85e7) (q (ReplayFast.packedGroup 6 0x8fc56485dd217a028c9a392c50af603142b785af00461d52057c05f1416001c4c381cd289621243f38ae1015e2b2c1b28ad1047e017c5058007130e0734a2588490fce2b840578acb06ca2b4400e813b1086424c41e909d159217742e890bd01464d1c4378793018904ee570805f1416001c4c381cd0e562b2c057c05f2986282a02fc05f15ba076c56f819715c21c1427b84a7282e210441e88431092221c43687e7295a2b440578acd067e0b3432094410cda08fc4f792c5159102be02f8add03b62b7c0578987282e21243f394ad15a200744219093107a427425381c9055a08fc56485dd0ba242f443780a3268e012c97886f7018902be0ed8adf032e2b8402f8add039202bc56a8fc30ba2090456440af815e473c56940af815e04ec56540af815e017c56e819715c21c144b388490fce4a247fa413b80be2b740cb8ae10e0a076c56f896710921f9c0ec8ad1027614ca0ecc24b015d04ee02f8add032e2b84252813715a23e5c35082ff060e0762057c05f15ba065c570870512ce21243f38843212612940e48137130e013c2ee823f015e2b447cb86a111ca0bfc0ec8668815f1c14494813b015d076e1268ad105aa017c56e84a70725065e02f8add094e065c568869500be2b740e4801d282e20f4421909d2126093456f823f04962b244c39347217a439405185dd0ade5694afa804b0ea9065e02f8add05aa0e4a09dc1950322065c09d41d99e922b3a0cec1c7094218fc16a8d7882d3028c2e88fbe80bf05a402f898682d3076c56c824f03b256643a38adf23da2b545688ae10b86128416a85a11fc9017e1228ac903b62b6408e81c500be183428e81572ad2137c0d18ad115c22b6c38384a10c7e0b546e087e12a2a20a456b944d070a3bd202fc24515be2b240ed8ad911ba236c12e82d50e1218fc25085d1014607141a0811d09f652b493d87e10fca1f743b78829033a21340a492a300be12cc06d82e30092012c0b4424583b62b6411f8ad1048a091c1218adf0a6611163f08829289a0e141e44247847e0b545684245847e2b4416a81db15b22b4c24f8241130e08fc568811d24d61dbc3f0890704862b7a0edc24515be1c6c0ed424582ae091456841db83b62b4c8b28987038a07c415a8ad702ae2b4438682d506aa1f9440c824515be091c1c291ad04862b22123c1db07922b4a122c1f103b62b4c15a8ad7048e091456a42b5871e4a343d98444848b0b540e385cf048a0ad4570922d130d091e0ab8ad105aa14cc0e3870903b62b4ca2b959909d64a344c391bf15ad09162e7886083b7091c122898707162b440ed84c70ba240c2122c4a9049e2b7c2b885d11592130c1228ad089870b542614247848e261c1278adf0ae2162a123c04f038a0e2c5688135159a14e44a18adf0ee2091c84985dda11a2b22263c51d15bd0e2e0e2804f09521c3416a9573256107c60f88ad307162b7c12785dd0bbe261c56b8ac9098e282c02781c511521d643ab876f105220544a1944f235a2b3456c838524c1131e0f88ad3098e128c2fc44c7898e17e656e838b290a2b7a263c38b15be177c56485dd15ae093c4c381f115a61bcc38592a726f6210441e8887102a46b412683b315a24634458438b83e22b4c2e486f3229e21c440c85f9130e1914505838b070e131c9d846458bf2261c2e481f115a6453c438875d009e07147df88a90146276a2fcc1f115a615c42e480071416162e1258ad1038e0b5445944c795b20e1492f41f183e21b9426390e115b9131e0f8864515ae001c4c380a5039a412426380c4856b02940e285f883e31eec56f8a0b03e2162c56b86e50b92515c8b28ad5130e071405282b515c21ec456885f985aa52b42c087e50eba2064a0780c4856b282c0f8858b15ae1b94a2b8ad50f762b7c38485c90b4217e44388873056a1f9c56d94ad0e991eee50581f10b162b5c372824f0bbe261c56494572ad218340ab8ad515c2137c568870115b60b54a638dc08e9b54ec56841f195ba07c449c8ade83e3129c0e485c922d22b4c81d89872aa6210c0f89093098e485a322c4310b162b740f88987000e40ec505458b8dca162c8b289868b1717742f480bd265a0972294c38f0f7509760ab8ad083e30e2c0e28ad70bd22b2405185dd15be172446e88db09ee298c253941715a224cc9a3883d108615b484e9093217a21bcafa80c7003a016c2bd8023007a022c8b7874d0cde1c8c0b181f104ba14a21c5cad70bd22b2405185dd15be17243798a0b2a962b740e6916907162b4cafa924521262b64421849928e50e2e5058ad70bd22b2405185dd15be172437981cd22d22b4c9228ad9093251cc9a38841107a210c2b68829213a424c43780c7007a008c02a918d0e822b343be838b0c89131e0e68077014a162c25384c71415162e0e690491152008c052870b09ee172446e88db28e6499c41e805d213a205421c8385007e162c5058a6315a20074045874d0cde1c8c08b8bcb059a1d849b44bcb8b9254f411f886f1591162e8c98ad5003a2b441c982d129862b2a263c70b0dda1b942e486f309322b64868925f27ae115c1c28adb08724f2440a84c71796219c56a837722be41042c59338a09302942e486f30eae424c40a8843087251cca0b83850932282c92f8ad8a08317246b385950b7217e456f503b94c63fd61258ad093b72b242f48ad69273) (ReplayFast.packedGroup 6 0x166c34b833f0e6220743c587252322131c3ed82010baa21421ffc299244d0fee82c83ff07f641b2368c0d70c0e42c21fdd05907f640d42388de48527036414992f30f3119f6361867c898f1a0426346c78d823792053c0bb014d1ace1938c708d5700447a3458f8b1e466a308c32b29bd06be28381ae85bf070c308420b8bc6082a037c24f00dd038628f80e0839f073c2838c9f000e365a158c2df05611a7e1a1912a8c8b129c35540b981723ed224fc55124110d3e1a7936e87e70f348bf43ed87424982184c5df16ed01b61f9806d07d90bbe9c98c9884df06f40df81c112e9084e04087a680df01bcacc958900df15542c4937505de090471786b323b609bc2a0848d25363e940588b9d042649fc322859509e2559c0eb8007193e01bc4af83f709220c243638e2921f2124c6af929d08da1a7c34c95590946127c7d8469f800e1a7a363c007193e1b1c7eb82c5175a253caf18a7d25962a42363d34302750bbe2c482ef0d6609048ed9475252e3402359c2410b12084c00792288d434ebc8a8469f9182253a34cce9f18ae3a9c0bc8f048cfb4b6467c8617046e38ba322c6450aa24dd496c8cf90b1248249ca82411ebe084c150801904f519162a89223091a003c0f4461b83ea0c3c93c46198b7639c46c546038aa6362206ac0d51a7605d22fec70b0e1a32ea077c1cd236a03ba2fcd2c92be9177e4e5808115fd17762a885be80273c5400945c7855e3eaa2dbc03f1be60e322d8c5b109b2134c59b45b1a37633d223ec5b908fa0e0c021447d8086109e213843788ee3792213c4270c6e16dc2d88715086e17fc6f8861908fa35f42a0447d8a8218dc23e90a905561ad467f447d8a821a1c67f4437884e18dc23e86c705561acc2d885b70e2a17fc21b8d950792186c6f886e6884f16dc1be81e886134d740338426813700745e38309013517065158d8e8b5f3a8c0bd8f028197171c065458b9e763de47d9457783fa3282098c131057514a69a88de4876f0edc2a686768a3f4d446f845118d3e3ef47db869b1f7513b637d9312898f059c92144418cfa097c91f443f9e16316211dc43f047611020ebc71903ad130e6e88f2e896729546c7449f86362d2c4868b5488ab489c1e544378a0a06c46c541d783ae0d6a20bc8c100390b8e2c382e280832e040208b7c880b3f747e68ea2840f0d9410382670de61bb4a5443d59bf235521e9c5411d9a082a1e8c5851a7d0e264fc849913f90d9600c800f040e2092183c17900390b8e2a984150b81038607093f2856b05ec00e425d882e1b42045c05b0d321d3c3cd932701160c4cad242478c522ed2122d24d120d07c68ac90bc82bb1c5430140ef818a57d407740db8dc657e2053cf530a3d01fe90d8252808328a425381c90e16141c47788ed090a18fc08e807f17060104a0b904309161f648e3936d26d220f42ae85470c0a0ecc01f802501b2205441880a70e821d8c43b80530e7a18ac26b80db26523b543ff87fb00161cb40ae845507aa45f206dc44909ee23b42e7926725860f345b9889f16fe0f4c1e88388814f0364012855d0efa2074765878b265211541e880a7086d010603f8b8328f228a411f8b5b0ba20d0408e863f090a129c0e4870b0a0e13dca0b9043091620f4421909d109a424c4368a1f0c1617441a081c9258a028c9a390bd018e57d41198577216e151402d804b01b6010203fc24f133e28a403f824d16e9076e5148b8316ee2d6c0b4899e83730c5c18a801c832f1ba437886cc827739d400e40af8a520ad202fca9f020e053a00ec05f1416054c02f8a0b021e2b2c0038f8b218e007456e81d50a3206e457093d10a3a2b3456a809715be170c09d85a10c520b1c7f784750809007600e80af15b104ee02f8a0b021e2b2c00e8ad908ee11cc0578add0a324ab4570833924322b42057c499015d007602f8a0b02a60074569805f141604ec56f812b21f207c40878acb20b6411490891cf15a22b54168901f15c21c54172860282770074569805f141604ec3288acd032e41120ecc46d0785065e384805f141604ac00389870346074c0ea8ad115ba0b2c44089070fca1f8c3ae8819032e17f456b419790da017c5058007130e4ec490b956d070a102c28883c68277017c505815300be282c92f8385000e261c00e8ad302563a5c56b93b110361f9c0878acb208a074c56882d1120d007602f8a0b000e261ca618acb0256007456f824d15a2072c168813b03aa146441b871b15c237ac56d851b0c5219e42628f6282772b7425180ae803b04ec56e84a3003904ee02f93cf141502be02f8a0b0a0e007456f80af049a3e5ca618668815f007456f824d15a20e4c2838f9705fe0b441658acb159a079438a805f141604a40578c850a6a18dc4fa40af8b6216dc642401d815e017c5058007130e0734a25884310da20f42f68507003a2b447458f9705a20b2c17f8acb159a3d24094813b2a6a17dc3128595058237e4371864f13e904ee5678ad105962b341688acb05fe0cec34a909d0e1e17b427b805f1416001c4c381f10ada15bc32c813b07ee065c56485d1217a0b74426419782520b042d98e450dc6193c0f282a1253627d209dcacf15a20cec38785ed09ee017c505800711ba236c09d88e329ea2b5a09dc5ef09d90076057869500be282c0038987039a512c421886d212620f484e870f003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f4a004467934a1f84a8b441b859a046c38584a703924fe4885892d05fe210407887c5110e247c2b1899e87d708747ce43d79ffe064c6df425b976a26c40278a3e836f161cac2841b11c100b66e98ddd0b0600b409f8d2c805b160c12d802d09f613dc1da87ed036d096e6da85830e6a096c1d484aa84b71cd41f584711bae155c27e92e104ba119c6f18dc704b60f5a233c8750e6911462a886b70b6a159c2a044079e461b8c43e43eb8b0637742288dcf07d60db46a184f909ee152423384071bae05ec26e935288cf119c39a44519a860fac01584510e5a1fc46ee81b71ba50fae1f58dd31a5a0eec6ee487d8dc21c92430c085003912fe153922687d721846a1873509f213dc6da8d5310fa375c0bd83eb166e12fc59a43eb9a86375c0bd873509fa13e41f5888f097e2d22447cd431bae05ec39a84f909f602bc25f8b4c87d705ec39a855709fa13e427d84f716962d445a7838f07d512ae2558d2c90fb11c439a44ab895621d62358dce90c31cd423b8db4836f0ed40db435d86ba0b8a203cd431bae101c6da47359bd2377432f8d908b0714a46a942118836025a035c2110b0601ac29a853b025238122d4cd191706316c2d48c7a887b0e9421e8734901346744044851a50e094a427c907298a4ec241cc1cb296d20de91a89228293013c0e2884110861dbc8498149032a1b9a40dc1c50102057c18780c3027a06023ffc70325411fee2d1913a8f7718dc91347b38cbe3baa30cceef07763ba21a8c61904a5063e07b870d2702063c0c88baf13f202041a845df8bbe1e6e4e58c3718a24b0462446198bce08f229cca2f175214e45c3405380a61862145c05305151e660298e14831b014c0c6479380a64a3a3b8c0531b851d660298f068c27014c30942e580a60b923aac0531a951d360298d8a8747014c1d146bd80a61af2068c05301a1159e029856680d7014c035406580a6019239ac0530e69121e02984868e8f05846f7473d8776412a392d26f08ae20e2077c0a501dd1c5612a862501e20aaa37dc57114790e6e966839a8def2ddc5c18b7b070e2df2378c9cb18a22bfc61591bd17ad1ba65d9808116711b9e0e291cc8da3001c1294305964600741828f868d53386ca7f4635837a512230fc1c9037a2d0a302d1690ae2401a2eec23f17b1171e04092168ac750342b182550c4a0aaa1a6c2d50699147e0df81c1151e001c4f6449f8c5e18d42a0434783aa3ad21a2d1250d490d0e55b8cd88527539c5ea427584ea247211dd2871f4a08ea0fcc49f0bb9023e0478b77186e0c6c57f41878da23e3410c8ef28113134433c816103821f943ef87810fb621940c2818722fa12d435490db01b2168c04441b5955a2ac450c8979246e2aca0d8c2930d4906961a0861e832f197c790405380a600e42ad81e91b1e07e402981a5036205541c186f1068a1ba41a383431456065c9708cc5066a340a0cbc3450686065c19a81f900a60e0c37886e9198a11f40da9312832f07e402981a5036205541a3834314560e0c1a28da9164618dc278819689db48cc9df44b3aab2128c2548a2086930d8402e929883f306c40d283490a3e05340fc834706864b6c6c78a2b058a12cc27645c194fa29ca276c51f1a5637846ed8d511ad604f410d92dd0cce555a259c343068e07e416284b30692147c1d480531aba0d1421088c71a5635446b5803d004a04f496e8875145a2362259c34905024b5c0294349869235021aec47d0c050d260da84ed00a6154c1a383431b1e00e40f494c304df25c45878a2a83f709bca298df483f31ba40d281f883ef19043fb40539bb6014c0fb8d2325a60a9c32f8d3280a7010c029931300ee06d2029c1f700864c4c6d981fb1bb6001c05e8d5d007a009c1a383430772014c3a0874b0cde1fd497884b31aba0a9c15283490b8e36821a4c7b70cbe352210bca55000e50ca0fbcd2b1b66085c0219313017a001c1a492d906ba35740ee8027007a17046ce8d611b0a0ee49ee821903ee014c0fd87411ae6147c98387228b8336cc10b92d900864c4c05e80071aba00f41a48f731b5a35bc10c81fb0a3e35741a283471b5a18146b74349868e0d0c1a485c114563672302cd591b0204f415782db14d517068108d5c86930d1c1a18a2b1a45085e6ed8043262602f410b8007068e0d0c2e042179b66357410b81fb069234c43738027007a0ee47c143498a9235741a283490c0a346c69392cd0436347a10bc5491aba085c10f86051a4d085e1a283491b5e1bdc6b882171b991bde6ae8d311ef2367a373cd5d1b72360a07cc0d701f11b66012803d02fa04fc36c80d9109d1b661dd8da48da3086c10f8e928d3f4df43fa874b0fd619bc1dc803d26564bc49598d4500a51a5e80d907f0d3a41f232dcec302f23fca32ac04717490d4e16d83528c0b00f401383b9195216949f545d589e218422cdca3114922a745538a17215a29fa2c1d4d30d3d152e9d985a30e0642ea263c219003905660ac90de87ff295c52081f5145108ce2e8823287f7168c65742938daa1b62145c5411ce2160c36741e19dba0784205847120d9078676e840b20e6078478e847320d9078672c81e1081641b4232906283c3419c1fb81e107520e0a0f0c3fb079a07847d1887d07fe40320f0c0dd03c218142a583630046102c145813f052612ac44786d1112609943b1865b0caa) (ReplayFast.packedGroup 6 0x21f6333900c90eb160c3d782308d5353fc35492ec90a31b0c2dd885121d2068c7b544878d5a121a430ce0f03b1214e0418860909b3da4a21427d80320d9413e47f183b2380400e47ed839e22ec59447e99fae3f6c1dd8e388f93220451746438c86554a3e0c28f051a3c820dbc031036d1c6e5478ab112f24b0455441b5836a28ca203c4df080d1af609591ee8767072424e870b0a262104414944d0ede18fc8c283b328511aee4e48c4317aa4d1c62045698ace0f1a28ec3cb0d7611f40ab83c9199a0f2c35d860d083a14742ff871b0d7a15a4375819f266236f49138d2508e21e661828d2e8ec700a40128e028d7737946a687170d821452358d2df1bc91a4e6dd82bc8cd70abc09e80d70c75193e9c9840d104918ee07f85258ec619bc3da852524d917e609f8a24890f1adc243420d8a5a14d4349416f860a19a40b794a10a8208348f845f5946a0b545d144938f220e9c225c56905790d167a58705068911162aa929b00fd0fc69138042874717fc6fb435582be07d489942ed83b228cc54787070a3e168c19387a7010225e451985a303b2147c547832705da476436d919e85db131426b8c83155d0ba60de82d328c107661768b2705d2076459f8355168612641c9435585d20bb4593870d07462864003899503960d543ef88650a32530c5a38b01118618a47ba84c509be41845a043a38e1a0ba40ec8b3f038e44fc1aa8445165d0bb617481d9167e17d450c84a1003a0bb41268b450f622d1c2e185a31fc90bb65a185f90496265400e81d9167e17d450c84a107450ba60ec8b3f05d22c9c1f88b1305da2d142258a1909420b4c580823f119a2bb458e801d227a2d1c12587b1132a0d9c5a1444b85d217d459343f185d22c9c166863a85db1f24174c2cb05aa0b445898a1916020ba42498b4285d3076459f84990696555c17f8f49172d07661f88b2705da0764597844b16860fc41748b268897112c127899503b22cbc1f88b27279e0e2c50c444b87e22c9c9e78a1905aa1c340e3835503b22cbc254890116890fc622581d90c9e09341f8464f83b22cbc0ab8b43039a18142fcc24d1689112e125899483b3112c5a185f9164e07645318a188bf309342fc863b8bea28622fccb4508962d0c31d8995094e17e2225d569168e112c00e463b8c762d0c0038a1914c6092c593463b8c76093c5a280af245a2cf45a385cf2766007231dc0071432093c5a2887110e621143f394171686459438f94ad164d187e8fb801c8bf30e8c00e45f58bea36345a145f583a6411459f8499003a09345a28007132a0e8e1b383a28bb71264aa9449385964bec589444b8bb62d14127948528de1474306871b132a07ec59381a1098a137c491833b0e0e0c745a087e50fba1f7c33c87db10ca436c580849309ee17242254493898a18ec320849316261124a47946d1639176e0578b3d02ae2c9c0ec8a190b46071c18e88e7132a320c26284df23ae2d020d8c7030bb6221c0d8866b11321b749f245db8e0621ac44b85f487e32d1459785db1432001c11f899515da53c44358867110e427485e83f1163a07d400e43f187e242fc2b8870906520cac5808b47058e18a458992b9026a2cfa2edc24b047e26540b48aec87e32d0c1f88a190c3e45a42e883a287e3001c4ca870b09464a9c421886d049a2d142b88f17074708fc57641d9964e0764176c2cb026a2c4a0ecc70d000e26540e583550fca20640ec8385071e0bb459e93b116890766aed81d902a50bb63868007132a072c1aa87e510320e141c78b3d235a1fa2175d21f00390a8e621894b14cd0a766268f6d02c22bfa14acbcd2aae2ea213dcb7718a6168c62842719f8e51ca11ac70d1071069638585f8831f1374864413b834a2682054c2a70275017e4d081a51359004e58484991609000e25f83cb053a004c36284bf0005004e31984bf0d761ac414e82350d8a0a8c1958013000e451454f81e9001a1e6472583031fad004e05484dd0d861b1414e861705460bac138832b0d761ac4327823505da0bfc312827b04aa07a49418043001a003c9cc90850f32004c03f818f0a2a017a054c2350c2e0a7436286c30ab2430c77181e92506489c0078011273202a436b912907e108d630b86bb0d62498432884dd0c663b8c1d1800d26e5063e0c782350bbe0c0c14a87c10fc222d48938d371cdd063e00e94790dee3f2c518818f173d16be50a82d1141d155e2d78fd8895f3c9c1e9427b853a1aec35886170fda0cac9c9827b095e094c79385db0aae0f4ca7145db8fda0cac30b829d272609ec25782eb04a61aec3588f27012e1b143198fc91da20f4c26e8593112a19441f29398895f1fb435d8e5309ba12bc2ed8fc88fdb185c14e939304f91e16061869fa12a554a0edc1db17ae313c4e5836718a100b6016869e890300b42404777805a27ba158c02d05611d86016909a8e6f00b4ae04735805a1d82396c02d25851b7e01691188b0700b43c24563805a1cda27ec02d0eed13ee01686de89f300b442944f7805a213226ec6bb0d62121a255c3771acd119ea778cba883714ac17941a58e1625ac25381c926ce00b420d8641059a046c38584a703921dbc3e28887123e051ca06866d133e03c412a862505560cbc194824d047e26c400e89a3135e2674347867b108a069220dc2cd0236129c0e489a50836119c3b78147003a)) (q (ReplayFast.packedGroup 6 0x4cf4941817f08e605d20bfd07325061a6c729900d1e9a3e9c15e821f03c105d680d8697043e2eac16a8a3f059639145c840c183ca078c7338e2302ea39a4060933d08e6391c732821f02fd030670f802901820a6471a85271cbd05d69b993510183391c07f8e1e8153036402683f103c6093405480c126e643649a88e53233a396c72080d5843e0d72060c65f1cb902a606c83f10086030406a80a9054e3d42054c09102ea02a41548f591e86087c2398f5502ff05fc00e40a99e423c3477b821f0cce02a20bacf3901fe3d3a06ac65f01b1030606c865f01b20fc41408175054e0a6406a8fab055e03020bac04307e2079406c8261009a09340ba81531a4202e4333901684c741d486c8fa882eb010c1f881e501b20984048866702ea098c786821f015311c405442638502030415780ff121905d67908d2f01ff087c18340c1827a008c97887970f2a1dac3a487cd263e3e0416b80c1017e198c07f8175000a034c2b181790fba5362130c28105524a0c7d582af25e21e5413082630cce11b483b435d85560af451590cf22c60c120f0c2af1721036602683f10486010c12683e703c6024406c937326a211c434c94c31fae00741d58fa503c210141ae41e186ee24bc25940d99fbe0794140809101b207840ae8fe71fda102c34d835d06c63c0c71f94c30bf23f5a1b1c377267a3f5c497871d1f71078671d815d1c79036623284731fae036471d865d1c79036606c8f330cba3cd206ccf031fbe197406c8fed082607841ae40d9807a0774014865d1fc23f441b180d922710f9e0488ea282bb19747eb404d87e2010c0f28637101211940ae8e6100990e8e35486d881230934018824f2856103404883a31b7a010cac1919c87470244a88824f012e16e448e80428123093c04b83f1012216e41d1815c812300c41278091012e50ac20685290086560c20f919d07ce0bec182860d02a60ddc8048b932015247620f880891630c2c458413382663a0a033c00f00cd1dde0018e308a3f06f428f434d838e0d3206ac2a5054e3c8202cc05901a9014e2da80528b6f0d7c2db408b8436022a2f8c5f10eed237e1a59198918f099c15e488fa9ba29da1d8c3b11741216e13382ba8f870b1c5c547559c2e27323a8c7f110a6021c4cf471ba362451a31cc63923c6064c86b883e8df302048a9863da26e485a2f0d4552132423a25ec4f11d890f0e34384e72099060e38290b8828f210441f876f2112051c0c8818285db13ac21541b5897a2ac41e18ab305da28cc0da8aaf07862acc25e8ab1049625e48ae81d887eb0c9c0e184d70b461fec36d83f4836b07642f083c3097a170c4bc863d15622acc51981b5012e168c04086b189be3bb231ec3c31566131495684bd05da2ac22f0c1d907862acc0ab8a8f063e460c25e8ab1017a320c04484df1559123e31e84f6878755a41e18a330d622a3c55781d906360d0caab43c3aad228cc25e86b1151e2abc1e189791c86076418d80812aae1c6caa88aaa87872abc2478a33097a2ac43588a8f0e22076418d93d30fca211437c8aab0786237cae2859522022ab21e1c5e107851be60ec8aaf14661ac4547831b2aad1786a8c8ccd2945123e31b9569155e1ac466184bd15621be4302845515350f0ea8c9551071e1bcc9d685e1091e11941e146b1897a2ac4125897903b255fc5198097010208fc52585d1237a479454087570656427485f8eb30d6242f455784c5043657c2358ca33097a2ac4125823f12f255fc85f8a4b01022abc3e191b30b2a184454045858642191a2b9c1d7012d12f6126824f12f2090c724435d849a17b4171922729860e0c01c8e5306ba231c15e8427a1b237921aec3a91fae3f6c7ee8f311c7215142af8573007a216c3a48da50cba1d42171c2e30706154c21385c50b0a4cc41ae837d049a0fc4a61851d23521ac4354846d08e64cfc14f84bd01c62c8c7fc46b195662a3c18e8de526e6223a171c383086e147448e855305c6302c2ca86b11e52054c3548ab112f228cc5548aaf0b9e0294387913503b11ac660585532946170c48f875525f22474329851d0d624214555906503b2560c78c491f8d6224740ec9583118124762a982e3294602c4915824b0b2a10dc003922d0d5228cc54788df0636286246fcab115522a3c46f8aae80cf006403388248fff16843ff490d854e0a847cd8f990cce3e3a472d28126ea0232471d42d05aa0b4453348e19c8a192c9bb48dd91ba321c1638c4291bb0b447b848db85aa288a461c1c10396262a296c52d0a6a3ab21aad09d0f9e0d520dbc555036d22d646081d88fe705fc0ec43718772009c2a687970cde1fcc42b83710b4a56a2252c7410fd656040428370829312940a4905089eb2f3427a8b82913b1c1c44e90609163057c931488f911e402244fca6718863b2463643e187c229d238ecec709461c72092c12502a61a44449c10f244d217e01a815282ab005453c4125824a3f5c0aa815326a2406432f9014824b074c82294c3217e21e400392c7124e224c092885e91272d4c1c490af191653748ae86ee82ab530c0aa42f996a6043cae8415583a6249c3458155024b074c1ad86e1035204a409282f9210e379236cd22708d611c423b84bf0c6e0a8444794c3017224ac4498f031faa3f647ed8e390db23cc2449c6671e3a41b47d38f4d02fa0abc508488f9f62) (ReplayFast.packedGroup 6 0x93467b955310921f9ca5683e7997e08fc5da836718110ece2e7870f24cd0dae2ac877686c7057c33d876086bb50bc55c8fd68617236c59543079a3a342a176d1cf0796379412787bb0b850a5642f922885130034914422d85aa32f20d3c4910d8e036a0a0c007049e36da06ac55b007207a406a8e770552050206acea9050203c40d38e9901aa3b9a0d3c2a102833bc40d38ee681ab39dc06b81411c223a1401280d4834f19847544053803a08b40298bc5028e28f408e8289034e26bc18382d505a60b345d48b83171e233411f8b9b16da057c24041a78512051c51e82d5034d0a260298bc5028e28f42508fd6845b08b41448295179908b61858ba905da2f441448bcd0e16014c5e2863f028e28f424d811d05a60b345c18b8f119a08fc5cd8b6d067a007445284d702be20f439487cf0e5a08b48ee42ed828e28f4278830b17520bb416982cd17062e3c19787ad1b4e547487442ed86162ea41768bc9028e28f41448bcd00a62f141ae83b317650d761bb870b0936256c42093bd00390c2e1448bcd028e28f40298bc5227e545c5d987e106ee256a176c289179a1c2c0298bc5028e28f41e1801d170603dc1698462852b051c51e8053178a126c7eb4289851248bc5d44289a3822f443808053178a051c51e84a1052a2ecc08e819d05aa1894276837705110a560a38a3d00a62f14917913f1751051e14a8ba9028e14645e8801d000e26bcaf78f75060e137c7f542c989b241ea14ac157028d09d613a9116828f054c0a38bcd00a62f1424c8362828f043c5e68b83175206e40298bc509320a52029c147147a014c449814702a628f20c7d5eb0851014e0a38a3d000e26bc0298bcd003a06fc28c840717a22f240b084d1031e2ea4710870706d2227445783070c4a0a260788288831f014c0ab8bcc80a7051c51e82c9000e26bc00e805309ce13c45e48bbd060e0584385941d020f03c40a94053803a0bb40a38a3d0592041c5e481610616014c8688449031e120c078835d0b76002417f8bfb0ef2422441887df291e45845cd832b17510d760a38a3d0256014c24a82c9000e26bc1b585350b6a31ac00486ff0e320bfc4578ba8831f051c51e812b092a0e1486882ed27ae0b2400386330c6e11bc5c1818f06ba121c1f386850eb62ea4168888087cf0b243198147147a0daeae48bb3094641921aed0ed2671063e38586370c6626bc0e6818f04ca17247718b6d1782028c9e4405385921b8c37586f30ca21934029915f171e331443186c917061ddc1638881175218445cd82571f250c2e00e82ed028e28f400389af012e0c1c76d4107803a051c51e8007135e04ac35e948308ae438c0b8864d266611e423d88951f92041c1f28397060e51945d942ed828e28f4164801d09aa132c5de8bc9290614aca10864d1f910b265e882c909ae0072164c2c9175238848e542c9828e416c51e41a784962ea20a3c01d037a051c5e881a7175238841ae8b8f059215945e6830b23061f943ed836909a2475c8bf8077110216541e68403179a0bb45de435d828e2f4400e81a71752460c3f28845114a0b545e684070e7221745e4430b880e2f220d3c157028e2f445e6801d034e229441e87cf1082221c3e2876f026e506c140870506d62e3c185940d0c820b3407882550cda1894155835d049626ba1b5c3e70f21069e5e6801d028e2f44a1b8b82828f051cab48bcc828f051c5c181a700390c2e1668634834f069c5c79417107a212441887e72a2e2ea446683c317362f240af8681099612d4145c4490e71069e1668149894e3f5a0a3c3eb049655a41408137028e194427a4147935e0b4cab48bcd07d61c6400e81a705fe0c2c5cd86890e1605245d98137283603dc0de90231792132c1b5892d028e045418390f9288e13c48af828a834f2f3407b8281026e069c5e484570e7213d20d3c70b034d0faeab48bcd175206e4a0043e784aa099c9578b9a86bb24144818b830b5a0d721b1d4c310f23f5c5c182c7171d0d761948b9a860f214c0408bbc85b31fc43a8875485af0fdc04b83fc857b15543b84285837e020c3ff42659da21372130d183106645fa0f0c4e52ac905fe437923d046105d626b85ad0102480a06ccec7095202e2060c28f050a3d741f58e9481532384160409199ce35d47eb404d8122093402183f1009a036405480c102ea0a9c770417581820244130838302ea380c497871d1c1905d606085ed0122078c0bf81e10a8a099486c94c31ac602e473f8e951d6e0eec0ba42658bda02440f180c104c205fc0f0857f057a3b1c6868264857b0eeca618d6301723ada0f0ce130c3207820bfc1e5012217b4154849702fe0eec3d942618502078c04885ed075209847098dfd0a8a56a442b87b5092e43642358dff1212382a130c3a903ca078c0bf81e10a8a09842bf8e57059a09962a2883b004a065a130c3a903c6436413081751cfe39ac09e94c30171098673d8e6d027a009441d41e19cf23a1c09e8025007a015441d87410a8e19bc7798f7d21b2234a0bfc2a9250656bc2a2865f1d123eac0bac2af1cad03060488edc8153036402683f10086093405480c120e10356157863a8183078c060937321b24d44729919d01aa4032060c0c100460a040ba817f0532078478e8299027a008c7d3826505b20cd20f0cf571f5619ac790417fa01a03fc78e417583ca))) (q (q (ReplayFast.packedGroup 6 0x32ec1128cb90cf2134488f84f8844b3b3c31f82f102e636c422481f31f4a1224260882709c21e941129434841b08542d1800f19260b5418e91c5142d011e00781ab0dd6011c463820c842b0134a82420d99260d047678673009a06ac0c48c81045a0b542e88709192a07d489e8c7f0d0e32e48cb87d109f218fc09a8cb683132a34552818914fd011e007804d0da1003e0d59415008e07940f18ecd001e43c2103cba5053e04c2023c1ab0416178c29a8269026a078c5d28e25016e011c2c891f28167079414f8eac802b0e7c5d2400f8356081c0078269104a437410580b3002a505409a820d03ca0f4c2b58bf5074108360f28d5483a306ac181918d1c8a1bcc325827d068e308a0d7c04d0356141c2fe82e3026a06bc18180071c8a0954853808f03a23da40f9820d2aae0b440d9420d93d653bc65e8b251a6e191ca66928b098a135464a8cb922e232ca0e8c5df05a227ac65e8d3707fa32d20d7c20d035606bc17f8c90835f141c0d58241026a2a7c02681af1e920cb4346955703a208544ae41af9d9e141c54f85fd035e141c289955703a220fc42189eb151a32548449093103508360d58269026a04a4106918d10b61bcc4be85b321ba0b948f9865485cb06ac8c686eb0dc650540f284ae85c7141c2fe804d0356301c6498bf3000e26e417194d92aae1f8c600866710da1ce424b844908ae2bac85a8c0285c72fcc575831b16c1013601a804c84871364358421587ea2e7a0d5cded2986140a00cc01905dd03b60df81cb164900d60768034806f368c2c48eac806b00dc01a8043aa0e1cf472883af1cb100de021803709ea0934300836d00a2107412786a902a614544bb8a9d151a28c42fe80a51ffe285a01bc043006a093c171824d048600dc1e486a902a611f4553897714922a3453d8a30806b17fc01a852309ea148423e92fd263203b41d3800d199a093491493310b8a0f44300879302620854150879881db148c27a847d25fa17fc28e85210c0233341e5824d26620f4430195930356140482b83051ff100d62918395006a17fc17240358aaa148c1c780ed0a4213d41ca87a9049e025c1cb824f006a07a4941824d1b8a124c0b78eb304de3ec2076c1530a42093429184f5199a03b41cb851d049e025c27983730ba60df427a824f012e4c647528fd90c0204d423c8d0f1d710df61be81e327e903b62918397072a13d422b8ccd0b8a161c076837d0085148e290824d00864b8423e8603244e0e0c14094c3083a10dc2918d3d08d634ba291c6a90171148602184bf1bc913d61bb8042889b275c6cc80528847092c65e4119906e007208bc11702321cca20cc3b9000910362be8f0287b720bc3514293a9ca0a4a1b5c63515290d4e8938c36851f2a7c7eb428da53a1832100c24f199e001c12782d5158507768a185f68037169400d41ad9962255c2899557107a334c5958c9b0f9e4aba0ccc4e50dad05f659c8b5528062caa07ccabb094e344a049c4a9120214ca02bc5790aba0d7c2a2878b007e0d7c3dc8723089a024c1ed4051886e001607c80051f3e015c7618fc1008603c481a8e4d09ea3d142af8051055e1e5c93640f9851e3c4a002c00506d6148a028c03d00521d2402880550ed60a0c07c85710102014a06bc05b2476080202bc0052a22148a002cfc1206a001478993510331001672680051d8600c47e08ff3051a009409e805701ae3d1202bc0051d8600c47f9817d206610648148361084640dc7e0813d004a3d140ee803d0a4a1034ac68f7700ae086c1a9869d062640e486590d90f3e06b47cf43539fe600147618031081a3ddc04b83f7206a15141a985208a4b3d1401e8fc1000a3b0c81a8031017a01443a0866f1efa0abc290cf9f21b2148a211c0051d863fcc290817d2066256421186c7245514860028ec31e8a3f0409e802500623fcc14680d78a4643647cf80d7055e149407c4005a06a148c03b863b206e39342aa8fc11fe60a3402193511e2613d432d80050eb201dc29087670eca1d3c3a1880f204a193435b801d0ace08647bb867d1a9d19369ba85c31eee0fdc75d463b9fe60a3c07f8f12851f4d44291428d851e0a3481c93511e2518e68a98817223918d659480f71881183682386050c1a2e9a30ccbb5172a25445d8460d920229c22fdc5710df917e631b8de48b23164446745af9a520b4c2d745ed9c523f5a269c5a109a610ea293d39725aa149a2e9c1b510c2076434c81431ce916e634387ee8b5b145428b86e32a3915fe6ea8d068afb3a8c0bc8fb08acb01a4ac645279d5a295227dc5cf213d13d6726813d1e2513b62e8909e892b1354af944298ede20a4443842927ee00fc24a44dd89a6425a25dc70509a649c2256c077234d126e1c783df2481125e36a86db0bf51256383833b2ad651340ce863f0a8e4c3c2ae862710ae15f43be878b0bd619942e984fa89230984aa684ad23ad121e409924f088511e697e9331060a2b04280443d847e2f5a068c0d10879061e23c81871d7d0cd6663833489030b4c7eb4479830e1ef2236c0e11e1905d60df868f213205d2232c37703c1118e26b8638862f0c5ca7b4429838e12ec6b2441f8382132c6f34413820e0602202d3d30fbe1e9418d914087fb485c17090930cce210caa943f1a30e2cea1f5c3eb1402092c1f88cf487d733d41f583f194c632fa1f5ccf5094e) (ReplayFast.packedGroup 6 0x27f420f89fa819f29240fa8a7e819b0fac55340c9aa864782053c085097500de5d980a71672033c064803719e6033467780d1124e075c55289ff0dd205040588ca3061e4c5a0a0c0a7019e03440eb89ff0dd2249c5528bb3019a00dc9d18b390192314419080f708da3ae2068c0d117662ce467b8327006e33cc38280cd019e33bc94586e9049627fa068c0a7019e03440928aa481a300dca2c40b18c6e1da2053c0d113fe1ba402980b118a200dc67980d113fe03346778b3905fe4e9c3bf9093242e338c3bc88310f9e033c0a081d32746057467b83cf19461a0493c861b116221648c881f3180e323412a83cd0f22029a0aec0b118a203346778b3905fe00dc67993a70f02226c9d1867907d102c6067814103a60bfc0668cef1672058401b832f021e02c4ae8888e82830bfc0668cef167200dc6798aa5028201dc98b414181a227fc0668037274603243748eda81a3092c067c00713fe00dc6798cbd0e2603346778b39274605846df80528193001c59c89ff019233dc01b818519e5032606489ff09e2336c59c803719e603346778bb3010e1d1c21140c9967213c466d80bd817a020c04b80fa806f033c0648cbd1672033467784d1006e034455295ef19b503260668cef167203243d88cf681a307041b48261063e100c8eb4037806e034467140cd82e20334067d56919ed03360668aa502fa336c0ae8b390282020c0678cbc819b05f466d81712a76033465e417d82e2062467b81410c9205f20c4d1c102e105f6af7815d028205c4203817d19d105060a0817082fb1c0455281c5127e250465e821529b21f843f3842882e333cc0b88cf7031205720b8c15d017a1ba40be81712b1a03ea0bec4e70ac2115c674817d197a11248a4815d0dd21c643438cf3017a069c364846f241e054c55241a7842203ea0c4cb39030b118c029417d82fa0d2c67e417d99e6555c8e584c502fa061467b8b3911b2336c1ef933308ae223a0c2c15d19e60734389908b0fca21148f18b3882fb33cc0ae81cd0e26422c3f2875d19c61ba490b415d800e27fa0a0cb39019254ec6774037967206f426881610e0e0c7c8c180370fca27fc3ae80a5115e22a409c867e81a300dc4ff81c70e0e1a541a5864921161f943ae8b390fb621148f18cf30592336c06880c70092033c03e8781127e10c49db8cef22fe1244268818501e60d22068c0a50146338c60393b708860fcc67740cf9672071c38386950696192484587e5006e27fc1648cdb2342033c0528ce2819f071c38386950696192484587e50f022ce47e293b719e6135c90184e522e2328a066c0d1167102c66798b3911ea33da04cc269174901be1bb800480a3182430584f6800f092c037800700a1011e1fa9284800f001c1e58691008d01be028806f097e3412037c24b086e1aa4028800700de02e443e900880df1eec68280519fb6014404c84bf015901460378fdd00a203ec7d880b101fe3c0a058cfdb26a202b2037cfdb00de02b60ae8fde813338e4798803d1fb602f47b9800480df01bc7b0824b26a2026415386c30671026602880fb1f621034263405180a202647ee85451fb50266028820d000a15247ed40519fb638e405e8f31007a02647eb836d00a20e8ca984099800a3e14984406987763f5a01bc24b049e001c05888e3175a050401b8241045e00e405680cd019e3a84712809900d21a4c1508de4819f019442d82c1041e4f346dd40ad849e001c05888e3175a09a40a08039015a04d4117956714da033c15d885b058206ec1008ab902f9050605883cb028105f612a958f0542069a0a0c0070d220852058c0371c723f74058836d00a23c0c0128f311fb615140c48fd681630934798403785da08bc127800702fa238c5d68215091a00dc10681b71c9602c41d04037849e001c0be88e303c62eb413480ad05da08bcab3803714da033c42d82c104aa563c15081bb040205040d3c1a7035905f6127805300de0bb47b08f31049a0db410683830262014420e82190aae56640be424d9fb638e405e80051f0a009c465422f8a86093c00380bd0ab600140f288e31f0a38e47278fda808f011c18142258dae163c64e9258841b0bb497041eb8e5a20f20e8c4a7146901ae0e9806a83130eec09f883a828f0dc499540fb9d463b740988e0901f63a02098cd351db201441d18ec2825b00d42e140d181a233cc09688d881a30344096c31b028d0346386800713fe020c8d191a1180e0294671850706960344007c00f03a103460e08d650fbe1e94943844303aa0fdc7b48e2b03e6014c86e81730d6603448c58cf681931a541a58053064e04b44ff80070f3a2a9437e8cdb037a03248fd412d80a613440b081bf2afa1ba43bc877f1062424c8be83cd23ca031460380a50886338a064c7090e0232fc1268cf6808f003c02686d1001e01340d58c931d9e08542e8804718fe083464080c905aa33244858a7f0312285c33391bd0d02555c0968aa109c629ba064c2ad151a2c940de8c9503ea057c098825501921f4c3ea88290f5e08bc8fc834f026a513465b413183ea1e440988cb7023a089465a822d014627ac0f5959108960e92116c34110e908961a080ab274a1ebc2c1420d808e31fc9d581aa808f08540078ecf0e12324c2e88341008e06ac34a913d0b4608345468c9528da099c65b8b251d8e18fc250811d0c8a)) (q (ReplayFast.packedGroup 6 0x11640888540826304c40a781cf022300d4046810d04a600440988109022202dc1a8814f0d7e01d409a84f10a7e0e748d2843705ee1a820e7c011021a16d403a85bb05e600d404682530162150494186228263053c01a86bf002204342da80750b760bcc04682530162078c1558135050204c429b853f073a1aac74d41318b7616d427886211a12111c1b68421082a04c41378100829f004408685b500ea16ec1798035011a094c05884f10e9a1b3476682990c61033e03a808d026a00d41448bac81631adc35686d3093d023600886370a5204342dd84f100220cbc87480750e3216d40d08c850d9a1a0c05882f304fe0aaa03ac011006a084c6808555294e4a042df858700ea082411f8de5054e0aa4150808d019e049e0a9810d006a108420e88c1082e1aa45108a23008e2892067c3cb23e501d60869193006a08241098d010aaa16fc2c38de50552049c03a82a70542239454f823f008600d4680859503fa073c7b78307019d049e15080350aaa0a9c472810d07ee108472583c50aed01d60e9814f029a433c09380751bb109b634f95f4841300d41298213006a1c8476992811a02082413486530579082601a8ed3006a15540f180b700fd05ae01a92811a0215540f1826d0b7e05ac10442898b2a14d4162826f24261702109c5f9002102c627880b082e315840b841f983fa34ba0e7c619003905c60e786510c7503a684e925a811f0d9c21e4037812e0b5a008cde5002200d44104011806e055c0868551006a023c07487190b6a43a40d0823f002214dc30a86130a0a183414483a480231544008803702ae043407485b521d2068415f808f047e06ec91386ad024a00d42ca854108a218743068e4b06ba2a7c1478bff12661db2074d227002200dc2a8803502ae4dd400b808f021a0fdc348868b1941023e91380351b5600dc0ab8035021a1d643168451078100de91381f9006e170c2da86ad0d6e15a47e4403783f21b0c0088035244e111401b8301011e440c0b88e4a806f07e414a81fb26a21b0c01a85951e1a0c1c0748353142e28c41e780370e22084a222c1f90d6e1b042a88035021a4cbc605851b034601fa0fcc0351b5503a69138d14802300d42aa8445021a48a400884b90c2e421c07482531d9a07e42da954881d3111491480110972421c30b9341244e04342aa803501d2472486444b9888a48a40089341244e043401a84b90cda3b4c09a8954897311149a0922709060432222c445025a117c25c44458a3a12e497d871726861114a2b83831115111638b84b902ae00d4363851b0342068c1608da7088912e62aa84b91046185c913934108fd19b601a8ed31d2116b601a8ed284a31b1cac340e98b7616d464281a101d2094222fc4eb0b590e5e2b8845e868730246028b61072e457457542f585ea554a16bc2d901f504366f285c3012e0e0c09686c105ae04b431b85c30d861b0433688b506860434914466d81f6441480487f320c9170e01a85c30f760f2a16bc0971d1a00d416b901d1a0919ae44881932be5198e01a85bf294e35b2112cfa50449196ea0b8841110e1f14253870b059a046ca0681f70e2a4da20cbc1971e0513ce263908109e513f61a080a309f919562e7914e8ca3072c10a464f97024ed45ad4007800e39ca02fc00700bd193600393fc81a3001c0684351800e0d4200cc00700311136003844c81df001c077413b800e04ea2b2c0070ac9076e00381da8613001c18442d7800e0b5a325c0071185192600387508c8b001c3aa463b800e1fb231ac0070d750b6600382d88c37001c327460d800e214212dc00704b5111600384448c17001c3cd426f800e09ba304c0070de107ee00381fa8c07001ca714389800e0e2203fc00700fd0b7e00382de8c03001c78044cd800e13322ffc007177117f6003882c8bbf001c69c4227800e089a2e9c007272513fe00384fe8b8b001c501458f800e34da2c4c00719d9018e003806282a3001c0a84583800e56322bec007299515e60038d7a8ac3001c45d455d800e53d22abc00725dd150e00394d68a6b001c4b84097800e025a129c00704a514ce00388ac8a4b001c4554523800e260a290c007136d140e00389c68a03001c4ec44f9800e272227ac007139513ce00389c489c7001c4e844c7800e2752260c00712dd12fe00389b08977001c4cf44af800e26b224bc00712d5124e00389a48923001c4f3448d800e268a244c00713d111f600389e488f3001c4b9446d800e2622225c007133910a600389b48847001c4d9441f800e270a206c00713750ff600389be87e7001c4bd43eb800e26121f4c00713d50f460038a00879f001c4bb43af800e27721d3c007134d0e8e00389fa873f001c4fb4397800e26e21cac00713f90df60038a0486e7001c4fc4371800e281a1a7c00713e10d2600389ce868f001c4eb42f1800e277a177c00713790bb6003896c85cb001c4d542e3800e273213ec0071315093e0038980849b001c4f1424b800e2662120c007131d08be00389688433001c4c64215800e265a108c0071325083e00389e0841b001c4e04201800e25d20ebc0071335070600389a8837b001c50441b7800e27ca0d6c00713a5069e003897e831319a472040e1850203dc0708f02830b35a42058fce82fb0a84008908682e31d6433e845082bb013401b4141813a065498e40d19326) (q (ReplayFast.packedGroup 6 0x134511420f809a083a106c04d04190db60268bee86d7013463d435d809a32b21aac04d18350d4e0268af486a3013458b433d809a2afa180c04d11a90bde0268be885e7013446b42d7809a244215fc04d121d0af60268a96857701345ac4295809a316a147c04d158d0a260268cd284e7013460f4253809a31ca11ecc5306ee3172101c5171d621452073d22701cd0706026805317762d8c0e088f7011606d20e3c637055506de73885930a81063e2a687cb06e9062671282ba830b06dc5d58081165905e60bc81851fd1001e00385c482ff13540c74179898a06146b484011fa501a60348e3882c70ce40c440fd85aa071c53880fd073e15c4254867081fb0e2c07e8ce502c62cc420291c119a9058e5318ce081fb03f41c587111ffe2cc207ec31d0b460b540e38a710fbe2194388819503ba03f432e894b017e1e9a0adc1c516763294040833d02be1b7c08e811b19d604d464741418806361a056c14108e202b20a0d30102823f5c1dd815b08ee3c0c34c81532739056e23b88b482833ec42ca80090a224c0c7eb83bb043e2efc1bb8bb4822f043c07892fb0022055c28c8f7508e61a440d58117012e4aa208bc1d919ba311c28f84df0f06335a063c08101f5022e2e880a306820734a2582f506ce43949a3826d107a2124024804b213a42f4437857b00b602f40b1808b220d02f639b856325e2045c3cb408b8146022a05ac03d00dd022e0af815b02fd01be2bd805b0046015429e87410e8a1cc43c5808b0882080a00dc0bd00de311457e80b51882013400d8011018e0ddc27c8c4316ea1be4083c3cd2bd9031e026828e816b02f403791c1188901be57e84f9009a310c00d80a50b9e49545ba401b9876013462184f900de02d461b8571018e006c52c8a55009e04d461e956f0952513440083bc803730dc063804d020e30f494393cf0035041e61b80c7186e127431f8afd009a310c2b892870282006c2fb8b75020e487c61c84ef18890506438875d10d620a427c81bf0bd205040bc80c4818f013462184f917aa028c2e894f102d221c452c875d15fa06fc8b480c51882020c14a40b580de013461d80b514aa094c039c93d0bd202ec11e84432b2a15742c88073231e007c0f3854104e63ab205ac0af018e01341448c42815f0134129406f987602d40378a591fae129c2508c41015e30f2037c0b51fae031c6208499187a0e3c09590e3232601ba144c289250d02d60268c4309f230dc15e80b514b10af62b8870909520af4439888d2aea453a15ec75f0eea1b9c0ca926a816b30dc05a80c7818e0a56af78c38818f2bf427c8083018d041e0268c430b42146462240c787ee09aa05ac04d188602d4620406f809a30e427c8afd010630fc0b08c430e1e50740838afd00de031a05ecc3909f202f457e428f986e13e462084a328e6210c4368c430caa30ec2b8863500364a1a144c38515fa133462084f916ea02040fe8c3b071e03bc61e41fd8c7a4ec2077c4990c7e122c0ca826c80372bf41c28c41188613e426680190512201425191690ae2013ca9a86dd14b218945ba808104da065400d848b098a132c61e90ff01dd006e62084cd0c4a006400d81fd18720bfc815428995fa31146218c4109f245745ba40efa90630fa063cafd14b20a3ca0b406f94b2310c38781fb027e144c283806f018e30a4077828880df296427c804f186e012407980f5122624540c9809f0e461fac14a8c3906de01ba14acc430e1e13e4283914b051203bc180428f9086424c27c80c302f302045ba40c79086424c41e833d02be13e452c85630272031a077c4f901de02f461c40ef86d613e46218a5902e2129ca39883d102a0a3c61f84cb01de07f45ba40ef988613e452c801909e2129ca39883d102a0a3c61f84cb0e1e0bfc0bc80090c6618b407795f3236e30ec04e8275186d0a261448b74851f13e427291710dae3fec61d40d789ae447441f8865211220f43e788490e0a0cf4aec92af02be480c33d88a300f21a9c303872f09fa035c2b1428986d60a2407b820108c62a62144c4f9188a45740268c4284ff1b6c85a40d78142035a135c09701f5082604b885301f507f6286902d108613e484980811f4240fa0fcc4c718821c441eb41cf84fa2c2c1b38ae2834b43a485e819f2449068e2bf8c208337153c315418d8e0a1372067c52f019d00d601a937481130c7c0444027804e12920b7c3670c85053e29c8492805b009c016405985fe05ba014c02900b104c61358eac825f00640cd4127861e0d52088c4a3034904368ed839a8203355480940e387ee1922067c53b07c102d626686048163147400c408d966e02041ca4075838606fc2574019821a473c03a80110032023401a85550b7e529ca6181e31a0202c40978de5008620949a882a705421aa4071859a816300d400880190aaa16fc68080b105524cfc14f80e3086e1a440fc40b1806a01d40088019011a4a046808555294e510c11e85bf29861aa46f282a70542038c2cd81270d21023601a85550b7e161c0f18d0125023b4c794866314ea2edc0d1808d02121aac22d80b50dc64daa046c253109a01fa00cc03502221bb403a810d011a1a242da85bb002204d4179825301621ad4738839903c61a1c37084f10502186c00c8415086e0aac0c692e30b66033c08040198d4200644124111821a16d403a85bb0262) (ReplayFast.packedGroup 6 0xf343e791d10886108a081c12106560b5402682ff00e6040c11f81c3067e0d220e1c70f0386020432380a5242e132c3ab8c2f024e2f7a0e1c503035a108cae280ab024e20f2081c12106560b54039804d038600641b180770102021c32283490a0613a42e782c3084645a408184f5079a0aca1b1c1210656013417f83630692140c16184230156049c0fa87a304410d8e03982d50e1e01340e1812106c6210c9029093242e092a1b1c073009a0bfc16a864700321a1c0908359098a1b241959553094608fc27c833f0df207f41e68385295e4cca19fcc2d237a2f6a132c2650c66106a16ac04d00e6048411f83d7068e028c22681c308c647941b587570656049c20142cf88d61092161c23f02410ade11f8422809b04841ab8073056e08fc02642b780e6004c2539045141d092e11f8bda834b08fc5f2414b847e2b8a090c2ff00e6006400d871322c21f9442287810eba206419891cb098a06940a584cf024205cc13e8b030496485ca6483cd00ee0acc1844173ab8a06b42e38c60829701cc00d91cb098a555c8b087e510321d740b986d702960f3412584a709320b0c04082b7242e0ef2161c4c10d7a138a15bc6f908ae317a125c27d082e454c58141a585fe01cc00d91cb098a555c05791610fca211419881a522e200da0fccc550d7a29720d2c07300361c4c0d295c50932128c63495511899069603980130946554457f4121889a105c9d3825280e72e040d2801b098e072c1ba871103f20bfc84587e50f0201cc5328b0902423ffc0c9841283f30adc63c824b034a01cc5328b8106ea0064549918d10c613140fc8b08856f092c0d284c70036072c1ba8711170220dc18e85a31dfa451c3ef86db10ca197c35241a597020dd40d28c790b461c0c2638b09024206fc8f582b6834b069415bc23f17c106962638b09037e2e04090834b06ea47948d9875718621bd484e86890349092e294824a84b308fc00d424b9fae3c0c71c8153027e2992039c24b0752006c09b8375098e02bc1148073184a0b0c48387e10f8a09649a282b7094248c40f7884e84b304dc03982c31fad09469a88f0280e72e04125801b06ea1c4426380731ffe2c22039c0af098e0294039424b8036131c1c58c4e80e701cc6314213837e0d8a082c503227a12ea006c00d0209073e995803d1a8d06e60ec81b906362de20d5c3f70355000e722918d000643fa0d5c09710f506761678c8882db0cbc815416b9e063c840cb86611e4901fe0488d351a5e102c3f940358032147400c819d217e004401a8691015e09440b540358032067485f82130aa600d400c83830b5a13ac0b6807e82d7006485f812d02d60fdc7728ca0833b37941538010831f0dac2808c79200a319a0c0c24b0b46075a0bbc15b010228942d1836e82b70fac2d1841c82ab02d42d1815c82432c64263411f887a0b144a786470a6900360068154816b016c67a80b5154e57bc02d8cf5016a2a9c08b8152817b08a405740b580b633d405a80bd023e42fc19482d318a5047e63e80b4817b02d409b8c7f00b633d485f8337047e02f460440cd80b6055c67a40b580b633d40ab8b3b07a2057465f89070fca1e047eb81c5176a02040668193016a03be09f8e38819b05743888fff07a102f602d8cf507a2028c85f8bb50652056a05acb3b1d8e060204ec52902a5016e04e80bd0dde1ce422b8cf100b62cea04ecc8f016a0b3416381ab154e314c5da812503a60f440ae82ff1676027432340b5991e02d460480cd047e32fa066c64102ba1c3c1e881cd0a0e111c0668a630fc21f743e280ef032a4f2c5da83f107a2028404f8947128a0004a61853d04b2314a077c3d102ba220419f870f039a251c4a292b11072008ca618b3b18a601e40bb811f0ac6048429e40b582ba1c3c1e881cd0a0e251c4a285d1014603bc65f844711024ac44598a631072160493d87dd081615b42b7821d213a1f3c05a823281df141c07786ef20b60332077c15d01de0f4205ec3d102ba51cc42487e7017a22141f340bd87a2057405e80ef86ce2ed205ecc09047e06ba04ec3d1039a141c0ae8b3b099216c40408cdd021e574467586ef01de09b41c2809d014a4e44672405b82ba1c3c1e881cd099657144219093176a020432391e5198208fc604403b8e1e5714421886d212620f43e7909d1092058426581cd068217443e380a309fa08cc85e95f720064b149a4803b0abe016c03e8545017a01ba036c2d5094204740ce92a3269e143a015c4e700da11c423a85751ef61b143608695012e073c00e80fb000a3b7c0158409031d073e36286c11c3901b631986af0d7218b47e4856700d9013602681ce89f301343044073809a01ca185c04d06151136026844c89df01342fd41db809a076a029c04d00a5139602688e289bb013444f44cd809a2372151c04d054509ee026827a829f01340a744b9809a182a252c04d0b51124e02686fa88b7013437b407f809a01fa22cc04d132111460268d16888f013446f4445809a229a21ec04d175910de026855c8843013455c441d809a148a20bc04d161510560268c26880701346194401809a2c821f0c04d15110f5e0268be28783013452843bd809a31921ddc04d15690e960268b54873f01345614371809a0dc21a7c04d069d0d1e026834684970134125439d809a2caa1cdc04d14cd0dd60268c7686df))))) (q (q (q (ReplayFast.packedGroup 6 0x21044148a630036129c00985a50a66149405385990b3e1c3c27185fd023a513401f823f08460d042e884ed229e01442b6884b1daa202c8fc80ab23fe09f4a3492e8804f00dc0398027268a0d9c0478a41047e006c1c99557063616ba047c073006e009c9a29553108220a41b380a7002616940278a6300361774047824b01be51341c29287006e4d148c981da81bf08fc5ee408f805601cc531801b006e009c9a28367002616942ee9553108621b484980190766485c27d83cd00ee12ac0474027814e00dc02680130b4a167c039848501be554c1b3883d10862054849886d01e2013c531804900361774081824b2762485caef84fb03de0e343be8027244e3cda081c23f006e013400c81db071e08ec1f185831c3903c61b381cd148203c452f955114b6181411f813514a903c61b38a412aa6210c84995df2aae096206fc03700261694ae791cf14b9029e01b80130b4a01cc05395cf268a129c52e84c1039a464c2608385071e494452f40a7806e029c26084f3026a029c0158073006e1304a0b88410ede072400985a505c6138c2fe811d0892051407884f1244e11ea053c04d002601cc1b380e304e100de06f80a7026e013400985a50b3e01cc01b836701c609c413680a1244e19dc00240e3843e489c7208ff7201a248479e4037806e029c015801901c601dc760830881c700ac01b80a7239e013400c81b3025613c481588632046434414e846f0ff1037e13e80130b4a0b8c05384f5009a00ac039801901be180488484f1205618cc7e48e710a561d6c0d6801b099640b206fc70f01bd029e026802b00e61c3c25180a704fa037e41588490fce249c9e9801a814f01cc026802b094615c400c95352aa61894420800901b6249c44384c5003640b44a681208057004c05385010206533a009c02b01be004c00c90708027013400c802b098a218c00480e300e604bc33385090296006c0578581110a173c3f288450eba063403984990c6618b40b98c5f002602ec13a840518a905ce3879245204605cc581418d80e6129c9a2955114bd052e01584c5025e013403984a7003208fc4938611098229041ff8930825f013401584c5003200243128863200201cc097814b0036298c1c984c1231a085a0a5c23f124e108c49a84c0825f0734a3983671266210442486dd110e1f9c3fb812f047e3bfc57184cb17bd04be00d82cb27a616bc090d18d15f1038e01584c5009a01cc00c80e30012218c312812109ea0734097947306ce24cc4208bd70dba221c11f81af0fed04be03981b32b9e434422b8c4d09962bfa090c571094617dc4388845289625840dd90e90035038e01580df814e1404081842c805700ac03980e3039a1c3c88e920502962f5c11f81af118900ae03980e3223a073438792050056037c2ee801b037210fa06fc073014e00ac07181cd0e1e447490295f10dba1b6c2e485cf0242037c3878be518ce31748bb9551250e02ec63a8c6f070a07b424583cd032212da090c07301c6447442487e7039a1c3c902843b0056199c442801b0bba040c06fc01901bd038e01580a70032140417180df89e241ba015c0e300e6029c06f804d0a02052c27a83f700320484224818d094e1804260910921a2576c9eb86f301b6218c1c7802b0c6619340db8471025d063603980a701be355c28585cf0ba220fc1a484870845052e25183968243029c03980df024206b413e827f1fc50486053807301be14041fb8019012e139c77640df8e1e073488e95f10876021484b8841107a20fc42492050dba1b6c2e785cd0b9657cc3e788310f4a204c0c98195013e0284000840f08220d841dc85490296063425a83dd1dae20442d581210f0e097c22080df0c1d063681e878f07b9052e0ef822281bf15241dc83610296048411181df05b6002c0c683dd101a1ee442a87eb03361edc06f418d896a113c43b819a8297204443f83dd033612d2090c7a1040a088a053c0730e1e168c090814b039a063c0cc911d22d657c421d83db107e481418885cb0a8e1e9440985dd010a06340538411013e00041dc8223086608120ccc6950859063e039814b02421a5400d831d085a45aa0a5c07307ea09f2090c07307ea1a54081827c811f01ccae78571011d040e03981cd0032040c58685a30242052c262818f1606092425683f8831f01cc0818b0d0242052c26285a3009a00648b88afb0622403a0a5cb0d0e1e073488e87fb240a173c5719177160504860818b0d0b4601cc38781cd160e4aac94a9205029619a2081c073010245740818c750e8e132c00d93b50349040e081807322ba0f7c090819918690486081807322ba46f48bb8be4820701cc8ae80810e1e0fdc633818f014a484c90b81fd240e09ec1c2823d078d013603982ff009a0b541fa81030a020cdc32384c5085a132c63a91710dae319c1e686f8820704841ac80190206070c0fc82c305c60f7c88d84e9059e4cca161c121065607e428182d5009a01cc2ff85e083f3070c081812106560b5402682ff00e6191c26284d505860cfc25384a303f213e486384bd03690cfe16181c300e6013417f82d50c8e135400c868702420d6426286c90c4a040c19583672a6a2f642b884bd09f107e68bd81f88387040c090832b00e60b54387804d05fe070c32384cb185e46f411f8bde83870bfc28181ad02be1a04ae28f67107a) (ReplayFast.packedGroup 6 0x2e1cf8019086200240408747057a132c0b081cd06020bcc0da8463051e13c40268611274e3be48c4913107c21de404f80a100021f5c3408859232e20c441a8061096a204406e800a80af014400c8027036a015c2e9805d08ba07841ef837f07022eda02ec027036a014402b836f00ee0e7c00483bb24ee0a3c2dc858280af014c00480fb01020dba028c027036a014400480532ad20a3c3838027036a015c9db83bb014a3ffc1b74057804e06d4029833d06de55a4147800901020da4028d22f05790136190830f00220f84025c6370b19012616488711136459a020c4931461009e00483f7041100261178009036a125c04b808701f50026013800907d655a4127802704020104117902d092d002620e82010012069c11780892305010600481a7045e132c268824f2ad20faa013c497045e00240d38161083a48bc00c824f0e1e57141fa883d07d61f3c278861108f21a0418791d1004d0026004804109c24ab420e800900824edc1f985cf045e125cab483eb064e056c10081fb228d010624b80092ad2056c1f5822f036a025c0968087048500261278497045e107400483f507d500260208019045e107431b83c309ce002487f820105fe45b43f288450092408c0a84049883a093c387822f05be144a020c04107d6139c024841d045e0b7c127804b07e6173c8b491cf079d012e02083eb09ce0124008822f05be093c20e84bd079e45a418b85d1004e0802024c24f0032125c117841d036a025c04385a509aa3bb2020c497045e093c1fa841c804f08fc176401b82de2832009c2c703ed0046008801b02ae004a008c027239e00441a580132ad219a419c84a505b2025c75e40278082009c0e5834b002655a4026805100c6245c62485cf014a012409b8aff2966460c8dc8c9711ce12e43f2807d00f21d743ed88191152460421c92f70e821ee402b84d102810126020804d00c6312405280270b9e245c48c80510e22072c19d834b0606296c483891b1166213c2c082350fc21f943ee804b009215bc2b68597105220648c0805d00da0e340ff85eb091e1e32031c04d0082009c1a5838b00c6297c3b9838714aa0fb453040638026009c02880410ae220dc02693cf08b501460268041004e004cab480b518ce0e2c1c38a69279e31ba026c34b002655a433480132ad201340138041016a0e2c53485710082009c0e581dd002655a402895ef299d01460099569170901360138041009a018c1c58571106e28a40098041004e072c0ee956900a21292031c041004e004c57f91b9188e13ac9db8c4d04c20f34101404d8696004cab48668804f0d2c020815d009a0e6c0278063004e1372031c39b095201040278063082d009e0099569004d018e1cd834b08a2004cab4836b063e211c15187e5080e046c3ed8253082a0a2caa6404d809a01440948013022e568a028d5ef0025013620a80132ad20dac20b804103960c7c81387e5059257bc14a404180260104262804d1eea1302026c041098a0d1c00995690a021c0c09b8011255a006c2a1833b009a09f4031816509a21f843ee81ad110e101c27184a10c7e55ac94985f1202d01360098041098a4ab400d82ff069a1f8441495690a0209f419984d1035a101c0394041808201441a380132ad2140411f84230ba212ec02681050a964ecc260867910d606b4414840709be01cea6a84e280a3010417f90bf002501366c6801280830d1c00995690a02006c25d85a3063a192c38d4037814a1c3c41c826d0cce0b82014c02901e6254a014d11d107e42240e680d701ea044a009c04d003608fc01b8013015628a4028807300822dc41668cfb28f6046c25d808f0092447442481cd11da23bc5ad864f005213f2020c013015604d4020408f802600dc03984bb00a2013400d9003011d02ae06f8013015604dc03984bb006e014488e884310da20f43e7909d11da23bc5ad864f0ba2400c85e886f09da53c42af803d0ade214c03740df809a0962055c073002612ec01b8051223a210c436804d00361c3c962808e807f16842cb803f0e1e1e243c3874b0b5602ac93b95f3013e0f62055d11d1086424c41e8815039a01f498893a927624c54454408f847e2d6a028c4c5009a006c00980730032007413c84d509962dfc343875b00262de42dc808f00a1029e20d9022811f013400d81d31d69014600c804d00361c640098b7912ca23b447784bb006e01cc5148cfb0082022c1328b5a809b004c1a58dfb002612ec1a58073003201348ab888105fe19a4625918d1eb64212026c01300e601345bf84cb00390136262804d00320144004862510c60d2c039801309760734a418b7d0fb2463462540518696004c03982ff2aae3c2400e833109aa132c5bc894916fd01360098278807f15b42e690c0806f004c029402b81061252013c36b063e105a009c0270036004c1a3804d00e6006420b844d08c60c6c3a3902d06d6555c12984c508b21a1c4318724804f01cc0098347009a00ac1cd8927004d00ae0398013068e08fc1eb844d039a4884a0b402786d6118c20b401380e600dc01384c114c6006c15b803f009a00ac0398037004e1304a0b884310da20f440a909d14c6006c25381c90026169417183410ba2453c0818349235a47e46cd80ab274a07cc7d7856302b2140a01fc073006e009c2609417108621b441e8815213a)) (q (ReplayFast.packedGroup 6 0x169c99b400d85a20a22002d4c30042046c0108005201a530c031800d006301c4786402183ca0a6400a933d000a054c006c94f0a6a10f40ce915d05890016010800d008600c4006804300e20084002811b201a018c786407184d202cc105820680c7390401c800f075208a401a8763027a073c0318f408087003c0108005075208a4008833923ea149c021400d801e11540108005007200d400682a704de10f40ce85a32b610036010800500720032031c1771cfd003601a826f087a067408d85a31d790016002815303aa4d4499e91f5001a0d943cc4021801e156c1e540058072003c1d48229006a1bb411b8071014a001404780210a6215640f381e5030e0044060804326fe4bec0754021814a01c411b85e30bd20082002c0a500e208dc2f185e9000a0086010813100c5008676680a500e2003c1d48229002207a40b18339199647d4010900d1e1a010c09e82830c2e073c7964005814a01c400284c5046e1bcc01c800f075208a401a855903ce07940088339199602ec021818723960304053918d26fd02960388005098a1bcc01a9569014a15640f28e3705fe02ec8e580a7231a150c2d7864709c902ee0088aa3231a24ea052c5e70bc655a40388005098a08dc76680a5002202ec5498217014e0c548ab40bb8dca00d4a5a8101066227d2053c0111526085c26685851b910296ab485e70bc601c400284c5046e1b9401a8131093e27d417f94c3023d01c611b803900cf00d470c4005846e08e42f185e90dda1b9401c800f006a00142ad92271d9a534403383ab1b7a4e1c19a82fd033e433c03881330a3605e42f64067800a156c91382370bc604c42f48063a986019a002c2370bd21bb43798039006a018c9d68005011e029417d8305035617648068e411ef24452052c1a90582431c033408f846e17a437686f31b7a4e1c17e90cf27aa019e0fd826f011d0016114800480c708dc2f185e70072003c1d4803526a215640808ecd0c2e018c800862f124a433c52a8e1880c718549a8803500ce4334182887b00c60eaa033c2a70671018e01a85d9201a39047868f790a92162c09e8f3f1cfe05ec46440438f8240347208f0d004a04f414881cf1e85001671c8035000a3f7479881471fb500e600783cb0a52054c01c8fd7001e38e4781813f06ee01ca01cc5290072010c9e6807702a608fc29a843d001e0f2422183850b8207ec8f340438072489c2ad800f282a3b340338e2680730f2c007403185320052007c031001e54446f2400f801e1fa411f803100720a649139357014900e611f8031001e00e415281e5054e054c00a826f1a6900e6008922705a2392ca32804517ee085a018c0a7047e003c01c80430ae2018c72580310a5243640a98045001610f4034c4a91fad018e021800f047e029c01c93cd08ee110c9ad806902a618dc33380632a0d010e0078691001e08fc05380390a52054c9ad93cd088618dc7ed8063008500e601a810508ee02ec806803921b2489c06a8153038e087c08d8fec817711dc2b8806902a611c43338e750615029e00787e91a5e00d4048821f1a6a14a40a9823f001e1f0400881e5014e0ec42eb825d0246110c3d68062814f086c330865f0afa3e2200ac269002a082c75640a5801e03ec716821d0205003e11f800e811b13c40014033865e0042007c00f006600d47ee403382aa0294019821f044e003c08584f12ad205c404695572ad2023424c8a63006a01dc217842b0fca21140ae870906fe029c8df80811662285c5998f6901760312053d56901a2029c1c440c5a7ae3442019c15504d613c405281552ad2003c0ae8709006a048407d80c5084a00cc0768907237e1f9467080fd108a176c54e860319be04ac033944729d63b32019c033001e0e541c98a63071200249eb837f1d9a186a090c0a502aa55a40078f69088645dc090839507461d1c108412182ba0554ab4817114e21f7c3d287e50eba07cc0908ff1044104862d2896314c657d412280fb01424f341db8004814b055411480a50886163c062c56501f502961f480ed2ad232ec0ae8709196a048405285cf08ce12646af812b025a195c2c781fd018a57cc1c281ef0eae438c6ad881509ee32e42589180825b55a465d83e902ba163c1704121aad205741f48cb5197602942c7826c801f08a40d7800e82370c147a488fe822f06f42d1837082270ca4008401b8036002a082c03528ca345410f80f4820700d407ace5b083241c2044c287011100be017861a80c70e141d0843d033a14d403185c081e70044078c63702d9039e00b80fa81bf0fdc2ef826a81bb0a6400840d782aa00d472d90711e9e3f7406b92f1055a0abc7d4865f20ea05f413140d7806a396c7a7803d0f2e1d2432f907526a21ff478f40ab8d5201ca047c5350b8210f4124819c81130aac008408782ae02ba039c027036901b62e891b307f6420a031c7030b4640ba00bc52902a6018c00b832908a9018e00b83290656018c008807702ae489c073823f0d2213142bc80cd02ba18a41a18f21276a565a031d511002f15f40188427002d006e00488b71172006c510406195ee2d5c1b382ba80bb2334008405180a2002202bc3b507721e12028ca5323662a2a005c02700a6014402b833d00160dba026c7ad0021002e1cf8019001202040b084cb0e8e0af400583bb014a49dc77c804d051d) (ReplayFast.packedGroup 6 0x21c000400381de3f5a000c0af000600fc5fc800107fa0d545b5801305fe0cac5798c1d037e020491b82490092305c608924b1819004e010803f17f2000400b8b6b07fa006457980811d7a0c8419380110096004a010cb6b007e2fe400083550032168c2d280130baa3032009c021183900060168001002600845b5805316de112c00e82850135004eab4800316d500060008013013a00a2046c12901520532014d5690006293a009c1570002004c00483c1149e294c8ae8a0c8027004c0ab800329860c32009c1d31c8a04a48c686e306b60cdc14d87f880030004009800302ae3072009c0032ad22dac001956915e600a4009832f00220b4c07b8250802700b4001956915e60c3c1fe808100321c641ad900d0342004c34286cf2012199c3268e9c802755a400c8083059a199c5f3801307aa0b02041cfd71c7214a40804029805a000cab48af3061e34bc001956907fa2bcc0408137065e004416980e11a690006000815707fa071401680290622027c2d18703003219ec5798081009242441248c0d182e30442328c050952020c04688d0805300740168157013e2dac18988eb11d200a4225409f80020d5204dd22f16c5020e0e287030cf615c402785f710d621c443388690ede200c3ae87cf10ca0efc37380c3257a064c041873f05cd023644c886d112e221c2b885f2805b02bc016802102ae2fb2016d569005a2fb2041c195017e051201fc34b015d00b600180ae8043000c0008bfd0042555c57b831b16dd0086000800317fa020c1398a6314a6141c00c84a3093202d460a94c300220b4457b94e51102220c26284cb181e3064082849b1825000e0418001000609cc5b78af70102008452984a7282e09b4420883f108606543b7908921260ba40088fd7059a206c5f588cd17e1008600180010042126482d8c148043000c0008fd7298621e400882c717d5004e24080108007141c00c800300221eac00980f100e5004e00180110106129c0a48013065e1c6428380190c6e03c42c686cb012e32747474013894e0cbc3d5850700320074029803f2aa6233441f8b5f2112057c07883c301aa026c6ef813d1ca9000e02b8083005a283438c8927086a0d4c17f8ae720b62bbc2ed8499108220f444387cf00422bc4283801909ce2594001862500262b92010c1670d024994173802115c900b604e82810e32020c0e6850700320f040398027144e13c419086110c8e2914265815f149a1a1c1128965114216e48af808d17a6290c03382570c063e547c88e33005a3caa046cead07ca1a4a041c44b0002107c04f80af0106141c00c846d014220fc84488410ede0044190808d124e405c00480e305a65012046c5070032020c236820d0e120cac2908fd722b60b4c163840d0012023421440a1841a1c24415409f841a1c24000841f08da027c057844b0a0e00640788637081a16348ad8520813f129ca61800880030004225820d07ea11b2041c499094e0bbc82d800880af129c24040018002015c00e82ff06460c440088ae729863d24506865b15c9015e02b80a10106027c00840a186a6505c2ed8a0d20b62bba04fc62906a620fc421886510da187a041c35300ae073438294c3141a129ca0b883d108621b40418fd70cbe19641668ae5119a2b9c33d872d0bde0d12041c2eb06a5015e1a98ae900ae2bac2b8811880af2ba45318a0d0d2a530c14991cf22460762000c0af00020044a6180010022015c041915d144e23ac4748b5f062600a2041c2bf05ae0f041b684a702e9015e19488cd002e00fc8ae8081064e39fc1e082f71d3a0abc855403f81da289a000c00100ae4574a1b8a270ef645745af915d039a135c19280c920b619d494f859d0c524974a1b85070032005c5b188eb11d22da45b3803f093218e43958b6516ba0f7c39d92b720b9015e23180528003118c0298705017649d400080a1013e020c93b84d70cd607340c1883f1026210441485a109a657c41ed8411081e015c36d85cb0f6e1fac3fa877d0f7220743a586270cca0f7402a944d08a642d2082d16122ae4b043f284c500ee20647fd82b282070ddc055410182864baa07ecb91147e196c5e740ed8cb62d72075c5450ced035647c81c081a70aa400840d1801e02ba067c053179e12fc2de8b6e81970ea409240c5821e0042060c2f90021012638185a109b2012205dc1cd02fd02ce05f85630272034c1f7402982be1c0c26b877b0051029e0f89552814b17e400840959c723aa473e80af0452073c01281968037141c00d82cd05a60044466835104320d9c572406180c2075a047c009237a002a00fc38f07c6033c04a8399078a0de41bd85410196118400f40638b1a43a4344819f22c5010e1b7800906ce2882018cd550ad5008612a8e44801b00e400783a9045200d48068e4101f6008c0188f410042073c00692268063390401c900d01f6008c00783a9045200c40218921039e1c9c9a8881e808700c401c80fb1e6e10246504031a01a00e472080fb0046003c1d48229244e00340e78f38801b00e472080fb026e04f4018826e800b00e41148035000a489c0b18339199640340068ebd1cfe051c757400d801a001419c8ccb201a058c9138011045200842d182d10309008601a8f10801b001419c8ccb201a058c0088039001a0b441a7802101020e72010c00f075208a401a8ebd1cfe))) (q (q (ReplayFast.packedGroup 6 0x210441480a703be04dc025808b06be4ec4a2688fb003e23f2008c00100a61c2409a805d178600ec5cc400d8002027c09b804700a61744051800d039a554c9a380a705ea4394136883d03be1514277909d0f9e0fdc437855f007a0044479806e802315c4029400d8002028c04f80530ba22ec45e780cb088a453c26d80dd0226219c00e8e4517321f3c03a8b8d255e01b400b4007838a013c02985d1000e45a4257400780a617440518f7e800b00240118042800302740009547079603440618fd7009238e4a3e956904b62e7c5188319048e4a2409f87bf052d0006002800d000202f400380b10752005401c801126a2000c0288024802300e47eb80b119a234d2002c00d017a001cab48004801b000400380b1002a00340089351000601447d840118a52000c87d8072801b02f40038a2b002228ac22f80aa800f00041d480bd0032003400a80310072001c9a88003004a00fc05c4007803200340008015006202f400c8039005e009c7eb83cb06ee11cc039807f000e3a9a017c3a900060254012821f0121009e7eb803900f6023c71c8019026a028400880bb010a000c013802f00e500c6000800d017a014c7eb8a37026a017c02a935100063c0c51d8a2f006202cc0e882b5006d0156052800d1fae28dc09a80010032005403d808f017a036c28884c50062000c0438469016e179409980a900b234ba018c7c91475003605e808f00f600c4006809700f2019c02a80858a5a03240c44079817a0012006c0bd006200e400c8001002a003402a801102d635d407f8d348063023c64f8001017a014c2c48a2b214204d40508031146e0e14a25883d102a4ec42fa893d0722031c04c4045a4e60c1a000c0bd01a201145158e3900f228c47eb810101a602040008d2e80f3034451580791fb5011605e80310742011404d8436806301ec05780b7011e028406c8f0f0132031c01880c880f301e424940719f86022a012ce39201a009474e80ad1f750006042800080cb08a4032406184520182007c00f000100160028000807300e40004011800201c4008401b8452006a009c2290025033e11480ce809708a40254029845200a2006c00d00010236140808c81b703f4008406380c6004204cc09900210366766800081ab0a0413b406b845201aa064c3d30001031e105800081870a04a3c40bf84524b3205bc0b7000102ee7a480108167554400040af84d20042054cba500210286a0a8010813f1eac008409b84ce004204bc2a10021024e14f8010811f07940084089854e0042043c10900210206152801080f7078c00840678c5e0042012ce39201a3eec7038fad098603aa00ac455010e02bcab482ff065a07941528299002a054c0128a2b00ab14d4011894e804b054cab48171015e38e47eb8f0300060094004800b00aa15f486e844300ce008c07d8a15116e288450d8a1100f602fc24c934d109e1cd42db4067aad2020202ac0031ed2019c03b803900a9019e03380030101021e95283cb00220a940a981028007000c7814081810228d2042c00f253a55a406c4051aad202e2003c051094e001a040c00b001201cc5178105147501f60f5851280f3014c09b92ff0126053a036c22b0561009e0a88e290842021401385a51ff9019609b80af0052049202dd0e901b6547202ac00900164b945174049993e0122028d1a910a6017a025d1e901a901261468052807718fc08e8212805f039423f813525c5008e017803b018e00e429480af0d52008a023c23f000100be0638049003200bc32693ac805f012401d8097008e02bc017861b06f6120a023c03b008e0cbc22a40478092006438c86cb01b602041ad81a10582011c69a40498076020400c9351009208fc0098d630afa54440d18083060e086c690404980764d440a98081015e00e46b1807306ee0f2c01d403f8c6e004201dc03f010200eca8880fa807700fc01d80d10032031c2b980f126b500fe040803b01a21c6400780190b1a00fc06d86cb21d232740d082c1008e061c1d58ca70cbe0eb4ad840478a52174c8868088807f020401d80d1003216340078001014606fc8f28757024e1c641a0835701f6025c2c1911b00ca04542b18161148e0444655403b888a003c00080a301a202040df91e5007e1d5c09380e7007500fe04081bf001e00048f290931086028c08891e300b500ee051806d06b900a605780138026008c3d584548027008c0098019000200a401d8a2100e60064000808f0baa2a1a01dc00b001201cc38c800109fe1c3c1b39205223a1314308849901e20ddc086803b237a2a14541911b08ae14ac2f28fc8807718440048a1d142604d48d98dcb005b01dc03340298012002c34a8a3b0ea622fc45e807300320ea400e803b147212f41bb8a35020e454a011c0130752000404e8009001600b451d8a3f117a22fc27f801d09ae00a41898022805b002c0048073000200b427f870f06ce481488e803f01f2289455e80811292014201fc0090016000438784ff240a44741b3807322ba011c78d8949157900b600585d10012028c56285a30e06002489a8a2080531c3c051834109ae478c01190032be620f40af807d00f202cc4a940238ba2028caf89003276a44742cb8023107a42741198231007a4354a09805480434d440484017a17a491c8ee40138026363401340138e3e48bc87081b48003) (ReplayFast.packedGroup 5 0xc0068fd7003a0044385826d0056551c03b8879242a1f0a008c00100060b1c43c8b8c801b000406780cc801700040178046800b0014003c00b000500160008007008e019494e800500a5001e0019547079600041ab8efb0006551c00388790d222ec46bf8b88800f0004029929d008e00160138005268e001c249400baa8e0f2a002c0530ba22ec447888f3146213fc03840038002055c00080470032003400280030026027c00484a70002027c004803300c60044294830700160112009c001008e00340028003002a129c24c84a30012004c1b981d3018a574200ac001008e001400a80310011005600c800d000a00440c08fd7059a005400d85a3002e083a00dc001049a0174495848901260c3c1834017800200544958327002d002e10d80bf0345000e0008019000600cc005803f009a33443268d348017000404f8009006600647eb82cd006e0bc2001c0010032045c048800b072a004c0088557026a0bc416680d3000500460088fd6801700041b880190ae241e4254849d0012416c1be40058002003402380050026002c25380010026071405180230032006c1d285d10e1224dc07981d8803700040058013038a008c00c83a516ae22242d180210201002e0008013004600647eb800b06ce006c01982cd006e0d4200dc0010046004c0058367002a00047eb813700c2006c166840106a20c44495801781260c1a00acfd7011202040b5813d1cbe197c731400b80023f5c00c800b00660b3401b8b148017002c7eb40118122034c690400b800201841d2913d059a2c7c02e8b14800b00040068023008e001400584a301ae027c259400b8002008c0058011024a2882008c00100660004089802516ad002e0118016800b00040068047014600141b3870b02ba364c018800a800b0004011801f0022049400240118002044c019802500c100360008047003200340098137002212bc09d84a700ba04d4172863f002a12fc019803780b6025c49540158002123400984af0392014c38785d100f900460008047001a004c00884a70002014c0088047001a004c051826d10a60052008c001008e00340098137002228dc09a9011010500460008047001a004c09b8fd72022000409a8bc3023a18fc02e8b9900a61c240e280a30ba20d0400c801d241a00443b0822d179e0b74019805b01a60c1a006c001008e014c2e8800d095e0e9c8b484ff006301940408152801b0004023802f03a60304006402f80a64a7401393470082014c05381df000e23cc06f808a804f014c5d881691475009675583a4803f028c011801706ce1c2c6c9815c802f2cdc0b483a4802b014caa9883d102a)) (q (ReplayFast.packedGroup 4 0x23400c801b003e11f406a801c803f00040058005001e004c00180171fae00540048435024a01ac2b884a3092207d47b240198422085400c8240802b015c25483948027002c0098fd7002a06f425180b4802b004c0028003064618a42d1801480270014007800b002606f405a8d7703ad004e000800b000a000c1698009058e003c314801310f2006a009c001024a002c0098210803b0014403800280370bc46bb83ae8033062c10c401780020014007800b00060b4c163800903a610d404682f1075e35dc10c4015836215c406b400b800e002c008c15700010036169806880170004002800300460044005815d001a074c00a8435074a128c0468fd7058e0d4200ac0230575002e0008011000a008c0078003001a074c0928015002e10d4035808d00322cdc58d8b11039a002c8d940198046003ca7884a310ce03a458f4017800203342518b56802b000400681d300220014011800f00063f5c1b382c716ae10d40468b14802300040018629001a0494008815d0027000caa3885f26e6175a008c003000a1a5401a85a32a8e03d406b400d800a008c00784b3003e010a005c2c70059001600081570002001425780530006011c02b8029074e0ae403a801c800b001c0008005024a002a002c00106ae3bec000800b008e028c00c800500a6) (q (ReplayFast.packedGroup 1 0x4008837080030004002815d0016000c251800d1fae00241638879041d00160088001000a003c00580030026005c7eb80150012074c092843500d6) (ReplayFast.packedGroup 0 0x3800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29658 : (runProg 6 (evenMask 217) (s29658,get4 s29658 0) p29658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h60 h78 h82 h84 h86 h88 h92 h104 h106 h108
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R (R Z7705 u40 40) u104 104),(R u1 Z3 1)⟩,⟨Z1046,Z4867,Z1046,Z1046⟩,⟨Z1933,Z5467,Z1933,Z1933⟩,⟨(R u88 Z2900 88),(R (R Z6719 u68 68) u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z261,Z3854,(R Z7852 u116 116),Z261⟩,⟨Z1288,Z4993,Z1288,Z1288⟩,⟨(R u106 Z2187 106),Z5600,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3140 63),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4300 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1501,(R Z5106 u78 78),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5807,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u60 Z3265 60) 63),(R Z7107 u92 92),(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩,⟨⟨Z692,Z4747,Z692,Z692⟩,⟨(R u106 Z1756 106),(R Z5336 u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2719 49),(R Z6438 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3456,(R Z7463 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3701,Z7732,Z35⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4917 u78 78),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1969,Z5510,Z1969,Z1969⟩,⟨(R u113 Z2958 113),(R Z6746 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3881,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u82 Z1323 82),Z5016,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u60 Z2252 60),Z5668,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3197,(R Z6974 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z529 15),Z4432,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1517,(R Z5135 u78 78),Z1517,Z1517⟩,⟨(R u49 Z2510 49),(R Z5980 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3316 u124 124),(R (R Z7157 u40 40) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4786 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1813,(R Z5364 u86 86),Z1813,Z1813⟩,⟨Z2767,(R Z6490 u92 92),Z2767,Z2767⟩,⟨Z3525,(R Z7594 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R Z7761 u108 108),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4952,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2025 u104 104),Z5538,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 (R u60 Z3025 60) 63),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨Z364,Z4064,Z364,Z364⟩,⟨(R (R Z1392 u83 83) u92 92),Z5050,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2345,Z5720,Z2345,Z2345⟩,⟨Z3220,Z6992,Z3220,Z3220⟩⟩,⟨⟨Z581,Z4579,Z581,Z581⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5160 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6074 u40 40) u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3351,(R Z7351 u83 83),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z761 15),Z4810,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5394 u86 86),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R Z2802 u86 86),Z6566,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3566,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3816,(R Z7810 u108 108),(R u1 Z213 1)⟩,⟨Z1256,Z4973,Z1256,Z1256⟩,⟨Z2125,Z5561,Z2125,Z2125⟩,⟨(R u60 Z3087 60),(R (R Z6876 u68 68) u108 108),(R u60 Z3087 60),(R u60 Z3087 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4152 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,(R (R Z5087 u78 78) u86 86),Z1465,Z1465⟩,⟨Z2376,Z5764,Z2376,Z2376⟩,⟨(R u127 Z3248 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4692,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5317 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2607 49),(R Z6302 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3410,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3410,Z3410⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4835,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1900,Z5427,Z1900,Z1900⟩,⟨(R u127 Z2846 127),(R (R Z6646 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3616,(R (R Z7675 u92 92) u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R (R (R Z7713 u40 40) u104 104) u108 108),(R u1 Z7 1)⟩,⟨Z1064,Z4900,Z1064,Z1064⟩,⟨Z1943,Z5472,Z1943,Z1943⟩,⟨(R u49 Z2926 49),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z270,Z3861,Z270,Z270⟩,⟨Z1295,Z4999,Z1295,Z1295⟩,⟨Z2212,Z5607,Z2212,Z2212⟩,⟨(R u127 Z3154 127),(R Z6931 u83 83),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4332,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1505,(R Z5111 u78 78),Z1505,Z1505⟩,⟨Z2467,Z5813,Z2467,Z2467⟩,⟨(R u63 (R u60 Z3269 60) 63),Z7118,(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4753 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,(R Z5342 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2733 113),(R Z6454 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3464,(R (R Z7480 u108 108) u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R (R Z7741 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z1129,(R Z4938 u86 86),Z1129,Z1129⟩,⟨(R Z1973 u104 104),Z5521,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z2978 60),(R Z6783 u68 68),(R u60 Z2978 60),(R u60 Z2978 60)⟩⟩,⟨⟨(R u15 Z318 15),Z3886,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u82 Z1334 82),Z5021,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u60 Z2262 60),Z5676,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3201,(R (R Z6979 u92 92) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z544 79),Z4468,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1527,(R Z5144 u78 78),Z1527,Z1527⟩,⟨(R u49 Z2522 49),(R Z5992 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3320,(R Z7296 u83 83),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),(R Z4790 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1818,(R Z5370 u86 86),Z1818,Z1818⟩,⟨Z2773,(R (R Z6506 u40 40) u104 104),Z2773,Z2773⟩,⟨Z3533,(R (R Z7616 u40 40) u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z146,Z3764,(R (R (R Z7777 u40 40) u104 104) u108 108),Z146⟩,⟨(R u88 Z1218 88),Z4956,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2083,Z5543,Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R Z6837 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4084,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1400,(R (R Z5073 u78 78) u86 86),Z1400,Z1400⟩,⟨Z2351,Z5729,Z2351,Z2351⟩,⟨Z3224,(R Z6998 u116 116),Z3224,Z3224⟩⟩,⟨⟨Z590,Z4588,Z590,Z590⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5167 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6122 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R (R Z7365 u83 83) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z765 15),Z4815,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R Z5409 u86 86),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨Z2806,(R (R Z6604 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3579,(R Z7650 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3827,(R (R (R Z7825 u40 40) u104 104) u108 108),(R u65 Z227 65)⟩,⟨Z1264,Z4978,Z1264,Z1264⟩,⟨(R u106 Z2169 106),Z5572,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u60 Z3092 60),(R (R Z6882 u68 68) u116 116),(R u60 Z3092 60),(R u60 Z3092 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4253 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R Z5091 u78 78),Z1471,Z1471⟩,⟨Z2382,Z5776,Z2382,Z2382⟩,⟨(R u127 Z3252 127),(R Z7029 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z643,(R Z4733 u78 78),Z643,Z643⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5322 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z6320,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R Z7433 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4848,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1911,Z5440,Z1911,Z1911⟩,⟨(R u127 Z2852 127),(R (R Z6651 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3620,(R Z7683 u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R (R Z7717 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4908 u78 78),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z1950 u40 40),Z5484,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2940 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3868,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1304,Z5004,Z1304,Z1304⟩,⟨(R Z2237 u108 108),Z5620,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6943 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4359,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1509,(R Z5117 u78 78),Z1509,Z1509⟩,⟨(R Z2478 u40 40),Z5857,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3273 63),(R Z7123 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4757 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1797,(R Z5351 u86 86),Z1797,Z1797⟩,⟨(R u113 Z2745 113),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3500,(R Z7568 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3733,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1153 u24 24),(R Z4942 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1977,Z5528,Z1977,Z1977⟩,⟨(R u106 Z3001 106),(R (R Z6790 u68 68) u116 116),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4012,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1355,Z5026,Z1355,Z1355⟩,⟨Z2303,Z5706,Z2303,Z2303⟩,⟨Z3210,Z6983,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),Z4516,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z5149 u78 78),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u113 Z2527 113),(R Z6022 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z752 79),(R Z4798 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1827,(R Z5378 u86 86),Z1827,Z1827⟩,⟨Z2781,Z6540,Z2781,Z2781⟩,⟨Z3542,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3771,(R Z7794 u116 116),(R Z162 u20 20)⟩,⟨(R u88 Z1228 88),Z4963,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2105 u42 42),Z5548,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3063 127),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,⟨(R u60 Z1407 60),(R (R Z5077 u78 78) u86 86),(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨Z2358,Z5749,Z2358,Z2358⟩,⟨Z3228,Z7007,Z3228,Z3228⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4608,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1629,(R Z5183 u78 78),Z1629,Z1629⟩,⟨(R u113 Z2572 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3376,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z789 79),Z4820,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1885,(R Z5416 u86 86),Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R (R Z6632 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3591,(R (R Z7664 u92 92) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3831,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u65 Z238 65)⟩,⟨Z1273,Z4982,Z1273,Z1273⟩,⟨(R u106 Z2179 106),Z5577,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3096 60),Z6891,(R u60 Z3096 60),(R u60 Z3096 60)⟩⟩,⟨⟨Z459,(R Z4273 u86 86),Z459,Z459⟩,⟨Z1482,(R Z5097 u78 78),Z1482,Z1482⟩,⟨(R u106 Z2391 106),Z5782,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3256 127),(R Z7035 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4738,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1735,(R Z5327 u86 86),Z1735,Z1735⟩,⟨(R u60 Z2664 60),Z6342,(R u60 Z2664 60),(R u60 Z2664 60)⟩,⟨Z3436,(R Z7441 u116 116),Z3436,Z3436⟩⟩,⟨⟨(R Z941 u20 20),Z4856,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1920,Z5453,Z1920,Z1920⟩,⟨Z2870,(R (R Z6678 u108 108) u116 116),Z2870,Z2870⟩,⟨Z3637,Z7688,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R Z7726 u108 108),(R u65 Z28 65)⟩,⟨Z1084,(R Z4912 u78 78),Z1084,Z1084⟩,⟨Z1959,Z5502,Z1959,Z1959⟩,⟨(R u113 Z2952 113),(R Z6737 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3877,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u82 Z1319 82),Z5011,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u60 Z2248 60),Z5659,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3188,(R Z6968 u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z517 15),Z4383,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1513,(R Z5127 u78 78),Z1513,Z1513⟩,⟨(R Z2503 u108 108),Z5870,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3294 127),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4765 u78 78),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1808,(R Z5359 u86 86),Z1808,Z1808⟩,⟨Z2757,(R (R Z6474 u92 92) u108 108),Z2757,Z2757⟩,⟨Z3517,(R Z7583 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3745,(R (R Z7753 u40 40) u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 Z1165 88),(R Z4947 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2002 u40 40),Z5533,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3013 u124 124),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4051 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1367,Z5044,Z1367,Z1367⟩,⟨Z2321,Z5712,Z2321,Z2321⟩,⟨Z3215,Z6988,Z3215,Z3215⟩⟩,⟨⟨Z567,Z4568,Z567,Z567⟩,⟨(R (R Z1552 u78 78) u86 86),(R Z5154 u78 78),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R u113 Z2532 113),(R Z6056 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3331,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z757 79),Z4803,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1834,(R Z5385 u86 86),Z1834,Z1834⟩,⟨Z2793,Z6546,Z2793,Z2793⟩,⟨Z3557,(R (R Z7640 u92 92) u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3794,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u1 Z199 1)⟩,⟨Z1238,Z4968,Z1238,Z1238⟩,⟨(R u106 Z2112 106),Z5555,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u60 Z3080 60),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u60 Z3080 60),(R u60 Z3080 60)⟩⟩,⟨⟨(R u1 Z415 1),Z4120,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R (R Z5082 u78 78) u86 86),Z1447,Z1447⟩,⟨Z2368,Z5757,Z2368,Z2368⟩,⟨(R u63 Z3237 63),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,Z4636,Z618,Z618⟩,⟨(R u88 Z1647 88),(R Z5191 u78 78),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6158 u116 116),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3394,(R Z7397 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z793 79),Z4825,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1894,Z5422,Z1894,Z1894⟩,⟨(R u127 Z2834 127),(R (R Z6640 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3596,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z249,Z3845,(R (R Z7846 u108 108) u116 116),Z249⟩,⟨(R Z1283 u81 81),Z4988,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5583,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3127 63),Z6899,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z480,(R Z4279 u86 86),Z480,Z480⟩,⟨Z1496,(R Z5102 u78 78),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5791,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7070 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,Z4742,Z688,Z688⟩,⟨Z1750,(R Z5331 u86 86),Z1750,Z1750⟩,⟨(R u49 Z2706 49),Z6410,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3451,(R Z7448 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z1032,Z4862,Z1032,Z1032⟩,⟨Z1929,Z5460,Z1929,Z1929⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6706 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3644,(R Z7694 u116 116),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,Z7706,(R u1 Z4 1)⟩,⟨Z1048,Z4872,Z1048,Z1048⟩,⟨Z1934,Z5468,Z1934,Z1934⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6720 u68 68),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z262,Z3858,Z262,Z262⟩,⟨Z1291,Z4996,Z1291,Z1291⟩,⟨(R (R u106 Z2188 106) u108 108),Z5603,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z6927 u83 83) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4301 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1502,(R Z5107 u78 78),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5808,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z693,Z4748,Z693,Z693⟩,⟨Z1761,(R Z5337 u86 86),Z1761,Z1761⟩,⟨(R u113 Z2727 113),Z6442,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3458,(R (R (R Z7469 u40 40) u104 104) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,Z7733,(R u1 Z36 1)⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z4918 u78 78),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z1970,Z5511,Z1970,Z1970⟩,⟨Z2961,(R (R (R Z6776 u68 68) u83 83) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1324,Z5017,Z1324,Z1324⟩,⟨(R u60 Z2259 60),Z5669,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3198,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z531 15),Z4436,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1518,(R Z5137 u78 78),Z1518,Z1518⟩,⟨(R u49 Z2514 49),(R (R Z5982 u68 68) u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7163 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),(R Z4787 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1814,(R Z5365 u86 86),Z1814,Z1814⟩,⟨Z2768,(R Z6492 u92 92),Z2768,Z2768⟩,⟨Z3527,(R (R (R Z7613 u40 40) u104 104) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R Z7766 u116 116),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4953,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2027 u104 104),Z5539,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3031 63),(R (R Z6834 u68 68) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4072,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1395,Z5051,Z1395,Z1395⟩,⟨Z2347,Z5721,Z2347,Z2347⟩,⟨Z3221,(R (R Z6994 u40 40) u104 104),Z3221,Z3221⟩⟩,⟨⟨Z585,Z4580,Z585,Z585⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5161 u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R (R Z6075 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3352,(R Z7352 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z762 15),Z4812,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z5404 u86 86),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R Z2803 u86 86),Z6568,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3572,(R (R Z7647 u92 92) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3817,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u65 Z221 65)⟩,⟨Z1259,Z4974,Z1259,Z1259⟩,⟨Z2135,Z5562,Z2135,Z2135⟩,⟨(R u60 Z3089 60),(R (R Z6877 u68 68) u108 108),(R u60 Z3089 60),(R u60 Z3089 60)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4156 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1467,(R Z5088 u78 78),Z1467,Z1467⟩,⟨Z2377,Z5765,Z2377,Z2377⟩,⟨(R u127 Z3249 127),Z7025,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4696,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5318 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),Z6308,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3412,(R (R Z7429 u92 92) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u84 (R u82 Z904 82) 84),Z4837,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1901,Z5428,Z1901,Z1901⟩,⟨(R u127 Z2847 127),(R (R Z6647 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3617,(R (R (R Z7679 u92 92) u108 108) u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R (R Z7714 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z1065,(R (R Z4905 u78 78) u86 86),Z1065,Z1065⟩,⟨Z1944,Z5476,Z1944,Z1944⟩,⟨(R u49 Z2929 49),(R Z6725 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z272,Z3863,Z272,Z272⟩,⟨Z1298,Z5001,Z1298,Z1298⟩,⟨Z2214,Z5613,Z2214,Z2214⟩,⟨(R u127 Z3162 127),(R Z6934 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z499,Z4336,Z499,Z499⟩,⟨Z1506,(R Z5112 u78 78),Z1506,Z1506⟩,⟨(R Z2475 u40 40),Z5815,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 (R u60 Z3270 60) 63),Z7119,(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4754 u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1788,(R Z5343 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2738 113),(R Z6456 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3465,(R Z7481 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,Z7742,(R u1 Z42 1)⟩,⟨Z1142,(R Z4939 u86 86),Z1142,Z1142⟩,⟨(R Z1974 u104 104),Z5522,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2990 u42 42),(R Z6784 u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z3993,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1337 u92 92),Z5023,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2264 u42 42),Z5698,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3203,(R Z6980 u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z545 79),Z4476,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1530,(R Z5145 u78 78),Z1530,Z1530⟩,⟨(R u49 Z2524 49),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R (R Z7320 u83 83) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z748 79),(R Z4793 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,(R Z5372 u86 86),Z1821,Z1821⟩,⟨Z2774,Z6512,Z2774,Z2774⟩,⟨Z3536,(R (R Z7617 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z152,Z3765,(R (R (R Z7779 u40 40) u104 104) u116 116),Z152⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4957,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2096,Z5545,Z2096,Z2096⟩,⟨(R u127 Z3057 127),(R Z6839 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4088,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u60 Z1401 60),(R (R Z5074 u78 78) u86 86),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨Z2352,Z5743,Z2352,Z2352⟩,⟨Z3225,Z7000,Z3225,Z3225⟩⟩,⟨⟨Z591,Z4592,Z591,Z591⟩,⟨Z1606,(R Z5168 u78 78),Z1606,Z1606⟩,⟨(R u49 Z2546 49),(R Z6124 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R (R (R (R Z7378 u40 40) u83 83) u104 104) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z766 15),Z4816,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R Z5411 u86 86),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2808 63),(R Z6612 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3581,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3828,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u65 Z232 65)⟩,⟨Z1265,Z4979,Z1265,Z1265⟩,⟨(R u106 Z2170 106),Z5573,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3093 60),(R Z6885 u83 83),(R u60 Z3093 60),(R u60 Z3093 60)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4255 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,(R Z5092 u78 78),Z1478,Z1478⟩,⟨(R u106 Z2385 106),Z5778,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3253 127),(R Z7030 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4735 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5323 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z6322 u40 40) u104 104),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3418,Z7434,Z3418,Z3418⟩⟩,⟨⟨Z935,Z4849,Z935,Z935⟩,⟨Z1917,Z5442,Z1917,Z1917⟩,⟨Z2855,(R (R Z6652 u40 40) u104 104),Z2855,Z2855⟩,⟨Z3632,(R Z7684 u92 92),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R Z7723 u108 108),(R u65 Z23 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4909 u78 78),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1955,Z5487,Z1955,Z1955⟩,⟨(R u113 Z2943 113),(R Z6729 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3874,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1307,Z5007,Z1307,Z1307⟩,⟨(R Z2238 u108 108),Z5621,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),Z6945,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z506 u78 78),Z4377,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1510,(R Z5118 u78 78),Z1510,Z1510⟩,⟨(R Z2479 u40 40),Z5859,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3274 63),(R (R Z7130 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4758 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1798,(R Z5352 u86 86),Z1798,Z1798⟩,⟨Z2750,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2750,Z2750⟩,⟨Z3501,(R Z7574 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R (R Z7750 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R Z1154 u24 24),(R Z4943 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1993,Z5529,Z1993,Z1993⟩,⟨(R u106 Z3008 106),(R (R Z6806 u68 68) u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4016,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,Z5028,Z1356,Z1356⟩,⟨Z2314,Z5708,Z2314,Z2314⟩,⟨Z3211,(R (R Z6985 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z556 79),Z4541,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1549 u78 78),(R Z5151 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u113 Z2528 113),(R Z6026 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z753 79),Z4799,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1828,(R Z5379 u86 86),Z1828,Z1828⟩,⟨Z2782,(R (R Z6542 u40 40) u104 104),Z2782,Z2782⟩,⟨Z3543,(R Z7637 u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3773,(R Z7795 u116 116),(R Z164 u20 20)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4965,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2107 u42 42),Z5550,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3068 u124 124),(R Z6854 u68 68),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4108,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1410 60),(R (R Z5078 u78 78) u86 86),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2362,Z5751,Z2362,Z2362⟩,⟨Z3229,(R (R Z7009 u40 40) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4612,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R Z1630 u24 24),(R Z5186 u78 78),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2573 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3378,(R (R Z7390 u83 83) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z790 79),Z4821,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1886,Z5418,Z1886,Z1886⟩,⟨(R u63 Z2820 63),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3593,(R Z7665 u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3832,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u65 Z239 65)⟩,⟨Z1274,Z4983,Z1274,Z1274⟩,⟨(R u106 Z2180 106),Z5578,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3124,(R (R Z6894 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z460,(R Z4275 u86 86),Z460,Z460⟩,⟨Z1491,(R Z5098 u78 78),Z1491,Z1491⟩,⟨(R Z2398 u78 78),Z5783,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u127 Z3257 127),Z7036,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4739,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1736 u42 42),(R Z5328 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2670 u20 20),(R Z6402 u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3437,Z7443,Z3437,Z3437⟩⟩,⟨⟨Z1023,Z4858,Z1023,Z1023⟩,⟨Z1922,Z5454,Z1922,Z1922⟩,⟨(R Z2880 u40 40),(R Z6686 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3639,(R (R Z7690 u40 40) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3688,(R Z7727 u116 116),(R u65 Z30 65)⟩,⟨Z1085,(R Z4913 u78 78),Z1085,Z1085⟩,⟨Z1960,Z5503,Z1960,Z1960⟩,⟨(R u113 Z2953 113),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3878,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1320,Z5012,Z1320,Z1320⟩,⟨Z2249,Z5660,Z2249,Z2249⟩,⟨Z3194,Z6969,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),Z4388,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1514,(R Z5128 u78 78),Z1514,Z1514⟩,⟨(R Z2504 u104 104),(R Z5954 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3298 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4767 u78 78),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1809,(R Z5360 u86 86),Z1809,Z1809⟩,⟨Z2761,(R (R Z6476 u92 92) u108 108),Z2761,Z2761⟩,⟨Z3519,(R Z7585 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R Z7754 u108 108),(R u1 Z90 1)⟩,⟨Z1171,(R Z4948 u86 86),Z1171,Z1171⟩,⟨Z2015,Z5534,Z2015,Z2015⟩,⟨Z3018,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),(R Z4052 u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5046,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2330,Z5713,Z2330,Z2330⟩,⟨Z3216,(R Z6989 u116 116),Z3216,Z3216⟩⟩,⟨⟨Z569,Z4572,Z569,Z569⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5156 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),Z6062,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3333,(R Z7347 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z758,Z4804,Z758,Z758⟩,⟨Z1838,(R Z5386 u86 86),Z1838,Z1838⟩,⟨Z2796,Z6548,Z2796,Z2796⟩,⟨Z3559,(R Z7641 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3799,(R (R Z7801 u40 40) u104 104),(R u1 Z200 1)⟩,⟨Z1242,Z4969,Z1242,Z1242⟩,⟨(R u106 Z2113 106),Z5556,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u60 Z3083 60),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u60 Z3083 60),(R u60 Z3083 60)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4125 u78 78) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1452,(R (R Z5083 u78 78) u86 86),Z1452,Z1452⟩,⟨(R Z2369 u42 42),Z5758,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3238 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4676,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1655 u92 92),(R Z5313 u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R (R Z6265 u40 40) u83 83) u104 104),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3395,(R Z7411 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z794 79),Z4827,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1896,Z5423,Z1896,Z1896⟩,⟨(R u127 Z2837 127),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3613,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z250,Z3847,(R (R Z7847 u108 108) u116 116),Z250⟩,⟨(R Z1285 u81 81),Z4990,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R u106 Z2184 106) u108 108),Z5585,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3128 63),(R Z6919 u83 83),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4283 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1497,(R Z5103 u78 78),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5792,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R (R Z7075 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,Z4743,Z689,Z689⟩,⟨Z1751,(R Z5332 u86 86),Z1751,Z1751⟩,⟨(R u49 Z2707 49),Z6412,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3452,(R Z7450 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z1038,Z4863,Z1038,Z1038⟩,⟨Z1930,Z5461,Z1930,Z1930⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6713 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3647,Z7695,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R Z7707 u108 108),(R u1 Z5 1)⟩,⟨Z1049,Z4890,Z1049,Z1049⟩,⟨Z1941,Z5469,Z1941,Z1941⟩,⟨(R u49 Z2920 49),(R Z6721 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z263,Z3859,Z263,Z263⟩,⟨Z1292,Z4997,Z1292,Z1292⟩,⟨Z2189,Z5604,Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R (R Z6929 u83 83) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z488,(R Z4303 u86 86),Z488,Z488⟩,⟨Z1503,(R Z5109 u78 78),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5810,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7114 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z694,Z4750,Z694,Z694⟩,⟨Z1765,(R Z5339 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2731 113),(R Z6450 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R (R Z7734 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R Z1100 u24 24),(R Z4920 u78 78),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z1971 u104 104),Z5517,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2965,(R (R Z6781 u68 68) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u82 Z1331 82),Z5018,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2260,Z5671,Z2260,Z2260⟩,⟨Z3199,(R (R Z6977 u92 92) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z539 79),Z4456,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1519,(R Z5138 u78 78),Z1519,Z1519⟩,⟨(R u49 Z2515 49),(R (R Z5984 u68 68) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R (R Z7164 u108 108) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),(R Z4788 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1815,(R Z5368 u86 86),Z1815,Z1815⟩,⟨Z2769,Z6494,Z2769,Z2769⟩,⟨Z3528,(R (R Z7614 u40 40) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R Z7767 u116 116),(R u65 Z129 65)⟩,⟨(R u88 Z1216 88),Z4954,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2028 u104 104),Z5541,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3036 63),(R Z6835 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4076,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1397,Z5053,Z1397,Z1397⟩,⟨Z2348,Z5722,Z2348,Z2348⟩,⟨Z3222,Z6995,Z3222,Z3222⟩⟩,⟨⟨Z587,Z4585,Z587,Z587⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5162 u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z6076 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3353,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z763 15),Z4813,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5405 u86 86),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R Z2804 u86 86),(R (R Z6576 u40 40) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3575,(R Z7648 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3823,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u65 Z225 65)⟩,⟨Z1260,Z4975,Z1260,Z1260⟩,⟨(R u106 Z2167 106),Z5563,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u60 Z3090 60),(R (R Z6878 u68 68) u116 116),(R u60 Z3090 60),(R u60 Z3090 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4168 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1468,(R Z5089 u78 78),Z1468,Z1468⟩,⟨(R u106 Z2379 106),Z5767,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3250 127),(R Z7027 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4708,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5319 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6310,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3413,(R (R Z7431 u92 92) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u84 (R u82 Z905 82) 84),Z4839,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1905,Z5430,Z1905,Z1905⟩,⟨(R u127 Z2849 127),(R (R Z6648 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3618,(R (R Z7680 u92 92) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R (R (R Z7715 u40 40) u104 104) u116 116),(R u65 Z19 65)⟩,⟨Z1069,(R Z4906 u78 78),Z1069,Z1069⟩,⟨(R Z1947 u40 40),Z5477,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2932 49),(R (R Z6726 u68 68) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z277,Z3864,Z277,Z277⟩,⟨Z1300,Z5002,Z1300,Z1300⟩,⟨Z2235,Z5614,Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R (R Z6939 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4356,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1507,(R Z5114 u78 78),Z1507,Z1507⟩,⟨(R Z2476 u40 40),Z5853,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 (R u60 Z3271 60) 63),(R (R Z7121 u40 40) u104 104),(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4755 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1789,(R Z5348 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2739 113),(R Z6464 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3467,Z7488,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3725,(R Z7743 u108 108),(R u1 Z44 1)⟩,⟨Z1145,(R Z4940 u86 86),Z1145,Z1145⟩,⟨Z1975,Z5524,Z1975,Z1975⟩,⟨(R u106 Z2997 106),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z328 79),Z3995,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,Z5024,Z1341,Z1341⟩,⟨Z2300,Z5702,Z2300,Z2300⟩,⟨Z3208,(R Z6981 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),Z4492,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1533,(R Z5147 u78 78),Z1533,Z1533⟩,⟨(R u113 Z2525 113),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3322,(R Z7321 u83 83),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z750 79),(R Z4795 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1822,(R Z5373 u86 86),Z1822,Z1822⟩,⟨Z2776,(R Z6522 u116 116),Z2776,Z2776⟩,⟨Z3538,(R Z7633 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z154,Z3767,(R Z7789 u108 108),Z154⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4961,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2099,Z5546,Z2099,Z2099⟩,⟨(R u127 Z3061 127),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4092,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u60 Z1404 60),(R (R Z5075 u78 78) u86 86),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2356,Z5744,Z2356,Z2356⟩,⟨Z3226,Z7001,Z3226,Z3226⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4600,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R Z1627 u24 24),(R Z5178 u78 78),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),Z6128,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z767 15),Z4817,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R Z5412 u86 86),Z1871,Z1871⟩,⟨(R u63 Z2811 63),Z6622,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3585,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3829,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u65 Z233 65)⟩,⟨Z1267,Z4980,Z1267,Z1267⟩,⟨(R u106 Z2171 106),Z5574,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3094 60),Z6888,(R u60 Z3094 60),(R u60 Z3094 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4257 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,(R Z5093 u78 78),Z1479,Z1479⟩,⟨(R u106 Z2386 106),Z5779,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3254 127),Z7032,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4736,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,(R Z5324 u86 86),Z1712,Z1712⟩,⟨(R u60 Z2652 60),Z6328,(R u60 Z2652 60),(R u60 Z2652 60)⟩,⟨Z3420,(R (R Z7437 u40 40) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R Z938 u20 20),Z4850,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1918,Z5450,Z1918,Z1918⟩,⟨Z2859,(R Z6656 u108 108),Z2859,Z2859⟩,⟨Z3633,(R (R Z7685 u92 92) u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R (R Z7724 u108 108) u116 116),(R u65 Z24 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z4910 u78 78),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1956,Z5498,Z1956,Z1956⟩,⟨(R u113 Z2946 113),(R Z6730 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3875,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1310 u18 18),Z5008,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2240 u108 108),Z5653,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,Z6960,Z3177,Z3177⟩⟩,⟨⟨Z512,Z4379,Z512,Z512⟩,⟨Z1511,(R Z5123 u78 78),Z1511,Z1511⟩,⟨(R (R Z2501 u104 104) u108 108),Z5863,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3292 127),(R Z7134 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4759 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1799,(R Z5353 u86 86),Z1799,Z1799⟩,⟨Z2753,(R Z6470 u92 92),Z2753,Z2753⟩,⟨Z3503,(R (R Z7575 u92 92) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3739,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1155,(R Z4944 u86 86),Z1155,Z1155⟩,⟨(R Z1998 u40 40),Z5531,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3009,(R (R Z6815 u68 68) u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z341 79),Z4028,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,Z5033,Z1364,Z1364⟩,⟨Z2318,Z5709,Z2318,Z2318⟩,⟨Z3212,Z6986,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z557 79),Z4543,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5152 u78 78),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u113 Z2530 113),(R Z6028 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R (R Z7342 u83 83) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z754 79),Z4800,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1832,(R Z5381 u86 86),Z1832,Z1832⟩,⟨Z2787,(R (R Z6543 u40 40) u104 104),Z2787,Z2787⟩,⟨Z3553,(R (R Z7638 u92 92) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3774,(R (R (R Z7798 u40 40) u104 104) u108 108),(R Z165 u20 20)⟩,⟨Z1235,Z4966,Z1235,Z1235⟩,⟨(R Z2108 u42 42),Z5553,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u60 Z3074 60),(R Z6855 u68 68),(R u60 Z3074 60),(R u60 Z3074 60)⟩⟩,⟨⟨(R u1 Z411 1),Z4109,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u60 Z1413 60),(R (R Z5079 u78 78) u86 86),(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨Z2363,Z5753,Z2363,Z2363⟩,⟨(R u63 Z3232 63),Z7010,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4620,(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R Z1631 u24 24),(R Z5187 u78 78),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6144 u40 40) u104 104),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3380,(R Z7394 u83 83),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z791 79),Z4822,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1891,Z5420,Z1891,Z1891⟩,⟨(R u63 Z2824 63),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3594,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z244,Z3837,(R (R Z7832 u40 40) u104 104),Z244⟩,⟨Z1280,Z4986,Z1280,Z1280⟩,⟨(R u106 Z2181 106),Z5580,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3125 63),(R Z6896 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z470,(R Z4276 u86 86),Z470,Z470⟩,⟨Z1494,(R Z5099 u78 78),Z1494,Z1494⟩,⟨Z2401,Z5785,Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z676,Z4740,Z676,Z676⟩,⟨(R Z1737 u42 42),(R Z5329 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2700,(R Z6404 u92 92),Z2700,Z2700⟩,⟨Z3439,Z7444,Z3439,Z3439⟩⟩,⟨⟨Z1025,Z4859,Z1025,Z1025⟩,⟨Z1923,Z5455,Z1923,Z1923⟩,⟨(R Z2881 u24 24),(R Z6688 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3641,Z7691,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3697,(R Z7730 u116 116),(R u65 Z32 65)⟩,⟨Z1086,(R Z4915 u78 78),Z1086,Z1086⟩,⟨Z1967,Z5505,Z1967,Z1967⟩,⟨(R u113 Z2955 113),(R Z6744 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨Z1321,Z5013,Z1321,Z1321⟩,⟨(R u60 Z2250 60),Z5662,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3195,(R Z6971 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),Z4400,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1515,(R Z5129 u78 78),Z1515,Z1515⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5960 u68 68),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3299 127),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4784 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1811,(R Z5362 u86 86),Z1811,Z1811⟩,⟨Z2764,(R (R Z6482 u92 92) u116 116),Z2764,Z2764⟩,⟨Z3521,Z7586,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,Z7757,(R u1 Z91 1)⟩,⟨(R Z1181 u83 83),(R Z4949 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2016,Z5536,Z2016,Z2016⟩,⟨(R u63 (R u60 Z3019 60) 63),(R (R Z6828 u68 68) u92 92),(R u63 (R u60 Z3019 60) 63),(R u63 (R u60 Z3019 60) 63)⟩⟩,⟨⟨Z353,(R Z4057 u86 86),Z353,Z353⟩,⟨(R (R Z1389 u83 83) u92 92),Z5047,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2342,Z5714,Z2342,Z2342⟩,⟨Z3217,Z6990,Z3217,Z3217⟩⟩,⟨⟨Z579,Z4576,Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5157 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z6064,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3335,(R (R Z7348 u83 83) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z759 15),Z4807,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1843 u40 40),(R Z5387 u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2800,(R Z6552 u108 108),Z2800,Z2800⟩,⟨Z3563,(R Z7642 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3810,(R (R Z7802 u40 40) u104 104),(R u1 Z201 1)⟩,⟨Z1247,Z4970,Z1247,Z1247⟩,⟨(R u106 Z2115 106),Z5558,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u60 Z3085 60),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u60 Z3085 60),(R u60 Z3085 60)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4127 u78 78) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1456,(R (R Z5084 u78 78) u86 86),Z1456,Z1456⟩,⟨(R Z2370 u42 42),Z5760,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3241 63),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4680,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5314 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,Z7412,Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4828,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,Z5425,Z1897,Z1897⟩,⟨(R u127 Z2840 127),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3614,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z258,Z3848,(R Z7849 u116 116),Z258⟩,⟨(R Z1286 u81 81),Z4991,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5598,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3137 63),(R (R Z6920 u83 83) u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4291 u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1499,(R Z5104 u78 78),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5802,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7077 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z690,Z4745,Z690,Z690⟩,⟨(R u106 Z1753 106),(R Z5334 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2713 49),Z6428,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3454,(R Z7458 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z1039,Z4864,Z1039,Z1039⟩,⟨Z1931,Z5463,Z1931,Z1931⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6715 u68 68) u83 83),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3649,Z7696,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R (R Z7712 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z1063,Z4898,Z1063,Z1063⟩,⟨Z1942,Z5470,Z1942,Z1942⟩,⟨(R u49 Z2921 49),(R Z6722 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z267,Z3860,Z267,Z267⟩,⟨Z1294,Z4998,Z1294,Z1294⟩,⟨Z2191,Z5605,Z2191,Z2191⟩,⟨(R u127 Z3153 127),(R Z6930 u83 83),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4320,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1504,(R Z5110 u78 78),Z1504,Z1504⟩,⟨Z2454,Z5811,Z2454,Z2454⟩,⟨(R u63 Z3268 63),(R (R Z7115 u92 92) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z695,(R (R Z4752 u78 78) u86 86),Z695,Z695⟩,⟨Z1770,(R Z5341 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2732 113),(R Z6452 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3463,(R (R Z7472 u40 40) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,Z7739,(R u1 Z39 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4937 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z1972 u104 104),Z5518,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u60 Z2966 60),(R Z6782 u68 68),(R u60 Z2966 60),(R u60 Z2966 60)⟩⟩,⟨⟨(R u15 Z315 15),Z3885,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u82 Z1332 82),Z5020,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u60 Z2261 60),Z5675,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3200,(R Z6978 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z543 79),Z4460,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1520,(R Z5139 u78 78),Z1520,Z1520⟩,⟨(R u49 Z2518 49),(R Z5986 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,(R Z7165 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z746 79),(R Z4789 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,(R Z5369 u86 86),Z1817,Z1817⟩,⟨Z2771,Z6504,Z2771,Z2771⟩,⟨Z3531,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3763,Z7774,(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 Z1217 88),Z4955,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2029,Z5542,Z2029,Z2029⟩,⟨(R u63 Z3037 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4080,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u60 Z1398 60),Z5055,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2350,Z5724,Z2350,Z2350⟩,⟨Z3223,(R Z6996 u108 108),Z3223,Z3223⟩⟩,⟨⟨Z588,Z4587,Z588,Z588⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5164 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6080,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3355,(R (R Z7359 u83 83) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z764 15),Z4814,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z5408 u86 86),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R Z2805 u86 86),(R (R Z6603 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3578,(R (R Z7649 u92 92) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3826,(R (R (R (R Z7824 u40 40) u104 104) u108 108) u116 116),(R u65 Z226 65)⟩,⟨Z1262,Z4976,Z1262,Z1262⟩,⟨(R u106 Z2168 106),Z5565,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u60 Z3091 60),(R (R Z6881 u68 68) u116 116),(R u60 Z3091 60),(R u60 Z3091 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4176 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,(R Z5090 u78 78),Z1470,Z1470⟩,⟨(R u106 Z2380 106),Z5775,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3251 127),(R (R Z7028 u108 108) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4720,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5321 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6312,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3415,(R Z7432 u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),Z4845,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1906,Z5439,Z1906,Z1906⟩,⟨(R u127 Z2850 127),(R (R Z6650 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3619,(R (R Z7682 u92 92) u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R (R Z7716 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4907 u78 78),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z1948 u40 40),Z5480,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2935,(R Z6727 u68 68),Z2935,Z2935⟩⟩,⟨⟨Z286,Z3866,Z286,Z286⟩,⟨Z1301,Z5003,Z1301,Z1301⟩,⟨(R Z2236 u108 108),Z5616,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6941 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4357,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1508,(R Z5116 u78 78),Z1508,Z1508⟩,⟨Z2477,Z5856,Z2477,Z2477⟩,⟨(R u63 Z3272 63),Z7122,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4756 u78 78),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1796,(R Z5349 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2744 113),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3498,(R Z7567 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,(R Z7745 u116 116),(R u65 Z66 65)⟩,⟨(R Z1151 u24 24),(R Z4941 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1976 u104 104),Z5527,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2998,(R (R Z6788 u68 68) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z331 79),Z4000,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,Z5025,Z1343,Z1343⟩,⟨Z2301,Z5704,Z2301,Z2301⟩,⟨Z3209,Z6982,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),Z4500,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1539,(R Z5148 u78 78),Z1539,Z1539⟩,⟨(R u113 Z2526 113),(R (R Z6012 u68 68) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3323,(R (R Z7332 u83 83) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z751 79),(R Z4796 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1826,(R Z5376 u86 86),Z1826,Z1826⟩,⟨Z2778,Z6526,Z2778,Z2778⟩,⟨Z3540,(R Z7635 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z159,Z3769,(R Z7790 u108 108),Z159⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4962,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2102,Z5547,Z2102,Z2102⟩,⟨(R u127 Z3062 127),(R Z6846 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4100,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1406,(R (R Z5076 u78 78) u86 86),Z1406,Z1406⟩,⟨Z2357,Z5747,Z2357,Z2357⟩,⟨Z3227,(R Z7006 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4604,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1628 u24 24),(R Z5179 u78 78),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),Z6132,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z768 15),Z4818,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1873,(R Z5414 u86 86),Z1873,Z1873⟩,⟨(R u63 Z2814 63),(R (R Z6631 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3589,(R Z7663 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3830,(R (R Z7828 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1268,Z4981,Z1268,Z1268⟩,⟨(R u106 Z2172 106),Z5576,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 Z3095 60),(R Z6889 u92 92),(R u60 Z3095 60),(R u60 Z3095 60)⟩⟩,⟨⟨Z455,(R Z4259 u86 86),Z455,Z455⟩,⟨Z1481,(R Z5096 u78 78),Z1481,Z1481⟩,⟨Z2388,Z5780,Z2388,Z2388⟩,⟨(R u127 Z3255 127),(R Z7034 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4737,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1734 u42 42),(R Z5326 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u60 Z2658 60),(R Z6338 u116 116),(R u60 Z2658 60),(R u60 Z2658 60)⟩,⟨Z3434,(R Z7439 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R Z940 u20 20),Z4855,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1919,Z5451,Z1919,Z1919⟩,⟨Z2860,(R Z6662 u116 116),Z2860,Z2860⟩,⟨Z3635,(R Z7687 u92 92),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R Z7725 u108 108),(R u65 Z27 65)⟩,⟨(R Z1075 u81 81),(R Z4911 u78 78),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1957,Z5499,Z1957,Z1957⟩,⟨(R u113 Z2947 113),(R Z6733 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3876,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1314 u18 18),Z5009,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2241,Z5654,Z2241,Z2241⟩,⟨Z3182,(R (R Z6964 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z513 15),Z4381,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1512,(R Z5124 u78 78),Z1512,Z1512⟩,⟨(R (R Z2502 u104 104) u108 108),Z5865,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3293 127),(R (R Z7145 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4764 u78 78),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1800,(R Z5354 u86 86),Z1800,Z1800⟩,⟨Z2755,(R Z6472 u92 92),Z2755,Z2755⟩,⟨Z3505,(R (R Z7581 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3742,(R (R Z7752 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u88 Z1159 88),(R Z4946 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2001 u40 40),Z5532,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3010 106),(R (R Z6818 u68 68) u92 92),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4049 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,Z5043,Z1366,Z1366⟩,⟨Z2319,Z5711,Z2319,Z2319⟩,⟨Z3214,(R Z6987 u108 108),Z3214,Z3214⟩⟩,⟨⟨Z565,Z4556,Z565,Z565⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5153 u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u113 Z2531 113),Z6052,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R Z7343 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z755 79),Z4801,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1833,(R Z5384 u86 86),Z1833,Z1833⟩,⟨Z2790,(R (R Z6544 u40 40) u104 104),Z2790,Z2790⟩,⟨Z3555,(R Z7639 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z194,Z3793,(R (R Z7799 u40 40) u104 104),Z194⟩,⟨Z1236,Z4967,Z1236,Z1236⟩,⟨(R u106 Z2110 106),Z5554,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u60 Z3079 60),(R (R (R (R Z6864 u40 40) u68 68) u104 104) u108 108),(R u60 Z3079 60),(R u60 Z3079 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4111,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1415 u20 20),(R (R Z5080 u78 78) u86 86),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2364,Z5756,Z2364,Z2364⟩,⟨(R u63 Z3234 63),(R Z7011 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z4628,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u88 Z1646 88),(R Z5189 u78 78),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2575 113),(R Z6152 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,(R (R Z7396 u83 83) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z792 79),Z4823,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1892,Z5421,Z1892,Z1892⟩,⟨(R u63 Z2826 63),(R (R Z6639 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3595,(R (R (R (R Z7668 u40 40) u92 92) u104 104) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z247,Z3842,(R Z7836 u108 108),Z247⟩,⟨(R Z1282 u81 81),Z4987,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u106 Z2182 106),Z5581,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3126 63),(R Z6898 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z471,(R Z4277 u86 86),Z471,Z471⟩,⟨Z1495,(R Z5101 u78 78),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5787,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7066 u83 83),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z680,Z4741,Z680,Z680⟩,⟨(R u106 Z1749 106),(R Z5330 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2705 49),Z6408,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3445,(R (R Z7446 u40 40) u104 104),Z3445,Z3445⟩⟩,⟨⟨Z1026,Z4860,Z1026,Z1026⟩,⟨Z1924,Z5456,Z1924,Z1924⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6702 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3642,(R Z7692 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3699,(R Z7731 u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨Z1096,(R Z4916 u78 78),Z1096,Z1096⟩,⟨Z1968,Z5507,Z1968,Z1968⟩,⟨(R u113 Z2956 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3880,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u82 Z1322 82),Z5015,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2251,Z5667,Z2251,Z2251⟩,⟨Z3196,(R Z6972 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z524 15),Z4428,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1516,(R Z5134 u78 78),Z1516,Z1516⟩,⟨(R u49 Z2509 49),(R Z5970 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3300 127),(R (R Z7156 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4785 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1812,(R Z5363 u86 86),Z1812,Z1812⟩,⟨Z2766,(R Z6486 u92 92),Z2766,Z2766⟩,⟨Z3524,(R (R Z7590 u40 40) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R (R Z7760 u108 108) u116 116),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4951 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2024 u104 104),Z5537,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 (R u60 Z3024 60) 63),(R Z6829 u68 68),(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨Z354,(R Z4059 u86 86),Z354,Z354⟩,⟨(R Z1390 u92 92),Z5048,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2344,Z5716,Z2344,Z2344⟩,⟨Z3218,Z6991,Z3218,Z3218⟩⟩,⟨⟨Z580,Z4577,Z580,Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5159 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z6072,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3341,(R Z7349 u83 83),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z760 15),Z4809,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1844 u40 40),(R Z5389 u86 86),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2801 u86 86),(R Z6558 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3564,(R Z7644 u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3813,Z7806,(R u1 Z211 1)⟩,⟨Z1254,Z4971,Z1254,Z1254⟩,⟨(R u106 Z2119 106),Z5560,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u60 Z3086 60),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨Z429,(R Z4140 u78 78),Z429,Z429⟩,⟨Z1464,(R (R Z5085 u78 78) u86 86),Z1464,Z1464⟩,⟨(R u106 Z2375 106),Z5762,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3247 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4684,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5315 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R Z7423 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4834,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1899,Z5426,Z1899,Z1899⟩,⟨(R u127 Z2841 127),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3615,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z260,Z3849,(R Z7850 u116 116),Z260⟩,⟨(R Z1287 u81 81),Z4992,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5599,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3139 63),(R Z6921 u83 83),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4292 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1500,(R Z5105 u78 78),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5803,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,(R (R Z7100 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z691,Z4746,Z691,Z691⟩,⟨(R u106 Z1755 106),(R Z5335 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2718 49),(R Z6432 u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3455,(R (R Z7461 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z1044,Z4865,Z1044,Z1044⟩,⟨Z1932,Z5465,Z1932,Z1932⟩,⟨(R u88 Z2889 88),(R Z6718 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3651,Z7697,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29658 ok29658)
