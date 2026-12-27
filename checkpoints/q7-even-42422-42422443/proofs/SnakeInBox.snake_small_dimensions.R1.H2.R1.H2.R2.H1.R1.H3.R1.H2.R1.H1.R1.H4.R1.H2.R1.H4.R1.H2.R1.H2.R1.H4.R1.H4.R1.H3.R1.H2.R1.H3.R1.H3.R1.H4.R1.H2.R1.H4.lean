import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s33387 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 6789068428839538032652) (lf 57349)) (node (lf 1400995) (lf 927825091356721168) (lf 7969903274725300846660) (lf 1400995)) (node (lf 761925) (lf 900819986669961270) (lf 761925) (lf 761925)) (node (lf 16712016073) (lf 1044940126843371540) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403029131) (lf 3408255) (lf 8560262104693537964044) (lf 10403029131)) (node (lf 1515699) (lf 1008919572671741968) (lf 1515699) (lf 1515699)) (node (lf 12544200349672429617172) (lf 138546787287104) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712130791) (lf 846774592856358962) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175955) (lf 927831143905607708) (lf 990889780730806308) (lf 3691175955)) (node (lf 9224227824150620029082) (lf 1008889885857677336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 1135024762163740756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050813) (lf 1004418178912763974) (lf 17249050813) (lf 17249050813))) (node (node (lf 85837127663781805736280076) (lf 10939662400) (lf 7305757427780161077298) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 8043681221830785957916) (lf 127008023109831) (lf 127008023109831)) (node (lf 843877) (lf 118753631862792) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 945837291111350280) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3408215) (lf 972854491231846412) (lf 1204363)) (node (lf 1908903) (lf 1008892084880637968) (lf 8117513257211776352326) (lf 1908903)) (node (lf 1071978770998051014) (lf 1008906379606097974) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224444023324234301610) (lf 122608700391460) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 85771370446980) (lf 100066497314832) (lf 8117315071340380995604) (lf 85771370446980)) (node (lf 65424633159703) (lf 1117012562409111568) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 8043708267617806041160) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543862660726840) (lf 1004411580903374904) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 18143619751945) (lf 107214866432046) (lf 1062952873400696868) (lf 18143619751945)) (node (lf 16980091067) (lf 927825093638864920) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057755) (lf 9298167937122211463254) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 1044957722653294666) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615890572) (lf 113262784577614) (lf 7305793459875714990136) (lf 8117414157133615890572)) (node (lf 57730333745223) (lf 8265105201110486532124) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892515) (lf 860280996711710732) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 1062940778772611080) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 7231952416195958210572) (lf 4630814725)) (node (lf 1941675) (lf 900819985864507408) (lf 8707908156658962727000) (lf 1941675)) (node (lf 598033) (lf 1008908577555513402) (lf 598033) (lf 598033)) (node (lf 70926084186217) (lf 860285396503117862) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3422773267) (lf 123158389325840) (lf 7453367392674450538516) (lf 3422773267)) (node (lf 66524816023607) (lf 702645112269930520) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769429) (lf 981894677446475848) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056315) (lf 945860937725395004) (lf 2056315) (lf 2056315))) (node (node (lf 972865490711134356) (lf 963870386754863158) (lf 990910671452045348) (lf 972865490711134356)) (node (lf 11806492703664705601568) (lf 9150566928849641881624) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68725718556701) (lf 105014769737770) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 990910678095855704) (lf 2105473) (lf 2105473))) (node (node (lf 1826977) (lf 138551552344148) (lf 8117540271112959230008) (lf 1826977)) (node (lf 128107668906181) (lf 102258876825646) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 972854491702034444) (lf 15638241477) (lf 15638241477)) (node (lf 3260715) (lf 882808885621522440) (lf 3260715) (lf 3260715)))) (node (node (node (lf 891803995751956615) (lf 3408249) (lf 7969876222341210996748) (lf 891803995751956615)) (node (lf 63225878470707) (lf 117653516058640) (lf 63225878470707) (lf 63225878470707)) (node (lf 1089990970954113218) (lf 1008916274136809536) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 1004423674323501094) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980732527781374738436) (lf 927848735823216664) (lf 8117540251321749930004) (lf 83418980732527781374738436)) (node (lf 16711622809) (lf 7896026202248525037592) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 8265105228598277226574) (lf 136904298930377) (lf 136904298930377)) (node (lf 2072701) (lf 1004418178778546244) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 963872585778118714) (lf 8117414160427787976742) (lf 12550627475)) (node (lf 125357748953282) (lf 837755296893321244) (lf 125357748953282) (lf 125357748953282)) (node (lf 778319) (lf 105014500835336) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 1062977070374420584) (lf 3187075) (lf 3187075))) (node (node (lf 2214797329) (lf 1135026963804553306) (lf 8707755018878469062716) (lf 2214797329)) (node (lf 129207314768011) (lf 119854284357678) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911015) (lf 1004403881905946644) (lf 16040911015) (lf 16040911015)) (node (lf 3309881) (lf 972886377069330440) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 7969660049559096819724) (lf 155655)) (node (lf 1315106069256880132) (lf 1008889885857349648) (lf 7969939303522319876164) (lf 1315106069256880132)) (node (lf 761869) (lf 900819988549009462) (lf 761869) (lf 761869)) (node (lf 7315742763) (lf 1062930883168428052) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3539327) (lf 8707908114877520871436) (lf 13624270987)) (node (lf 12685090965) (lf 117653516222480) (lf 12685090965) (lf 12685090965)) (node (lf 65426781003847) (lf 1117010363385823296) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 891817741525762098) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 963859940924637212) (lf 891813885987192868) (lf 10268893319)) (node (lf 35738222026781) (lf 7600959361861928157208) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139083) (lf 1135026961187029076) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980353213) (lf 1004423676470984774) (lf 16980353213) (lf 16980353213))) (node (node (lf 121506572230805) (lf 927851487487967304) (lf 8707709977384637136946) (lf 121506572230805)) (node (lf 7896134315035445444742) (lf 9298059818845317169180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 942183) (lf 127556167467016) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 91262015537160) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3178841) (lf 7231871351402665394188) (lf 1597587)) (node (lf 32438747488267) (lf 100059182383120) (lf 8707908146763358076998) (lf 32438747488267)) (node (lf 8781650092016033906830) (lf 927843783054721082) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408036) (lf 122609103093796) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301739535) (lf 10939269136) (lf 6936804515414115024916) (lf 5301739535)) (node (lf 135802102669463) (lf 136347495825424) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 963880277192114248) (lf 1777753) (lf 1777753)) (node (lf 16712130777) (lf 972878680957845560) (lf 16712130777) (lf 16712130777))) (node (node (lf 31338296188937) (lf 119859854393390) (lf 972885277557686308) (lf 31338296188937)) (node (lf 16980091037) (lf 981868287690965016) (lf 16980091037) (lf 16980091037)) (node (lf 51133398294557) (lf 1008926170815397978) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105567) (lf 972892981051457618) (lf 2105567) (lf 2105567))) (node (node (lf 221207) (lf 1008919579315667022) (lf 8117450199120411656248) (lf 221207)) (node (lf 7047028805) (lf 8265123215508996046876) (lf 7047028805) (lf 7047028805)) (node (lf 1990851) (lf 1004403881369075724) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 846774590507466760) (lf 3195173) (lf 3195173)))) (node (node (node (lf 107762072780933) (lf 3178857) (lf 7969822179145682452492) (lf 107762072780933)) (node (lf 1941645) (lf 100063074762768) (lf 1941645) (lf 1941645)) (node (lf 7584096329) (lf 8043744288718243676218) (lf 7584096329) (lf 7584096329)) (node (lf 1990771) (lf 860290894061338662) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 136352529055760) (lf 8560172037099036901396) (lf 12013707411)) (node (lf 1405189058732695606) (lf 83567179055128) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 66526426865689) (lf 9150593976835685220424) (lf 66526426865689) (lf 66526426865689)) (node (lf 8255266875) (lf 1044940129527726140) (lf 8255266875) (lf 8255266875))) (node (node (lf 972878685320454292) (lf 1008913531129298998) (lf 1062970465587003428) (lf 972878685320454292)) (node (lf 614467) (lf 1116976278525575192) (lf 614467) (lf 614467)) (node (lf 139103053766813) (lf 107764958093380) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 1044957723592818776) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826971) (lf 1008923977362178134) (lf 8707908139066776682552) (lf 1826971)) (node (lf 1044953874296258756) (lf 5637668910) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1892455) (lf 1004423672578670604) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 972880879511109640) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 8117459182130410602508) (lf 79791760533807327459983364)) (node (lf 11289920815357025861650) (lf 136347495432208) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8929206034056095482002) (lf 113255335444544) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582629) (lf 860290894329774122) (lf 16980582629) (lf 16980582629))) (node (node (lf 10182981046451145187332) (lf 1008895936929988632) (lf 8707908119275567382548) (lf 10182981046451145187332)) (node (lf 67624059232307) (lf 837753097870065688) (lf 67624059232307) (lf 67624059232307)) (node (lf 1117015867454570696) (lf 981897975981359182) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14020102025499227553884) (lf 990899682979577924) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14698373275) (lf 1008908582051905594) (lf 8560172046994641551398) (lf 14698373275)) (node (lf 125357547602052) (lf 837755300114546716) (lf 125357547602052) (lf 125357547602052)) (node (lf 1827023) (lf 122607894986760) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 801717702841434120) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 1117015865977405536) (lf 8117513251714218213436) (lf 6509830161)) (node (lf 1053962173196812426) (lf 138546787516462) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9076870068535266164902) (lf 882786897200971796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178813) (lf 1044946171204288520) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 747674506507878412) (lf 1138821)) (node (lf 30239724199943) (lf 85764994203664) (lf 8117540277710028996676) (lf 30239724199943)) (node (lf 7315431437) (lf 9150512902146787754038) (lf 7315431437) (lf 7315431437)) (node (lf 16846266603) (lf 105015306240036) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 10939662403) (lf 882786895388770324) (lf 7453250302387237781643)) (node (lf 103366442500244) (lf 136347495596048) (lf 103366442500244) (lf 103366442500244)) (node (lf 103367511432038389123694614) (lf 123152819290176) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9150697582724241866934) (lf 972882534818578482) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 1008895937198424092) (lf 1044936275599491108) (lf 14429642899)) (node (lf 1423172670715281436) (lf 8265042148516679974936) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 9224371956933029675210) (lf 136347495825492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 1062958370959122502) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682637) (lf 981894683016511560) (lf 8117477217419641045042) (lf 121506840682637)) (node (lf 1646665) (lf 8265069172313467502620) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 129757338238984) (lf 1892581) (lf 1892581)) (node (lf 3277083) (lf 108856349065224) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 7231889365801174908940) (lf 1409359877)) (node (lf 10994736881380318601250) (lf 5637521424) (lf 8707836091368343273546) (lf 10994736881380318601250)) (node (lf 647185) (lf 102262098100282) (lf 647185) (lf 647185)) (node (lf 1957999) (lf 122610042732580) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 113260637044752) (lf 7969822183543728963604) (lf 13892706443)) (node (lf 135801968320663) (lf 6715317487938654404632) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 1117002666804412488) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018073) (lf 1044936275599810616) (lf 17249018073) (lf 17249018073))) (node (node (lf 84628054252200188107210772) (lf 878304194132918326) (lf 1044943972181000228) (lf 84628054252200188107210772)) (node (lf 516155) (lf 1134990677303263256) (lf 516155) (lf 516155)) (node (lf 6510321749) (lf 9298276025712291807322) (lf 6510321749) (lf 6510321749)) (node (lf 2056415) (lf 990907373118521426) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 1135020368882270286) (lf 8560181064089500958776) (lf 188431)) (node (lf 57729259970569) (lf 1116978477548830748) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 1004410478438940684) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 846777889042399240) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3539307) (lf 7231970430594467725324) (lf 2617319431)) (node (lf 61026049810447) (lf 102260219002896) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728595) (lf 9298167921729048674362) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 1004411579695415334) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 819744752580083736) (lf 8560181044298291658772) (lf 12013756563)) (node (lf 12416639129) (lf 981868287690653720) (lf 12416639129) (lf 12416639129)) (node (lf 66526426767385) (lf 9298276015816687157320) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980599003) (lf 891820491177246788) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644179) (lf 1116999922186387510) (lf 7231925408891845099558) (lf 3959644179)) (node (lf 1663171) (lf 85766202310684) (lf 1663171) (lf 1663171)) (node (lf 1135030266232520860) (lf 129755190755423) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969249) (lf 1044956072647655516) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564815) (lf 1117010368419266646) (lf 7969876248729490063420) (lf 1564815)) (node (lf 6107553867) (lf 138546787123246) (lf 6107553867) (lf 6107553867)) (node (lf 7047274535) (lf 1062954524816015372) (lf 7047274535) (lf 7047274535)) (node (lf 3195187) (lf 891820483057057800) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9740205143287027277828) (lf 3375485) (lf 7969903243938975268876) (lf 9740205143287027277828)) (node (lf 16308953267) (lf 963880277192015888) (lf 16308953267) (lf 16308953267)) (node (lf 51132995625029) (lf 113257214492736) (lf 51132995625029) (lf 51132995625029)) (node (lf 138555110080740) (lf 909832139498405930) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 86321931657349) (lf 1116982327987077144) (lf 972868784883023908) (lf 86321931657349)) (node (lf 67623924949035) (lf 837753101091291160) (lf 67623924949035) (lf 67623924949035)) (node (lf 9150593986187843141784) (lf 9150593980134220103758) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14020088513050138345532) (lf 1044942872669577284) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 33537319477269) (lf 1116994973108994106) (lf 8707809049979369701414) (lf 33537319477269)) (node (lf 98530627489893313900199942) (lf 85767544635420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345474265) (lf 122608700391432) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211529) (lf 891789696731021320) (lf 3211529) (lf 3211529))) (node (node (lf 15100813465) (lf 138549404860528) (lf 8560280145480326545468) (lf 15100813465)) (node (lf 893003) (lf 900819985864589366) (lf 893003) (lf 893003)) (node (lf 13282160193960349040712) (lf 909832138022010900) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375425) (lf 1062964968028782600) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 882782497342259212) (lf 1138823)) (node (lf 15503646887) (lf 927827290380009488) (lf 8707854102468317904964) (lf 15503646887)) (node (lf 131405532717255) (lf 8043744286519220420662) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 105015977410596) (lf 16040943787) (lf 16040943787))) (node (node (lf 1946296333) (lf 89620666875920) (lf 1044916484390027284) (lf 1946296333)) (node (lf 31339772698647) (lf 117655261069328) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 138546787516480) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 1062972119552196658) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7896026202252887867526) (lf 1116982328255512604) (lf 945859281344233508) (lf 7896026202252887867526)) (node (lf 1548475) (lf 927825091759816728) (lf 1548475) (lf 1548475)) (node (lf 9224371956382669815962) (lf 9150566962934502342742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 1004421477716131914) (lf 1007711) (lf 1007711))) (node (node (lf 8117288054694580748428) (lf 1117002671837872200) (lf 7969840217733447778360) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 1008892084881096732) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876131) (lf 105012755988492) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 127550328438792) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 7231925394598193938444) (lf 2483134469)) (node (lf 15771984011) (lf 7516569616) (lf 8560280157574954451026) (lf 15771984011)) (node (lf 6510206993) (lf 900822187572265018) (lf 6510206993) (lf 6510206993)) (node (lf 7449731119) (lf 129755190755364) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035172900632860393480) (lf 117658683621392) (lf 7969840197942238478356) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 7600761203478323494936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 963880278936961096) (lf 66526426882121) (lf 66526426882121)) (node (lf 16711884985) (lf 882808887433527356) (lf 16711884985) (lf 16711884985))) (node (node (lf 119307280507029) (lf 900827140072210486) (lf 1062960569982205988) (lf 119307280507029)) (node (lf 1564855) (lf 9150548914451132366872) (lf 1564855) (lf 1564855)) (node (lf 6510321693) (lf 105012756471820) (lf 6510321693) (lf 6510321693)) (node (lf 2023615) (lf 1044957723190165586) (lf 2023615) (lf 2023615))) (node (node (lf 1319067) (lf 123158389325908) (lf 8707773031077955321912) (lf 1319067)) (node (lf 57730333745161) (lf 900819985864507438) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 1004413776973873164) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 972878680487821320) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 8560136003903971360780) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 1135009369000722448) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020455122562727954) (lf 927851479636181056) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990835) (lf 1004418176765280294) (lf 1990835) (lf 1990835))) (node (node (lf 1220629) (lf 89620398735384) (lf 7969939277134040809492) (lf 1220629)) (node (lf 136901614297241) (lf 1134990677302951960) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709622509721) (lf 113257214541902) (lf 123709622509721) (lf 123709622509721)) (node (lf 16846250203) (lf 909834883244310596) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 900827140340645946) (lf 8117396146029278461990) (lf 10537361555)) (node (lf 55531042054213) (lf 6863008536317934354460) (lf 55531042054213) (lf 55531042054213)) (node (lf 1826911) (lf 105013292728328) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 1062970465587028060) (lf 17249050849) (lf 17249050849))) (node (node (lf 2214830105) (lf 1008926176385433690) (lf 7748524327043827548220) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 7516880942) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577798375) (lf 122605478903828) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 990899676335603720) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885902347) (lf 3506557) (lf 8117513225325939146764) (lf 2885902347)) (node (lf 133602945163411) (lf 1117002666804314128) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133264076821) (lf 119852807913536) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896983) (lf 1044940128319766570) (lf 7986896983) (lf 7986896983))) (node (node (lf 702645114753925252) (lf 837759151358033948) (lf 1062942977795899428) (lf 702645114753925252)) (node (lf 102816351084699) (lf 927825091357048856) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626206978131) (lf 981902372551442516) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980598973) (lf 1062972120760156228) (lf 16980598973) (lf 16980598973))) (node (node (lf 51131384569869) (lf 117658683621440) (lf 7969822195638356869162) (lf 51131384569869)) (node (lf 127007486189767) (lf 1134992876326354972) (lf 127007486189767) (lf 127007486189767)) (node (lf 1013431976714764448) (lf 122609103093768) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457291) (lf 1062926485121237000) (lf 3457291) (lf 3457291))) (node (node (lf 319523) (lf 819738698689216528) (lf 8117459212916736180292) (lf 319523)) (node (lf 5033730061) (lf 981884780365217846) (lf 5033730061) (lf 5033730061)) (node (lf 16712016103) (lf 972858889748545556) (lf 16712016103) (lf 16712016103)) (node (lf 3506497) (lf 1044956066809085960) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 6936642381429482881036) (lf 90117)) (node (lf 1466531) (lf 83568521052176) (lf 8117477227315245695044) (lf 1466531)) (node (lf 892997) (lf 7896107283534492270646) (lf 892997) (lf 892997)) (node (lf 1117020816129425608) (lf 1044916484390510612) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476770955) (lf 3441023) (lf 8707836057283482812428) (lf 11476770955)) (node (lf 12685041813) (lf 113257214492688) (lf 12685041813) (lf 12685041813)) (node (lf 1761367) (lf 981902372551442496) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 882810542271004722) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691175943) (lf 927848736091652124) (lf 1062947375842476068) (lf 3691175943)) (node (lf 9224227824150619963546) (lf 83570400428056) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357895706) (lf 1008926169741606996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224653533) (lf 972886377539240006) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663780156267462668) (lf 13087146048) (lf 7748479285549995622450) (lf 85837127663780156267462668)) (node (lf 118211393151111) (lf 8265042150715703230492) (lf 118211393151111) (lf 118211393151111)) (node (lf 876645) (lf 122610042732552) (lf 876645) (lf 876645)) (node (lf 3195157) (lf 972858889278226440) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3424599) (lf 990868890009763852) (lf 1335435)) (node (lf 1908921) (lf 85769423388688) (lf 8560262136579375169606) (lf 1908921)) (node (lf 999912930287337614) (lf 9150593966940080570422) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1941613) (lf 108864469516324) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 107214597963792) (lf 8707610881700160389140) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 123152819290128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 8265069196502723313736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445145505848) (lf 1004413779926663224) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31337759285257) (lf 109964249595950) (lf 891820483057057828) (lf 31337759285257)) (node (lf 139100906021021) (lf 9150512885654113337368) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555816989) (lf 1117010363386036310) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 1062960575552520266) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 963883583041880142) (lf 7453367412465659838520) (lf 270363)) (node (lf 48933166964745) (lf 963856089681149980) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990891) (lf 860285394758287372) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 846770192460890120) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 7305739392490930634764) (lf 10000375941)) (node (lf 15906201741) (lf 927841584031383568) (lf 8707908158857985982556) (lf 15906201741)) (node (lf 925793) (lf 102262098264122) (lf 925793) (lf 925793)) (node (lf 7584194665) (lf 1004400584578973734) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570453523) (lf 10939662352) (lf 7748515297854340235284) (lf 5570453523)) (node (lf 66524279136281) (lf 9150287705672744402968) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287332377) (lf 9150566955237920948296) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389615707) (lf 972882535489667132) (lf 8389615707) (lf 8389615707))) (node (node (lf 7969822190145161576596) (lf 963877534855512118) (lf 1044953867785797668) (lf 7969822190145161576596)) (node (lf 11806492703664705568800) (lf 9298140881439586730008) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8389369885) (lf 105015306608690) (lf 8389369885) (lf 8389369885)) (node (lf 8658067577) (lf 990910671653404760) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269911) (lf 981902377450422358) (lf 8560262128882793775160) (lf 1269911)) (node (lf 1044953874296258756) (lf 102260219002926) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941733) (lf 1004421473555382284) (lf 1941733) (lf 1941733)) (node (lf 3359023) (lf 891816085010481160) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271623) (lf 3424633) (lf 8117450174931155845132) (lf 13745036271623)) (node (lf 11289668611578869858322) (lf 119852807749648) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 981902380672499858) (lf 109958679560256) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980582643) (lf 1044940128051331110) (lf 16980582643) (lf 16980582643))) (node (node (lf 10182981046451145187346) (lf 107212584943640) (lf 8707836061681529323540) (lf 10182981046451145187346)) (node (lf 1531963) (lf 8043600154838469885976) (lf 1531963) (lf 1531963)) (node (lf 123709622395033) (lf 963883577471844430) (lf 123709622395033) (lf 123709622395033)) (node (lf 68727732019261) (lf 972885284470063172) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698111123) (lf 963877535123947578) (lf 8707709970787567370278) (lf 14698111123)) (node (lf 109964384813188) (lf 7379535384781250838556) (lf 109964384813188) (lf 109964384813188)) (node (lf 1843423) (lf 122606686879752) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 666609712007053320) (lf 3195139) (lf 3195139))) (node (node (lf 4362346521) (lf 123156241973344) (lf 8117477222917199183932) (lf 4362346521)) (node (lf 1053962173398212802) (lf 1117012562409111598) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577781959) (lf 860290892853379092) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 990900775847247880) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 8117234002149041668108) (lf 155659)) (node (lf 1315106069256880132) (lf 83570400100368) (lf 8117513256112264724548) (lf 1315106069256880132)) (node (lf 892941) (lf 9150485880549023481910) (lf 892941) (lf 892941)) (node (lf 7181262891) (lf 1062972117538930708) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 10939293712) (lf 747678904554389524) (lf 11476885643)) (node (lf 1548473) (lf 119852807913488) (lf 1548473) (lf 1548473)) (node (lf 103366625961301253300994070) (lf 1008926169741606976) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781975) (lf 1004411580500721714) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282175639) (lf 963877533110681628) (lf 945857082320945188) (lf 12282175639)) (node (lf 68723839311931) (lf 900803493995544600) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733373595) (lf 123152819290196) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104127525053) (lf 1044943978019749958) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572230797) (lf 109964249694280) (lf 8117450195821876772914) (lf 121506572230797)) (node (lf 8486430125394151096454) (lf 927827290783072284) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942187) (lf 127550328922120) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 101158828146696) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7969741114352389636108) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 102258474074128) (lf 7969939306820854759498) (lf 58827831894059)) (node (lf 647241) (lf 102260219052090) (lf 647241) (lf 647241)) (node (lf 16980484331) (lf 115461539381284) (lf 16980484331) (lf 16980484331))) (node (node (lf 3154239499) (lf 13086752784) (lf 7231952420594004721684) (lf 3154239499)) (node (lf 100617327796375) (lf 138546787516432) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 981894675970031688) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130745) (lf 1004421476508172344) (lf 16712130745) (lf 16712130745))) (node (node (lf 48932092846089) (lf 123158389325870) (lf 990899676335603748) (lf 48932092846089)) (node (lf 16980091037) (lf 1008889885857841176) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 9150593986731289870426) (lf 8389369947) (lf 8389369947)) (node (lf 2105535) (lf 972892974609006674) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 113262784806990) (lf 8560172056890246201400) (lf 221199)) (node (lf 4899512329) (lf 9298140883638609985564) (lf 4899512329) (lf 4899512329)) (node (lf 1990819) (lf 860290892316508172) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 882803388063301640) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3211625) (lf 8117396131735627300876) (lf 1105927)) (node (lf 129754989936780) (lf 1116992771199516688) (lf 129754989936780) (lf 129754989936780)) (node (lf 6510157841) (lf 8265105217603160948794) (lf 6510157841) (lf 6510157841)) (node (lf 7986896947) (lf 882810541465698342) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161191059) (lf 138549404860432) (lf 8707745989688981749780) (lf 14161191059)) (node (lf 1405189058262908952) (lf 900803493190025240) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 66526963769417) (lf 9298167929425630068808) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255135803) (lf 1044938474623066172) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 100066497790006) (lf 1062977062656868388) (lf 1269787)) (node (lf 680003) (lf 1134990677303492632) (lf 680003) (lf 680003)) (node (lf 139103322218653) (lf 122608834625599) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 1062968272133914712) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237135) (lf 117658683834454) (lf 7305793462074738245692) (lf 1237135)) (node (lf 127557845983430) (lf 123151745286190) (lf 127557845983430) (lf 127557845983430)) (node (lf 7449944167) (lf 1044940126306500620) (lf 7449944167) (lf 7449944167)) (node (lf 3506479) (lf 990895278289027080) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 8560181039900245147660) (lf 9740205138888510980100)) (node (lf 92487031319406406267060242) (lf 138546787123216) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51133264076883) (lf 963883575726948416) (lf 51133264076883) (lf 51133264076883)) (node (lf 2072825) (lf 882810541734133802) (lf 2072825) (lf 2072825))) (node (node (lf 86321931657363) (lf 1008913529116033048) (lf 846767993437601828) (lf 86321931657363)) (node (lf 33539064422427) (lf 7379535382582227583000) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008925627905540248) (lf 9150566958536455831630) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020102025499227553852) (lf 990899676537126980) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 8043618171440365453450) (lf 1008913531397734458) (lf 8707745999584586399782) (lf 8043618171440365453450)) (node (lf 1630279) (lf 9150422815860589019164) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 105015977410568) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 828739301008310280) (lf 3326211) (lf 3326211))) (node (node (lf 6510092321) (lf 1135030264486920288) (lf 8117540273311982485564) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 1135043453861691438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 1004410478975811604) (lf 1908841) (lf 1908841)) (node (lf 3244349) (lf 1062960569982205960) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 801717702841630732) (lf 1204357)) (node (lf 56628540203047) (lf 837755296490422288) (lf 8560262135479863541828) (lf 56628540203047)) (node (lf 7315628045) (lf 1008906378532257846) (lf 7315628045) (lf 7315628045)) (node (lf 15906726091) (lf 122607492284452) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 138549404860483) (lf 945837291111481364) (lf 1155085)) (node (lf 1499191) (lf 138546787287056) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1117015860944044096) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 972875382422962226) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 1008913529384468508) (lf 1062950674377408548) (lf 12282159239)) (node (lf 1423205656265465914) (lf 900803495874592792) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8191345281055680184474) (lf 138546787516500) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 1062972120894373958) (lf 1056863) (lf 1056863))) (node (node (lf 121506572181645) (lf 1008916278633300040) (lf 8707908135768241799218) (lf 121506572181645)) (node (lf 4899528773) (lf 927827292662120476) (lf 4899528773) (lf 4899528773)) (node (lf 1925349) (lf 860268902083624972) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 111055640756232) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 8560054939110678544396) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 117653515911184) (lf 8707854105766852788298) (lf 10994736881380117200906)) (node (lf 7583948873) (lf 1116994970222854202) (lf 7583948873) (lf 7583948873)) (node (lf 7584211023) (lf 120959097602084) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 113262784528400) (lf 8117396136133673811988) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 6862891440528599253016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 1135017065582329928) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018041) (lf 1062950674377728056) (lf 17249018041) (lf 17249018041))) (node (node (lf 84628054252196339615170568) (lf 100066497396790) (lf 1062958370958917668) (lf 84628054252196339615170568)) (node (lf 516151) (lf 8043744270026546003992) (lf 516151) (lf 516151)) (node (lf 68725987057749) (lf 1117015860944175200) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 1004423677276291154) (lf 2056383) (lf 2056383))) (node (node (lf 778263) (lf 117660831105108) (lf 8707755016679445807160) (lf 778263)) (node (lf 7047159881) (lf 1134992876326748188) (lf 7047159881) (lf 7047159881)) (node (lf 7047258181) (lf 891817738975625228) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 882806686598234120) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 7453331359479384997900) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 981886979388424208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618231379) (lf 1116994970223247418) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023667) (lf 909832139229970470) (lf 2023667) (lf 2023667))) (node (node (lf 14161240211) (lf 878301993096364056) (lf 8707754996888236507156) (lf 14161240211)) (node (lf 16711622839) (lf 1008889885857529880) (lf 16711622839) (lf 16711622839)) (node (lf 103971162662587912732344344) (lf 963883575726997582) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980598971) (lf 891820484734795844) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644171) (lf 1135007172595253302) (lf 6936804525309719674918) (lf 3959644171)) (node (lf 1728707) (lf 900805692213280796) (lf 1728707) (lf 1728707)) (node (lf 1135030266232520860) (lf 105012755791880) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 1044956066809110620) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826959) (lf 1135024764781297750) (lf 8117450201319434911804) (lf 1826959)) (node (lf 7181262859) (lf 963880277192015918) (lf 7181262859) (lf 7181262859)) (node (lf 7986798631) (lf 1062926485121916940) (lf 7986798631) (lf 7986798631)) (node (lf 3227955) (lf 909834881834975240) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1138699) (lf 3391869) (lf 8117477196528920117260) (lf 1138699)) (node (lf 12550824083) (lf 981894675969933328) (lf 12550824083) (lf 12550824083)) (node (lf 51132995624981) (lf 1117005965339246656) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 945860936517435434) (lf 2023543) (lf 2023543))) (node (node (lf 10537345173) (lf 1116999920173121560) (lf 846770192460890148) (lf 10537345173)) (node (lf 94905178124558541550665754) (lf 9150422813661565763608) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454455960) (lf 1117005965339525198) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 14020102025498287898684) (lf 1044957722250641476) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 33537050976269) (lf 1135009371618508858) (lf 8707836071577133973542) (lf 33537050976269)) (node (lf 98531217785703672605851654) (lf 1008892084880932892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961569) (lf 108864469516296) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260681) (lf 972854491231649800) (lf 3260681) (lf 3260681))) (node (node (lf 123156108116120) (lf 138551552344176) (lf 8707854098070271393852) (lf 123156108116120)) (node (lf 614413) (lf 927841584031465526) (lf 614413) (lf 614413)) (node (lf 13282196222757368004680) (lf 1004413777510744084) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408193) (lf 990910671452045320) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 891789696731217932) (lf 1204359)) (node (lf 15503515783) (lf 85767544340496) (lf 8707908145663846449220) (lf 15503515783)) (node (lf 113813078204559) (lf 963870383332311094) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 122608163455012) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887580933094851559428) (lf 107212852920336) (lf 1062930883167944724) (lf 9887580933094851559428)) (node (lf 30239992635415) (lf 1135024762163740688) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 1135043453861691456) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259417176) (lf 882810542673657912) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1253401) (lf 1116999920441557020) (lf 972880879511109668) (lf 1253401)) (node (lf 12685107357) (lf 7896134288639582126104) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 9298140915524447191126) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 1004423676739420234) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939732) (lf 1135017070347386952) (lf 8117414170323392626744) (lf 8117414157133615939732)) (node (lf 5973286983) (lf 85769423847452) (lf 5973286983) (lf 5973286983)) (node (lf 1925351) (lf 122604942032908) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 129749620129800) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 8560090967907697573900) (lf 4630618117)) (node (lf 1053944578863022218) (lf 136347495284752) (lf 8707854110164899299410) (lf 1053944578863022218)) (node (lf 7583948817) (lf 9150485882748046737466) (lf 7583948817) (lf 7583948817)) (node (lf 16040943823) (lf 129749620613156) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 117660831105040) (lf 8560136008302017871892) (lf 1204243)) (node (lf 9076653868811560468630) (lf 702645110390882328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106505241) (lf 9150548940839411433544) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303956054201) (lf 1004410481660166204) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 119307817394325) (lf 927841589735833654) (lf 972892974139195428) (lf 119307817394325)) (node (lf 11806208975238779568160) (lf 9298122867041077215256) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68725987057693) (lf 105013293342740) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 1062964973599031378) (lf 1958111) (lf 1958111))) (node (node (lf 1319063) (lf 13087146068) (lf 7969939296925250109496) (lf 1319063)) (node (lf 119310502125765) (lf 100063074762798) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778560549) (lf 945860934504169484) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 990893079265738760) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3539313) (lf 8707709956493916209164) (lf 11208417415)) (node (lf 91277957943849737030778894) (lf 109955995140112) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020456222074355730) (lf 109956800512064) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 972882534013272102) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 107212584779800) (lf 8117513229723985657876) (lf 46731190542357)) (node (lf 1515673) (lf 819738699360550936) (lf 1515673) (lf 1515673)) (node (lf 136903762043081) (lf 1117005965339295822) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846250171) (lf 1004413780731969604) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 927843788759089210) (lf 7231970444888118886438) (lf 10537361547)) (node (lf 46734143692805) (lf 819740898383806492) (lf 46734143692805) (lf 46734143692805)) (node (lf 794719) (lf 122605478772744) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 1062972122370768988) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830097) (lf 119857707090010) (lf 7969885255928744820796) (lf 2214830097)) (node (lf 129207314800843) (lf 136347495596078) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257863) (lf 860278798225293332) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 1044942872669356040) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033517067) (lf 3539325) (lf 8560235083095773691916) (lf 5033517067)) (node (lf 133603213598867) (lf 1135017065582231568) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972254741) (lf 123151745450048) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896951) (lf 1062954526829281322) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 89620667170844) (lf 846774590507466788) (lf 1237015)) (node (lf 138001260109995) (lf 83568521379864) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626072694811) (lf 1008923970718318676) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067180253) (lf 909835989198389318) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85835946946058649289785356) (lf 117660831105088) (lf 8117450191423830261802) (lf 85835946946058649289785356)) (node (lf 113812943986823) (lf 7600959364060951412764) (lf 113812943986823) (lf 113812943986823)) (node (lf 9445746397716005191840) (lf 115461539381256) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522827) (lf 81366276538376) (lf 3522827) (lf 3522827))) (node (node (lf 352291) (lf 837753097467133968) (lf 8560181070686570725444) (lf 352291)) (node (lf 7315628107) (lf 1008906378532094006) (lf 7315628107) (lf 7315628107)) (node (lf 15638257865) (lf 990896931314827284) (lf 15638257865) (lf 15638257865)) (node (lf 3522881) (lf 1062970465587003400) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 7231790286609372577804) (lf 155653)) (node (lf 160531180961796) (lf 963853888912556048) (lf 8560199085085080240196) (lf 160531180961796)) (node (lf 565261) (lf 8043681236124437119030) (lf 565261) (lf 565261)) (node (lf 1925227) (lf 1044957719029415956) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3473791) (lf 8560280119092047478796) (lf 13624254603)) (node (lf 1548467) (lf 1117005965339246608) (lf 1548467) (lf 1548467)) (node (lf 48934106587207) (lf 1008923970718318656) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 882803389875388466) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 89620667334684) (lf 846777889042399268) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 1116976278525181976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825607806998102042) (lf 119854284357716) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980484317) (lf 1004421477447696454) (lf 16980484317) (lf 16980484317))) (node (node (lf 85837127663781805736230924) (lf 136352529055808) (lf 8117414167024857743410) (lf 85837127663781805736230924)) (node (lf 127007486173319) (lf 900805694897848348) (lf 127007486173319) (lf 127007486173319)) (node (lf 942181) (lf 120959097602056) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 990873288056143880) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3490135) (lf 1044912086343516172) (lf 1597579)) (node (lf 15570763942) (lf 1116978477548142608) (lf 8560280150977884684358) (lf 15570763942)) (node (lf 1071978770998050958) (lf 1116992771199991862) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584194661) (lf 122608834625572) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973575) (lf 102265520603152) (lf 6936741465019331723284) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 1117015860944044048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 927851481917931592) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872528070709319761976) (lf 1004418177973239864) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 48929945329673) (lf 113262784528430) (lf 909834881834975268) (lf 48929945329673)) (node (lf 1548445) (lf 9298086838244058185752) (lf 1548445) (lf 1548445)) (node (lf 6241869909) (lf 1135024762163953750) (lf 6241869909) (lf 6241869909)) (node (lf 2105591) (lf 1062960569982378058) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 981897981551394894) (lf 7748515317645549535288) (lf 270359)) (node (lf 57729259986953) (lf 9150548916650155622428) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 1004400582834143244) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 882798990016725000) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 7453313345080875483148) (lf 13221601413)) (node (lf 1548429) (lf 100061195714576) (lf 1548429) (lf 1548429)) (node (lf 794641) (lf 1116994970223018042) (lf 794641) (lf 794641)) (node (lf 8657969261) (lf 860288695038050342) (lf 8657969261) (lf 8657969261))) (node (node (lf 10134659219) (lf 13087146000) (lf 7969876226739257507860) (lf 10134659219)) (node (lf 66524816023577) (lf 9297861658262689251352) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426865737) (lf 9298140907827865796680) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389615675) (lf 990896933999181884) (lf 8389615675) (lf 8389615675))) (node (node (lf 972878684850667668) (lf 981891933365026870) (lf 1062968266563715108) (lf 972878684850667668)) (node (lf 565315) (lf 1008889886931681304) (lf 565315) (lf 565315)) (node (lf 139103322218715) (lf 105015709261880) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067569) (lf 1004423677678944344) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 981902379597906006) (lf 8707836081472738623544) (lf 1269903)) (node (lf 118760746303684) (lf 102262098051118) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906676933) (lf 990896930777956364) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 909830483788398600) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 8560172032700990390284) (lf 40133852274697)) (node (lf 11289920815357227327522) (lf 123151745286160) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1089988771729391762) (lf 1117002666804314176) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2040051) (lf 1062954526560845862) (lf 2040051) (lf 2040051))) (node (node (lf 10182981044251920580612) (lf 963859940656201752) (lf 8560280123490093989908) (lf 10182981044251920580612)) (node (lf 33539064487979) (lf 8264961083723387158552) (lf 33539064487979) (lf 33539064487979)) (node (lf 136904298930329) (lf 9150548944137946316878) (lf 136904298930329) (lf 136904298930329)) (node (lf 70926889492541) (lf 972885278027612228) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12550627467) (lf 981886984287633466) (lf 7453367402570055188518) (lf 12550627467)) (node (lf 1026930679425286276) (lf 837755298235498524) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827035) (lf 105014769303560) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 76968229961736) (lf 3219847) (lf 3219847))) (node (node (lf 6509830169) (lf 123158389456992) (lf 8560199080687033729084) (lf 6509830169)) (node (lf 981897982089117834) (lf 123152819290158) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781927) (lf 846758100181942292) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 1044943972181000200) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 8559955859918876213260) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 1116976278524854288) (lf 8560235113882099269700) (lf 1315106069256880132)) (node (lf 7315628101) (lf 9298059833138968330294) (lf 7315628101) (lf 7315628101)) (node (lf 109412288176133265261412394) (lf 105014500835364) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624369291) (lf 89620667195420) (lf 828743699055018004) (lf 13624369291)) (node (lf 1515669) (lf 123151745450000) (lf 1515669) (lf 1515669)) (node (lf 103367511432038939215151126) (lf 119854284357696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 909832140035276850) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429659287) (lf 981874339434151964) (lf 972878680487821348) (lf 14429659287)) (node (lf 68723570860061) (lf 7896107267041817853976) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003407855819) (lf 1117015860944044116) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513899808129212) (lf 1044943972181205062) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88521223348365) (lf 963880284506996808) (lf 8560172053591711318066) (lf 88521223348365)) (node (lf 8486466154191170060422) (lf 7896134290838605381660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942115) (lf 129755190755336) (lf 942115) (lf 942115)) (node (lf 3424537) (lf 103358119837704) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3391835) (lf 8117315066942334484492) (lf 1089541)) (node (lf 58827831861259) (lf 4295344144) (lf 8117513259410799607882) (lf 58827831861259)) (node (lf 794703) (lf 963872580610555962) (lf 794703) (lf 794703)) (node (lf 16980484325) (lf 122609640030244) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154239495) (lf 109962102112272) (lf 7453313349478921994260) (lf 3154239495)) (node (lf 135801968418983) (lf 1135043453861691408) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106603593) (lf 1008916274136907848) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775325369) (lf 1004423675531460664) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84626873552489231146975240) (lf 10939662382) (lf 1044942872669356068) (lf 84626873552489231146975240)) (node (lf 1564735) (lf 83570400591896) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 9298167939321234718810) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 1004421478253002834) (lf 2056439) (lf 2056439))) (node (node (lf 516123) (lf 1117005970372755534) (lf 8707746009480191049784) (lf 516123)) (node (lf 57730333745221) (lf 1008892085954936860) (lf 57730333745221) (lf 57730333745221)) (node (lf 8929278100447367282850) (lf 882810539720867852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 1044932977064558600) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 8560117989505461846028) (lf 1006706695)) (node (lf 25841409253391) (lf 102258876825616) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583899665) (lf 981886980865081402) (lf 7583899665) (lf 7583899665)) (node (lf 8255332435) (lf 1004410480183771174) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013723795) (lf 138551552344080) (lf 7969885233938512265236) (lf 12013723795)) (node (lf 1405189058732695576) (lf 83568521232408) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 53332287234073) (lf 1117002666804641864) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980599027) (lf 1062954528037240892) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 107214598438966) (lf 7231889380094826070054) (lf 3959660571)) (node (lf 1614019) (lf 9298275989428408090648) (lf 1614019) (lf 1614019)) (node (lf 138553499295962) (lf 115461539487826) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658034785) (lf 1062968266563772504) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564823) (lf 117660831318102) (lf 7453367414664683094076) (lf 1564823)) (node (lf 127557845983428) (lf 7516717102) (lf 127557845983428) (lf 127557845983428)) (node (lf 7986815079) (lf 1044957718492545036) (lf 7986815079) (lf 7986815079)) (node (lf 3522863) (lf 1044938474622779400) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 8707754992490189996044) (lf 9740205143286557491204)) (node (lf 12550856883) (lf 927851479636181008) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369477) (lf 981897974504865856) (lf 48933972369477) (lf 48933972369477)) (node (lf 2040037) (lf 882798991828877354) (lf 2040037) (lf 2040037))) (node (node (lf 10268876947) (lf 89620399128600) (lf 882796790993436708) (lf 10268876947)) (node (lf 67624059232299) (lf 837753099212242968) (lf 67624059232299) (lf 67624059232299)) (node (lf 1117015867454570648) (lf 9298140911126400680014) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 14020102025499227422780) (lf 1004423676336767044) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1286173) (lf 102265521045562) (lf 7969885243834116915238) (lf 1286173)) (node (lf 47834058006599) (lf 900805692213428252) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510321753) (lf 107764957872136) (lf 6510321753) (lf 6510321753)) (node (lf 3350935) (lf 846753699786227720) (lf 3350935) (lf 3350935))) (node (node (lf 10805813401) (lf 136350381572208) (lf 8560262131081817030716) (lf 10805813401)) (node (lf 614469) (lf 7379535399074901999670) (lf 614469) (lf 614469)) (node (lf 66528037642313) (lf 891817739512496148) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277117) (lf 972892974139195400) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335429) (lf 3227987) (lf 828739301008506892) (lf 1335429)) (node (lf 10847144912192639614982) (lf 85766202163216) (lf 8707836088069808390212) (lf 10847144912192639614982)) (node (lf 1695823) (lf 100063075008566) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 105015708942372) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 89620398407696) (lf 972858889278357524) (lf 15944059559947)) (node (lf 31339772796967) (lf 981902372551442448) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 1135030259721961536) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440295481) (lf 1044940128856637490) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429642887) (lf 89620667564060) (lf 882808885621522468) (lf 14429642887)) (node (lf 1423205656064114716) (lf 9150485864056349065240) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 9224371956933029675162) (lf 8265123247394833252438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 1004418179181199434) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730837) (lf 1008916280780783688) (lf 7231970454783723536440) (lf 121508719730837)) (node (lf 48933166964805) (lf 963856087936303132) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990885) (lf 666609717040283660) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 115454224138248) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 6789203536828359393292) (lf 4630585349)) (node (lf 12550758539) (lf 119852807602192) (lf 8707908148962381332554) (lf 12550758539)) (node (lf 5302198289) (lf 8043681238323460374586) (lf 5302198289) (lf 5302198289)) (node (lf 7584210991) (lf 122610311200804) (lf 7584210991) (lf 7584210991))) (node (node (lf 113259295359110) (lf 10939432976) (lf 8707691946493453205524) (lf 113259295359110)) (node (lf 9076653869361651925158) (lf 702645109048705048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 8043744296414825070664) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712016089) (lf 1062972119954849848) (lf 16712016089) (lf 16712016089))) (node (node (lf 84628054252200188107210760) (lf 107214598045750) (lf 972888576092618788) (lf 84628054252200188107210760)) (node (lf 516143) (lf 8265105198911463276568) (lf 516143) (lf 516143)) (node (lf 53332555767837) (lf 1135030259722092640) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 1044950575089516626) (lf 2023663) (lf 2023663))) (node (node (lf 778255) (lf 119857706909780) (lf 7969903268128231079992) (lf 778255)) (node (lf 5973286921) (lf 9298275991627431346204) (lf 5973286921) (lf 5973286921)) (node (lf 7047258149) (lf 1004411577950584844) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 891813885987192840) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 7969840193544191967244) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 102262098051088) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63228026216531) (lf 1135009369001164858) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056435) (lf 1004413778718703654) (lf 2056435) (lf 2056435))) (node (node (lf 14161436819) (lf 837759151089598488) (lf 8117477200926966628372) (lf 14161436819)) (node (lf 12416639129) (lf 83570400280600) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509769) (lf 981897974504915022) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846315739) (lf 1004411581708681284) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 102265520652346) (lf 7231952430489609371686) (lf 6107389979)) (node (lf 1613893) (lf 85769423536156) (lf 1613893) (lf 1613893)) (node (lf 138553297944732) (lf 76972189384712) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657838145) (lf 1044957723861254236) (lf 8657838145) (lf 8657838145))) (node (node (lf 8191210140627507527822) (lf 1135024766928781398) (lf 8560172059089269456956) (lf 8191210140627507527822)) (node (lf 58829174300683) (lf 109958679560238) (lf 58829174300683) (lf 58829174300683)) (node (lf 6912794663) (lf 1062972117002059788) (lf 6912794663) (lf 6912794663)) (node (lf 3277107) (lf 945863679390810120) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2885787659) (lf 3416479) (lf 8560199054298754662412) (lf 2885787659)) (node (lf 16308986035) (lf 1008916274136809488) (lf 16308986035) (lf 16308986035)) (node (lf 46734814781461) (lf 1135020364117164096) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 972882534281707562) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876933) (lf 1134996726496591896) (lf 882798990016725028) (lf 10268876933)) (node (lf 94905178124558541550600218) (lf 9297996766251510611992) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 1135020364117442638) (lf 1794139) (lf 1794139)) (node (lf 16980599021) (lf 1062957277017636932) (lf 16980599021) (lf 16980599021))) (node (node (lf 51129237020685) (lf 113260637044800) (lf 8707854085975643488294) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 85769423683612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345474209) (lf 122608834625544) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293449) (lf 990868890009567240) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 702645106632753168) (lf 8707908141265799938108) (lf 1335331)) (node (lf 6241738821) (lf 100061195796534) (lf 6241738821) (lf 6241738821)) (node (lf 13282196226605860044872) (lf 945860935041040404) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3440961) (lf 1044953867785797640) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 909804095509135372) (lf 1335431)) (node (lf 1035927981061849222) (lf 963856087935844368) (lf 7748542346939895201862) (lf 1035927981061849222)) (node (lf 131405532717199) (lf 8265123229802647207990) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 107764957872164) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246859) (lf 10939121680) (lf 6936723450620822208532) (lf 10537246859)) (node (lf 65424633258023) (lf 1008926169741606928) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 927851480038883400) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259417144) (lf 882806688410271800) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13745439023113) (lf 1134996726765027356) (lf 990895278289027108) (lf 13745439023113)) (node (lf 16980091067) (lf 8043708241229526974488) (lf 16980091067) (lf 16980091067)) (node (lf 53332555817045) (lf 1008923971792142422) (lf 53332555817045) (lf 53332555817045)) (node (lf 974943) (lf 1044946177043005514) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939724) (lf 113255335444515) (lf 8560136028093227171896) (lf 8117414157133615939724)) (node (lf 7047028807) (lf 1134992876326518812) (lf 7047028807) (lf 7047028807)) (node (lf 1990887) (lf 860278797688422412) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 882796790993436680) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 8707664920497642422284) (lf 2483200005)) (node (lf 1548459) (lf 138546786975760) (lf 8707908153360427843666) (lf 1548459)) (node (lf 794697) (lf 9298059835337991585850) (lf 794697) (lf 794697)) (node (lf 16040911055) (lf 129757338239012) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 119859854393360) (lf 8707709960891962720276) (lf 3422724115)) (node (lf 1515577) (lf 7895909108658213191704) (lf 1515577) (lf 1515577)) (node (lf 66526426882073) (lf 9298122893429356281928) (lf 66526426882073) (lf 66526426882073)) (node (lf 136904835801273) (lf 891817742196850748) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 119309428007061) (lf 927848737836482614) (lf 990907372917112868) (lf 119309428007061)) (node (lf 11806492703664705601592) (lf 8265123213309972791320) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8389369941) (lf 14965792804) (lf 8389369941) (lf 8389369941)) (node (lf 1958079) (lf 1062964968028889170) (lf 1958079) (lf 1958079))) (node (node (lf 1319055) (lf 136352529055828) (lf 8117513249515194957880) (lf 1319055)) (node (lf 128106595147973) (lf 1116992771199516718) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1004418175020449804) (lf 15906709733) (lf 15906709733)) (node (lf 3162411) (lf 1044936275599491080) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 7453367388276404027404) (lf 13355901063)) (node (lf 1466419) (lf 113254932676624) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 963880277192015936) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 1004421475300212774) (lf 16577880243) (lf 16577880243))) (node (node (lf 46730922074117) (lf 900827138058944536) (lf 8560235087493820203028) (lf 46730922074117)) (node (lf 2039993) (lf 7379517368183718068248) (lf 2039993) (lf 2039993)) (node (lf 119311441666201) (lf 1135020364117213262) (lf 119311441666201) (lf 119311441666201)) (node (lf 16846119099) (lf 945863686705791044) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 927848738104918074) (lf 7748479278952925855782) (lf 12550643867)) (node (lf 6778691653) (lf 7379517370382741323804) (lf 6778691653) (lf 6778691653)) (node (lf 778331) (lf 12818087944) (lf 778331) (lf 778331)) (node (lf 141304157634784) (lf 1062977068226936936) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 4362346525) (lf 119859854573658) (lf 8117459208518689669180) (lf 4362346525)) (node (lf 120410416439435) (lf 117655261069358) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638257831) (lf 1004393986301149204) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 1062957271447273480) (lf 3506487) (lf 3506487)))) (node (node (node (lf 80396297311661228071944203) (lf 3359103) (lf 8707809035685718540300) (lf 80396297311661228071944203)) (node (lf 8929061901273685835922) (lf 113255335444496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 7516880960) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 828760194346844210) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 85766403784732) (lf 882803388063301668) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 963853888912883736) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608357357961290) (lf 117655261069396) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249050861) (lf 1004413780866187334) (lf 17249050861) (lf 17249050861))) (node (node (lf 85837127537679366701088780) (lf 119857706909760) (lf 8560172049193664806954) (lf 85837127537679366701088780)) (node (lf 127008023060679) (lf 900805693018800156) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214564941984) (lf 122609640030216) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244301) (lf 846758097832804360) (lf 3244301) (lf 3244301))) (node (node (lf 417827) (lf 83567178874896) (lf 8707755023276515573828) (lf 417827)) (node (lf 6241738765) (lf 100063074844726) (lf 6241738765) (lf 6241738765)) (node (lf 16712016101) (lf 990873288258060308) (lf 16712016101) (lf 16712016101)) (node (lf 3547567) (lf 1062977062656868360) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 7453151215494289850380) (lf 90119)) (node (lf 160535408844834) (lf 981868287690473488) (lf 8707773037675025088580) (lf 160535408844834)) (node (lf 893021) (lf 8265042165009354391606) (lf 893021) (lf 893021)) (node (lf 7315742795) (lf 1062954525352886292) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3506559) (lf 8707854071681992327180) (lf 11476787339)) (node (lf 1466517) (lf 1135020364117164048) (lf 1466517) (lf 1466517)) (node (lf 65426915254343) (lf 117655261069376) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 1004410480989077554) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893331) (lf 107212853379100) (lf 882806686598234148) (lf 10268893331)) (node (lf 1548349) (lf 1134990677303099416) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 1117012562409111636) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980484285) (lf 990900782491205702) (lf 16980484285) (lf 16980484285))) (node (node (lf 86322065875085) (lf 138549404860480) (lf 8560136024794692288562) (lf 86322065875085)) (node (lf 8486466157489772093634) (lf 9150485866255372320796) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 876647) (lf 122610311200776) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 1062930883167813640) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3539287) (lf 1062926485121433612) (lf 1335443)) (node (lf 1400875) (lf 1134992876326060048) (lf 8707854103567829532742) (lf 1400875)) (node (lf 1071978770998018190) (lf 900822184887844922) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389533805) (lf 111063492804644) (lf 8389533805) (lf 8389533805))) (node (node (lf 3154255887) (lf 107214866432016) (lf 6936777493816350752788) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 1135030259721961488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 9298086864632337252424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130793) (lf 972882535221231672) (lf 16712130793) (lf 16712130793))) (node (node (lf 48932092846101) (lf 13086916654) (lf 945863679390810148) (lf 48932092846101)) (node (lf 2072765) (lf 963853888913047576) (lf 2072765) (lf 2072765)) (node (lf 68725718605909) (lf 9298276023513268551766) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 1062972121162809418) (lf 2105583) (lf 2105583))) (node (node (lf 778273) (lf 1008919577168183374) (lf 7969876246530466807864) (lf 778273)) (node (lf 5973286981) (lf 9298122869240100470812) (lf 5973286981) (lf 5973286981)) (node (lf 1925283) (lf 860288693293219852) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 1044928579017981960) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 7748461250260765179916) (lf 13221666949)) (node (lf 1941693) (lf 1008906378532012048) (lf 1941693) (lf 1941693)) (node (lf 925713) (lf 1135009369000935482) (lf 925713) (lf 925713)) (node (lf 13577380161132323242088) (lf 1004403883113906214) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403094675) (lf 136350381572112) (lf 8117450179329202356244) (lf 10403094675)) (node (lf 1405158271937331224) (lf 819738698689396760) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 48933972287513) (lf 1008916275210747976) (lf 48933972287513) (lf 48933972287513)) (node (lf 8255332411) (lf 990895278490615868) (lf 8255332411) (lf 8255332411))) (node (node (lf 972878685320454294) (lf 1008906383028650038) (lf 1044956066809085988) (lf 972878685320454294)) (node (lf 581699) (lf 9150593950447406153752) (lf 581699) (lf 581699)) (node (lf 123709890977949) (lf 105015977697340) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067553) (lf 1044953867785855064) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564827) (lf 1008923975214694486) (lf 8707854095871248138296) (lf 1564827)) (node (lf 127556839325892) (lf 1116994970222805038) (lf 127556839325892) (lf 127556839325892)) (node (lf 1876165) (lf 990868890211549196) (lf 1876165) (lf 1876165)) (node (lf 3440943) (lf 945859281344233480) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 8707745985290935238668) (lf 9739988966106397196292)) (node (lf 11289920813158002606098) (lf 7516717072) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1089990970752647314) (lf 1135017065582231616) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2072819) (lf 1062972118746890278) (lf 2072819) (lf 2072819))) (node (node (lf 10182981046450943836164) (lf 963877532842246168) (lf 8707854076080038838292) (lf 10182981046450943836164)) (node (lf 33539064487963) (lf 819738702581776408) (lf 33539064487963) (lf 33539064487963)) (node (lf 136903761928345) (lf 9298122896727891165262) (lf 136903761928345) (lf 136903761928345)) (node (lf 68726792364093) (lf 1004421477313478724) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 981891933633462330) (lf 7969876236634862157862) (lf 14698111115)) (node (lf 1026930679425286276) (lf 8264979100320919928860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827031) (lf 122607492284424) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 747674506507681800) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 1117015863829921888) (lf 8707773033276978577468) (lf 4362346513)) (node (lf 1053955576127045770) (lf 136347495825454) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15503777959) (lf 882810540257738772) (lf 15503777959) (lf 15503777959)) (node (lf 3473723) (lf 972888576092618760) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 8707529812508821061644) (lf 1106053)) (node (lf 1368103) (lf 1134990677302771728) (lf 8707809066472044118084) (lf 1368103)) (node (lf 6241689613) (lf 7896134305132256542774) (lf 6241689613) (lf 6241689613)) (node (lf 16040960235) (lf 122606686879780) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 123156241842243) (lf 846758097832935444) (lf 13624500363)) (node (lf 1548437) (lf 7516880912) (lf 1548437) (lf 1548437)) (node (lf 103367511432038939215052822) (lf 1117012562409111616) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 1004413779524010034) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 981891931620196380) (lf 990893079265738788) (lf 12282159251)) (node (lf 68723839311901) (lf 8043681219631762702360) (lf 68723839311901) (lf 68723839311901)) (node (lf 138003407855771) (lf 1135030259721961556) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056891) (lf 1062958376529264710) (lf 1056891) (lf 1056891))) (node (node (lf 121506840682645) (lf 981894680869027912) (lf 8707746006181656166450) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 8043708243428550230044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 106994141370981130044981282) (lf 129749620613128) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 107756703219720) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3440987) (lf 8707610877302113878028) (lf 872488965)) (node (lf 10994520702000933650442) (lf 109955994992656) (lf 8560262138778398425162) (lf 10994520702000933650442)) (node (lf 925775) (lf 1008908577555349562) (lf 925775) (lf 925775)) (node (lf 138554371817700) (lf 118760074313764) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301985295) (lf 109964249595920) (lf 7748461254658811691028) (lf 5301985295)) (node (lf 135801968418967) (lf 702645107840745496) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882133) (lf 109958679658568) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018089) (lf 1044940129259290680) (lf 17249018089) (lf 17249018089))) (node (node (lf 84628054144109948558278664) (lf 837769597188259894) (lf 1062957271447273508) (lf 84628054144109948558278664)) (node (lf 532543) (lf 1116976278525345816) (lf 532543) (lf 532543)) (node (lf 68725718605853) (lf 1117012562409291866) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 990907379560972370) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 1135020366734786638) (lf 7969885253729721565240) (lf 778267)) (node (lf 48933166948361) (lf 9298167905236374257692) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 882782499154460684) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 1062947375842476040) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 8707691942095406694412) (lf 1543577607)) (node (lf 61026049810471) (lf 900822184887795728) (lf 61026049810471) (lf 61026049810471)) (node (lf 7584096273) (lf 9150566947541339553850) (lf 7584096273) (lf 7584096273)) (node (lf 8255332403) (lf 891817740720455718) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161207443) (lf 734172511369134104) (lf 8117459186528457113620) (lf 14161207443)) (node (lf 1515703) (lf 963853888912736280) (lf 1515703) (lf 1515703)) (node (lf 66526963769369) (lf 1135017065582559304) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599019) (lf 1062952873400983612) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 1116992774085738550) (lf 6936777503711955402790) (lf 6107144219)) (node (lf 1630403) (lf 819740897712652316) (lf 1630403) (lf 1630403)) (node (lf 123160135155868) (lf 120959097626716) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658034753) (lf 1062972122102333528) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826967) (lf 1117010366271782998) (lf 7748515319844572790844) (lf 1826967)) (node (lf 1663051) (lf 136347495432238) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1062926485121654796) (lf 7047274567) (lf 7047274567)) (node (lf 3162419) (lf 1062952873400696840) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205143287027277830) (lf 3219847) (lf 7748542315054057996300) (lf 9740205143287027277830)) (node (lf 12282388627) (lf 109956800512016) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369429) (lf 1008919572671742016) (lf 48933972369429) (lf 48933972369429)) (node (lf 2072805) (lf 891817740988891178) (lf 2072805) (lf 2072805))) (node (node (lf 10537312403) (lf 107212585173016) (lf 891803990382395428) (lf 10537312403)) (node (lf 32439015923739) (lf 8043618169236979400728) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117012018962432152) (lf 1008919573745631310) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 114852675792889672121417788) (lf 1044942878508122180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537051025429) (lf 107214866874426) (lf 8707773021182350671910) (lf 33537051025429)) (node (lf 98531217821735768226848834) (lf 927827290380304412) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106390194929471084095537184) (lf 107758515421192) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178761) (lf 882782497342062600) (lf 3178761) (lf 3178761))) (node (node (lf 15100813469) (lf 136352529055856) (lf 8707836083671761879100) (lf 15100813469)) (node (lf 761931) (lf 837769591886659638) (lf 761931) (lf 761931)) (node (lf 13282196226605860044900) (lf 1004411578487455764) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 990907372917112840) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 846753699786424332) (lf 1597573)) (node (lf 12282290311) (lf 900805692213133328) (lf 8560280149878373056580) (lf 12282290311)) (node (lf 5302214727) (lf 1116992771199762486) (lf 5302214727) (lf 5302214727)) (node (lf 16040943819) (lf 122607894986788) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140957195) (lf 107212584452112) (lf 990873288056274964) (lf 1140957195)) (node (lf 31339772796951) (lf 1008923970718318608) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 136347495825472) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926621024313) (lf 1062954527366152242) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14429905047) (lf 107212853608476) (lf 891816085010481188) (lf 14429905047)) (node (lf 1423205656265465884) (lf 9298059816646293913624) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 9224371956933029609626) (lf 981902374027870294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 972888583004946506) (lf 1007727) (lf 1007727))) (node (node (lf 6936696433977169445004) (lf 109964249923656) (lf 7305757431078695960632) (lf 6936696433977169445004)) (node (lf 57729259987013) (lf 981870486714220572) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 1004384090159480844) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 118753161674760) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 6936777489418304241676) (lf 1409392645)) (node (lf 15772115115) (lf 123151745138704) (lf 8707836095766389784658) (lf 15772115115)) (node (lf 7584096335) (lf 8265042167208377647162) (lf 7584096335) (lf 7584096335)) (node (lf 7449960527) (lf 127556167467044) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140957193) (lf 13086916624) (lf 7231970434992514236436) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 7379400274593406222360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348761) (lf 8265105225299742343240) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712016057) (lf 882810542942093372) (lf 16712016057) (lf 16712016057))) (node (node (lf 84628054252200188107194376) (lf 900819991971561526) (lf 990902974870536228) (lf 84628054252200188107194376)) (node (lf 1564859) (lf 963853890657894424) (lf 1564859) (lf 1564859)) (node (lf 8389402717) (lf 1135043453861691504) (lf 8389402717) (lf 8389402717)) (node (lf 2023647) (lf 1044950569250971730) (lf 2023647) (lf 2023647))) (node (node (lf 86441664369572614215221262) (lf 119859854393428) (lf 8117477220718175928376) (lf 86441664369572614215221262)) (node (lf 7047028745) (lf 100059853537326) (lf 7047028745) (lf 7047028745)) (node (lf 7315693637) (lf 909832137485139980) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 909828284765110280) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 8117414146134136815628) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 1116994970222805008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438002440724053245970) (lf 9298276008120105762874) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990867) (lf 945860936248999974) (lf 1990867) (lf 1990867))) (node (node (lf 7748434236364146507923) (lf 878304192119652376) (lf 8707773011286746021908) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1116976278525034520) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930391) (lf 1008919572671791182) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315707) (lf 909834889686761540) (lf 16846315707) (lf 16846315707))) (node (node (lf 85232590957988797898440714) (lf 900822190994817082) (lf 7969822193439333613606) (lf 85232590957988797898440714)) (node (lf 5704851525) (lf 1116978477548290076) (lf 5704851525) (lf 5704851525)) (node (lf 138553499295900) (lf 122604941836296) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249050873) (lf 1062970471157170268) (lf 17249050873) (lf 17249050873))) (node (node (lf 1318945) (lf 1008926174237950042) (lf 8707746011679214305340) (lf 1318945)) (node (lf 58829979607051) (lf 1135017065582231598) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040927463) (lf 105013292859412) (lf 16040927463) (lf 16040927463)) (node (lf 3326259) (lf 972885277557686280) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033271307) (lf 3441021) (lf 8707773006888699510796) (lf 5033271307)) (node (lf 16308920467) (lf 109958679560208) (lf 16308920467) (lf 16308920467)) (node (lf 51133264076869) (lf 117653516222528) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 990896932791222314) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 819744752848519196) (lf 972870983906312228) (lf 10537312389)) (node (lf 103916399648923) (lf 900803493190172696) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278219) (lf 9298276019115222040654) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599005) (lf 1062957271447494724) (lf 16980599005) (lf 16980599005))) (node (node (lf 51131384569877) (lf 5637693504) (lf 6936777505910978658346) (lf 51131384569877)) (node (lf 118211393167559) (lf 1116978477548437532) (lf 118211393167559) (lf 118211393167559)) (node (lf 1153045214564942040) (lf 111063492804616) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326217) (lf 1044912086343319560) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 83565970915344) (lf 7969885260326791331908) (lf 303139)) (node (lf 7315480645) (lf 963870381587300406) (lf 7315480645) (lf 7315480645)) (node (lf 13282196226605860028488) (lf 972882532805312532) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3473729) (lf 1062968266563715080) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 945832893064970252) (lf 1597575)) (node (lf 1515687) (lf 981870486713761808) (lf 7969903275824812474438) (lf 1515687)) (node (lf 131405532684431) (lf 9150566945342316298294) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 107758515421220) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537246853) (lf 13086605328) (lf 7231871355800711905300) (lf 10537246853)) (node (lf 65424633258007) (lf 119854284357648) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 7896134315027861192776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710259286072) (lf 1004410481391730744) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 31337759301641) (lf 107214597963822) (lf 1044938474622779428) (lf 31337759301641)) (node (lf 12685107357) (lf 8265069170114444247064) (lf 12685107357) (lf 12685107357)) (node (lf 6510321755) (lf 9150593984532266614870) (lf 6510321755) (lf 6510321755)) (node (lf 909407) (lf 1044946171204460618) (lf 909407) (lf 909407))) (node (node (lf 8117414155484147122316) (lf 113260637093966) (lf 8707709980683172020280) (lf 8117414155484147122316)) (node (lf 4899528713) (lf 8043744272225569259548) (lf 4899528713) (lf 4899528713)) (node (lf 1892547) (lf 1004393985764278284) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 945847186716147720) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 6936804511016068513804) (lf 4630683653)) (node (lf 1400973) (lf 100059853537296) (lf 8707854113463434182744) (lf 1400973)) (node (lf 925769) (lf 981886979388637242) (lf 925769) (lf 925769)) (node (lf 131407344877774) (lf 860280998456541222) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 5570207763) (lf 123156241842192) (lf 7305793440084505690132) (lf 5570207763)) (node (lf 35737953558553) (lf 8264843990133075312664) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332425) (lf 8265123239698251857992) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445854497302006923448) (lf 909832140706365500) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 828750302635278484) (lf 107214598209590) (lf 1062964968028782628) (lf 828750302635278484)) (node (lf 96718788228421268288241696) (lf 981868289167409176) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6241820701) (lf 105014501302310) (lf 6241820701) (lf 6241820701)) (node (lf 9445859000902036996286) (lf 1062972121699680338) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564833) (lf 138549404860500) (lf 8707809059874974351416) (lf 1564833)) (node (lf 128107668906183) (lf 1135007169977434158) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908965) (lf 972882532268441612) (lf 1908965) (lf 1908965)) (node (lf 3244331) (lf 1062950674377408520) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 7748515293456293724172) (lf 13356032135)) (node (lf 32439284424723) (lf 5637668880) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605092909203) (lf 981894675969933376) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 990896932522786854) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182728842672787832836) (lf 927831143637172248) (lf 8707809040083765051412) (lf 10182728842672787832836)) (node (lf 16711622809) (lf 7600878297068635340824) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043033) (lf 8043744299713359953998) (lf 136903762043033) (lf 136903762043033)) (node (lf 9298289549712696230074) (lf 945863680263340100) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698127515) (lf 102265520816186) (lf 7969840207837843128358) (lf 14698127515)) (node (lf 97926681115941660810297348) (lf 9150404801462079504412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778327) (lf 14965571592) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 1062977062656868447) (lf 3162371) (lf 3162371))) (node (node (lf 6509830173) (lf 1117012567442522202) (lf 8560181066288524214332) (lf 6509830173)) (node (lf 129206509461643) (lf 1135024762163740718) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911047) (lf 860280997248581652) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 945864778902454280) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9597722763) (lf 3383707) (lf 8117540246923703418892) (lf 9597722763)) (node (lf 12416606357) (lf 963883575726948368) (lf 12416606357) (lf 12416606357)) (node (lf 12544200349672429731860) (lf 136347495596096) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130803) (lf 860290894866645042) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 900827138327379996) (lf 909824986230177828) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 981868287690801176) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104575551798932480008470554) (lf 1117010363385823316) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249050845) (lf 945864786217418822) (lf 17249050845) (lf 17249050845))) (node (node (lf 85837127663781805736280084) (lf 123156241842240) (lf 6936804531906789441586) (lf 85837127663781805736280084)) (node (lf 118210990497927) (lf 7896107269240841109532) (lf 118210990497927) (lf 118210990497927)) (node (lf 1153045214564909216) (lf 118760074313736) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490065) (lf 882786895388639240) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 900803493189845008) (lf 7748542345840383574084) (lf 1368227)) (node (lf 7315480589) (lf 1135007169977516086) (lf 7315480589) (lf 7315480589)) (node (lf 15638241481) (lf 1004423673115541524) (lf 15638241481) (lf 15638241481)) (node (lf 3178821) (lf 666609713080860684) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p33387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a9e1a892a6a68f16e410652a186624a82955c35125554a7e1a3929e83430d340d0527f869a49fa1b3c5c106cd49ce19b9272a4cf152493344298ad210a29a2c351249114462b2851086c30d341b043eb86a20faa1f2c35107c90f8e1a883e2884715a421144218ad21082213c569084d0ad619c82b485730ce415c42bb86720aea230c35308c10c1619b830485ff0cdc17f42fd866e0bf210ec1ff043911a61a9846888c70d4c231438d869e0e32253c567094d12962b384a48947159c25142b386720aca15bc339056d09f6101827c8477080411d438f869e0e3a1c5c34f07150e1e1a7838687130d3c1c443e786a20f9a1f4c35107d1119e1a98466893f159c24f44a18ace12822bdc5630af514662b285188a2b159428a45138aca144a28bc5650a2d496e1a8925a8af3158c2bc45778ac615da2bec5630af94cd61a79334a6670b64999530586a64c12943c567250d4a2619c9288a687011c40b5341826220f43c6c8650f191e763ce81b6a67f00fc05f933d81ce4b241af4825908220923edc8650fb54cee2e28368a67307c42718146a66f059c93d533580be179c1c7435f868a0d7a999c3390d0a042c15b53318ab61d542b7446586a61192997c1dd061205340bf52c78e9a157c9968453105620b443f88751072208496381a509191e663fe8798a62f07ac98b532d82aa1b2c2298500a6571b4c17f52f9a5f2449c848847322554ca626484c1095e2cd2993c33902160aca992c55b0e9a4b1c34d883d10c7219443153238ab6077c29a856ea64331f4643845319193e169908f8502ee05e47b14f859f0a05cc7ba53219efa3db40ba8fcaa63f1f3c3ff531d868a00fc07292c906bd11963308464a637056c04e8196a633159c345837d0949119606a8464a62f156c3aa856f254a0d0298ac14f08a613fa850c3510c3e16b2816d0a1205a05cc8b053138ac6138c0f887590af50c0619b8300a62306e40e1813ea61f07040e7813ea61b4bfc0f681c303354c2e0658466a6134c24238846b22514c2689d8477224d4c1e2b3856309d94c162b2856708c14c0e2f285e10e7d099e0fe8266a60311bc23a8fd6a5ff07b409f52fd86a6032c23252fb88ea47a27f9c6d306013fbe97d8fef08de3fca97dc47908e63fb297cd2f9212611c484b52f988fa11d489e52f786a6119297ac5cf00a617cc979c06d25e321343bac8370ee94bbe05382588edb174c325829d0b1e08543b6884686070cdc18152ed866e1b4c18152eb82ba0672974c5b30be54b9e0fd80750465488e9119213074a47da911c3b10732488a972c4d1196d4b8e25e84b70976332296fd2df0256049480052dfa092048c80452dda5ba4b7c83183f7210d4b7e96e92df07ea419a970c3b10b660d7a96fc3fb25bb41dc839840d20b94b6e204840507e6480a96cc72d0e461afa96bc7450dd94b5608684a2a5a70ff41fc9218a5a306e40e18140a59f07ec03d8232900b20dc40252cd8372070c0a352cba50603923c3c8370f0d4b2640387898fde1e2236fc59b0b3a1b7a963c4c10add4b1631a8335014e095a961c749067d203604e880d00ae00aa960c03304114afe36687570e7d4af61a785690ace0e3a95dc12b024a42aa3e7c86d0f9d05262d686630c5d05160a281bb02914ae606a8468854b0ccc15252b78ee22002951c32f254509e6015926b04f20ada95ac08507c94ace0af815b07c94ac63f887c390fe1f0a3c9c8750f254abe08681468d9b1b3c36685aca55b185c31f52ab810a0f9a954c61b07ce0f8c01186d50b594a9e04283e8a54b1fe441fc841107d4a8e0f58342a5431b2c0aa82f286cb159419b86dd0e7d06860238364833f067c0dc81a0841716d4105529f8baa01541ba529d84124a6e035886f8f521dc64378770a533100c8e2529780a6046c03652958086064c050529388164712948c2492091081e0fb8206841b07dc01c820c90a72174429528f8c8617c2946c5c3238a171c945c403234d4a263478117056d4a1e347811709454a160ef81b70ade1e6c43f8838a5071eb43c2c8550f094a0635386af0e7d49fe0228364a4fb1e3c4208868a4f71b4428a457f8ac615fa93cc3510c3e023c1f34367869a0f041b352738db60bfa925c5870be1031e06380c503a91ece93987b286c70d341b1480d830e063404e81d5018a07fc050802b030e063492547bb82160b4409f44258ad210923b6c76d0f751ee63dc8837101920261a683688ec31d84404527390da2122425c2492289205e1a692728f7b21b43de47678ece205a40ac5cf06e51d963b2884a8fab1d9c3ea480b8eca202a408c81110ba205293bc34d06cd1ed63da886f0fa149d643787b4a4e7171c1b45271848a4452937c86d0f651f4e3e987bf90ba1efa936c111022a00aa935c113021e00aa934c109020e00aa933c6d102be14521a0c32f0681499626184c109562ce2931d26308d611dc8d25263a34e11c48dd52618376070c0ce525fa4be46a41fc91b6a4bf0ff420791a2a4bb042c0a3525b82b6057c1f4525983fe007c2cf821ca4af06f40e2819ca4ab0e5c1d883ad1fc108260fb8208a4a71cac391815d06014946663844514ed493e21e844108562a02926c0572497016c0ea5249808a0da286dc46d08ee436a923d247249200bc0198ffea493491c7bd80391ec5491e0188037007a3d92922c1eb067d) (ReplayFast.packedGroup 6 0xe942e7805306e950be01e942d81ca50ae9418208a8530e5c2e792e8a84f176c1c654258ca2030c22b5423839a06fc0a354218cae4c2a444c47d08ea222499853f7897a4fdaa0fc3310d8a1e8aa0ed2c70ff6211aa0dc45f094d506622983d10a4a48b2a0bc6c50ddd505613b865701ad504e01e8204a82302640ed8180a81f19d425c869aa81b1c9c2bf540b83861462a04c10d0281501e1d692e8a80b01b4a01c86f041150060b486dd0a2920ee3a3883aa7ff1d6c9fd53fd829a1b1417953fb83de15ea9fcc67d020a0a9a9fbc0ff0cea12329a9c543061a4d4a9fad26b005609bc15b53f3858603f433b82a6a7df12f42648cfaa5cb4b8c5a38b1109722cd2971d2e325ca347a9f1d3e3165e12fc58a53eda7de13349f653f1822e129a9f7d3ef1976133c58653ef896a12dc58a53ed899612cc59c53eb8cea1a7a069d2dd10b2480c2089232819f034c06781d4a7d312d455e53e7a462420c1fc9214a7cb13342618cb0a7c7132c2608b0a8a6f14dc29c853117394f860ae831b032d4f7e361852725ad4f763a486c30a564db29edc33702ba07529ecc5470af94e2e032938a99e314cc2619316954b2a946998aa9087233ca552caa5089e10ec6784aa5954a10dc54253bb820a4eea3f2c7e50fe54e1e1919386a58707ac96153518d964d429ebc42d088a10f453653d5a65a4f469e88aa508862aa29e9c15d1fe54f4622284471a654f3e0f392c5279b1d4c3e187f106854f2e0288214a793019409a53c78d861bba3cac79503094f1639686890d1e4bf428a53c18a6607949e053c3822e12929e0c4c3107715bc41d86eca77f0d4c1a88512a77b05740cd53bb8cfa0a929dcc1050cfa220a9dbc7230e4e4ed628b93b3838a10929d8c79903014d4e0a686c526a606029d7c7990dd94eb60868880a7570cc43f1877905e603ec12e82b6a75317cc9d3c76510014e96399870ca747130c99853a186d6108a9cfc04526754e7636d82370605197619b865ca7371e343fa8342a7331e4c0c0539782be151c0ce539582d20c029c9c4d508c1140e3f78502a723164c953538f868206049c6c7970ff14d9e9b3835e82b705640ad802aa71703f409a53898cae4bf29c3c15d25d94e16392872d0e194e0e11d824aa7031d64369870ca6ff1a1c39f465d8dae0c0432e873ea6fb18e412b537b8be64de63b287a8a6ef187411d53758db60c0a9b9c6d10a8a1c329b8c14d061206029a5c30f26954dbe3a4936d86821bbc9b5c8510fe503c607880eb00554da626c92aea65b1d6499653678f62201a9b2c1cb027d4d8e36583d10a054d860f8857aa6bf0cfc94e8134a6bb49ac15c535b8dba14629acc67d020a123a9abc10b056d4d5602180a08f2b1e543c68130a6a71bbc3ccc79910f54d460aa8502a69f042c15c534d8b8a0d829a5c74906814cb60f7854b0af94c960af8516a62b179c1c652f58fde21e2977c0db02fd4b861bb84270e6a1292969c1dd258f1d4c1a052c38eaa0d0242dc7fb10b54aa60f884e30afd4a763c787f8a50b053c36184530a01200e31c82588ecf1d9c40152458d861402444c83d10461232443c1cb028d20ee428883a910b146c2be4883836e210a440c37709492036021880c84f30ce413c41498b86052243fc55b250921f633a92c690eb1304992476d83f21db2439c3a525e921b6019929c90cb157498a485d8aba4cb242cc3ff25a5215e01a92e086d30d441b44841866a4bba41bc32f258520561a38814841707dc105483386a24aa2131c1fd04c508160fb820486870cbc1a14257866a095a118c1fb046108ce0fd823287b30d241ec436f868e0dba1bac34706e90a9e19982a6842b07e410a4259866a0962129c33504a50a8e19982a284b70cd412d4255866a0952117c1fb045d09ae0fe826a84d307f4134426583fa09923fec32f24890cfe197833e867b0cbc19e433b865e0cea22bc34b08ad0dc61a3837086e70d1c1b9445b8696116a27fc55d09fd140e2ae850289fb157427e47918ffa1e4203ec7fd00f91fee3fe87fa8f9b1ff43e641b7908206da3cbc8410f2d1fbe42088328eff21043bf478f90821e3a006c7ef00191ec63f787b08eef1fbc3bb47d78fde1f5a3b4c8370ed11dae42c876a90ab216442b47c990b21f2240ec8651039208e432882290a321d4439482d90ea20b240dc87510351f9643a87e48f4721fc3d1477990fe1de2415c87f1055207e43f881e8fc721fc3f147d990fe1f620abc85502ad1fb642a87ec8fbf21543ef47eb90ba1faa3bec85d0ef91e8643687a08ebf21b43af481390da204a390c8850e41211e4448720908b22043904843910e1c823d2c8830e411e8e43e87208c1b2144306458f908a163a3d0c8430b1d1e7e423858e836f1e8c0db479b8f4206da3c8c7a5036d1dee3cf81b68ef31e6c0db41578f22055a03ec77b00f91dae3bc807c801b1dac00647698ed200323b1c76300191d7e3af800ca693011c40442f386620bca17ac33105e914162ae85048a031574280448d8abe1232248c55f0921122e2af848a891f157c2474459869611622b7c55b0add436e23d90daa6770d3499d53378aca4cda998c1eb26614cae19b932aa4f7159493d5249869a492296ac56725a9428610090a09fe70cdc7f9530b86a64c2a951c75525454b3e30592cea5670d4495952b586a24ad295cc6612571)) (q (ReplayFast.packedGroup 6 0x515c706803d01b20734399872b037e071c18b80ad1cbe11f472585c705d21ebc3c380df02ee05d429a85291c9236741459345027e145c2be8b3c815b0c5c16394571c1a00f405682e90f4e1ebc3e7878701be25dc47e860705160a0435c8e491c820c2413486490fba19c2303c2c701b2181c72584751cae513c148870928ce0892303c2e90f5e1dd418b8e0d007a516c3034977862e383401e82e90f5e1dd41638e5b08f6392ca2d85c70c0f36746b0943b06c10c5e18b94531cb50c5e18b828b1c920a0472082c701b63834399872b0d72504c3d687ed0c0e397c23e84731c96395c2e386570ce21b8438694370629181e18b86070446398a303c11b062e1ae4706828b1c92504c3d387611ac223f43e782811c820b1ca2b89771cae0d2c32882690c0e11d41728e651c96518c71f46079c1a16d40fb86070806392c3d085cf1c9e0eec1b049778cae50cc33884ed0a8a118247ec5c70b864fca18bd4511c890b1ea2b8e0d007a02b419c82c71cbe0ba43d7878701ca0c5c72487090516391415f82c5182e19b447e431792ee515c17487a70f9e383401e87af0f0e039c0728317288a399430387ab10a602b469f8337065a0c2418786290ea6516472282811c82098c327864b01fa0a9c3ed8bc30c6a1e92a2cd45705d2383401e87af0f0e0394056833706720afc5f74977a8ae0ba43d387cf1c1a00f43d7878701ce0394a228e6528b239240b98d9d28b625daa2cc0ad05160a147228e41057e099aa22c2c71cbe170c38288fca8730c241878c4691fb3584706803d28ae0ba43d7878701ca039c3d387cf015a048c0928e451cb60a2c14086b91c92390433883090c9209a218bce0d007a515c17487af0f0e03942d785bb0b6a392c73183611ac20f040928e5a858f515c706803d1ac20ba43d7878701ce03940bb8123058d0ba6a098e0c858f39241458e44815b02b41749458815b23f418b8e4b0b8a367470680ad1cc616d4163803d04121ebc3ba945703ee518c71f836100ea3584a1d81251cb60eec727834700a61da247ece650816367218bcd9d062e10447324317a8720ba616380d9066e06fc0e3830728ba3904a2f8d9d032e05cc5b082e51c7e0904a2e8e41058e03640df81c7060e517c0cb83371b3a05cc5b082e505d20ce45ad82611c1a02b473185b5007a08243d687ed062e23f45a887a703ee34fc1968e650c0e1b943d085cb0b9a5112a31c3370c2a4cec008823aa8bf5174720946305ca517aa31c2c701b20c1ca2e82911c1a02b473185b5007a08243d687ed066e0c4461580db28c30b6c574545f847e38faa2ec0ad05020892a2dc5c724912ede6ce82491cc90b1e6ed828d058d2b265db82c315910b1e11280ad858e515c706803d28b602b407387850f5a504a056d45b1c1a02b42dd8e4b0b5e49246ce809914bd516e70680ad0b723994163945b28ba1c143838e5f02ee3922a2ec16d0e5606fc29f8e5f28be15fc2ab545b9c1a02b42dd8e4b0b5e0b1c06c945b28ba0c940df81c72492065aa2ece0d0b76392c2d782c701b207340df945d156a0d841e08140a8b7383405685b91cca16ec72585af058e1c1472f847928c6396a056ce0d058e00f410487af0f5a1fb42df945b015a51843ee8317064e39223eec7dd1c9205cc0bb8d9d1cbe1c1492493f39cca25de2018e4a8fbb1c2429f8e5e815b1e1ca2b8e0d007a07dc69f8337065a0ce407280e703b232046158bc917ea25dc335814d01fa31fc9f987dd036e02b40558768a8b73834163803d04121ebc3c394570dc25184073945b066e0ce46158bf5061a098472482851c8151862df8e0d058e00f410487ad0fbe1ebc3c3945728ce392ca2f8e5b28a6037c9249460a8cf16fc23d84751cb6395c35a94658cae19c2a2ec5bf28a6517472d546387820d82a30cd9d0b7e0b1c06d81731c920a2c722945f1cb611bc72b86570ce21a4c166545f858e16fca2ec6b50ce2167432b8e5708ea392c1e08602a8b73834163803d04121ebc3c387a70f9e515c07280e728b636740b98e4905160a147228e41024e099c72d82c30d6a31faa2dc33718560c34a2cc2451c91515e05f80bd1cae513c7205455878217041b05453824a3582a28c1231ac1513e19b8339289b0354330827ca897184c31754418b824922163cddb058e51041228d9ca883376ca2594411cc9512e12382c7858e0a1c7205449808e0d9a303c6090c0e38faa21c8530c51394e001800504661f4c13442c79c1a35840198e49058e08fc1248e3f1cca0b942dc860904121e9c3d687bd0f9e1fb4967823306220c4c729800b02da1b8437382691cbe194472b85070aa90b1e6b08d9d058e0cdc6ce8d61016e2932a20c4111c961704a2042c79c1a00cc7248223040a39143d687df058e1a4c35a82cd0256396a163ce0d006608143d588530f5a1f7c1728e3f05d20b9c19c82c72886511e64b82c317f9510e70682411606399407985b90c0e18a41868b74858f34fc1969443059a0b1c33b874b288e02dc51654478c6a511612a87cd108d510e196811f025251141618bcf288629a2a22c32d06722edc51f9443814e4b143e4879aa88310449a48e4a8c0f0cdc30286070476023c729543f85ca1824973477d8efa1eaaa1ec6430bed50ee1c880b700e150e61238e48a86f0b941208e3ea86b0394941820aa867120c2498e4f2863) (ReplayFast.packedGroup 6 0x1ebc3c38659050209f474d801300424dec0b680a0a86b08fc735537b817e037c95bc1231ad92b1e16082c5158d020e19b8082a4b33c7403e4f5180a201b277dc2871df53c2e22385f09df73beca278f0b1b260ea4201824926f53c7610782249e173bec020820b0f5e2014a278f0b1b7611d41d4835e9e170104105944f1e16100c1248f3a9e171ebc3c38337067202fc23a80e702da196413e8f07802600840504efb840e35b46d68efb04923bd277fc3370c2a020a77dc07d0ba20edc3d48765251d3bbe3d387af0f521d843ba8765102b0edc40a4ed1874a4f5a764c5cf0c863b22163c7af0eea0b1a764c39d0be13af603592f10be13a5634c85f29d13049c0724e7985ca394a6dbcda11cc636da737c5cf0be1205602985cf1029392e43794129ab300f47258d58815b195c97b407d815a088403e4e6597e20b0c6324e338b4608ea715c6b50c05388e19b83392865384695b835e9b3b01d403b8e6b1cc63b5a6b2c03506be4adc03541fb806a201c40087770eca01b416192e880fb07ec03e822d845a16d42d98e1c845b3bbc2dd8e3680fb07ec0568d6500fa08b47778e111b3938563ed877a9c23087c0564d9d9d5e01046ce8f0b04121e9c3d787ad0f7a1f3c3ba87ed1b12014c1cc806d249e01ac7008287051e3a547648241049239e46e582e501324b9c188858b057e0992116c0ad03f601f46b28d9d045a1a4c2e1866b0cca38547688f1d1c2138566ce833924b207fc6bd8e150b9216b430982491df538662cd862e9c2b01041048d7b0f5235cc3b283b125d108b605681fb1b3a39941164e11815a36740fd8ed10b9e0ce410387a70ec218bc2cd8613043a3b5c025841706e508b605681fb00fa08b46bbc8fd109d08b605681fb00fa36741168ed10b9e17c46b68033015a07ec03e82070f5e1dd43d387611b3a3b442e78d769bdb030c3af460d8b8618326c2c0331ad908b605681fb00fa35946ce804104121ebc3d688050fda0d7c6c28f511cde08b46f68287051e18dc7448ebd1e0e0b9429f853d062908b62e1847508fa3bfc7838657045936162e78d850be1375e382862e9b0b02b40fd8d6500fa173c02082090f5e1dd43d387611aee18dc2008d849aef014c035843b06e51b2607f93eb07ab49f4098407d9aca367419c8e1d1c6e388c1a2839700fa3844364880f0ec21ddc3ff83d51bae0a3431b8e151c66357401a885708ee14c4238942927ae38bc71582c3058a195c97e8bf109aa2fea364cd651c3a01f471b8d9d1c460e5c3648dd7007e0f5440387771bae36747118d5d27ae048c10f8e148d93359470e807d1c6e384436486371c651b263648d9d1c460e5c2e78d77100e1ddc6ae8053102938466ce8e231c6e0e5c424884d0ec220141ea8dd70c6e38cc6bbcd9d1c460ce492c81ff0b861b241af847107ea103c7158e271b32195c0658613010a010c2d6802b009635da364c0351ab918de2e187050c1b19c42d1862e87ab00fc1af847508fa38ac719865705cf170c116c7050ce101f616e86931b3a388c71b86231c2a19946ae83970b9e0d1401a805310e650a40918849109a375c3b087cf0eea0a1c147837306ea01ac7088e190152120c0fe92fd1c56194406187a104d21d7c31b822d07aa1b24173809700fa18326bdc0411af608229ebc05300d9493e01e812328093d461218e631df736cc1fc8efa9af71ea43b294289acb367419b83391aca35ec7a8924f27ae006ca19c65904f94f5e9278d9d066e0ce410e859d04fa03249eb8ed11c3a379c1408207007a3a6c3d787751ada4fce029812300d94f5e19b8339043a167413e80c9289e100c9bdce391e76381c020820b08ea4d9a927ce8308063a5a7a8cd9d1ccb39947688f1d874a35b2732cd9d072e0ec46b94d7b9dde3c2c71b8e950082513c1438f351c0211d410487af100a0e4c1af4d659aca3bbc71b8f5d1b1235ec2088dca9af735ec1fb8f1c8107020c11d4d7b9b3a3c2c1cc805300820ce46bd8209001e1e9c10e87611aed35ee0428d9d1e160e640298041043e082475787af0eea01b4091840d014238040c98f509aef166c2e492ab082a0dca6b2ce6526f635b46c683f71aee398c6bd86091ac935ee1fb8d7727ae192432883391af610342088d85249e354a9ebc041068a4f5c0fe89770f3d4f5e6ce85cf1ae54dee6ae8e659b3a399476884031e1d39967328e1d080638e2927c507010a119c1f4801b1d1b166c10e4e658b9e0e94029803304121e9c3d787a90ec21dd43b28815902a01ac21d85f09cc70cdc72fc61f011e08ea0fdc5c703f5396e019820a9caf4de42f84e4f801e49da725c0330062375a0fdc1fb015939261ba858908ad39162da937b041539062b080af036d38fe4fc82c113f9383605e943483f7367419b873d03a20ce4213880906c2003c0088013005a011c022821d0b3616742fd823b07ce09f470683f31be23bec7388d771c4e3a341a381fb00ea014c05e8ddb282538366e58d931b66368c6db8d531b3236841a381fd017a014c03d820b1bb71da43d74ca3a7ae493c651843114e9367619c8d618bce017c10e4d3f807a048ca1a4c178c264a9a5dbc019014125de3d88208815b02b4725840508062eda056c0ad2686376a47ec7b1040d1f769c6817e8c0f04ac036436fa6ce082218bc5cf06dd0ba628392a6858f02dc03540ad858e))) (q (q (ReplayFast.packedGroup 6 0x36d40288e69a66a367a731c0411b35394e2b285691bf7184c1f1470b8ac61594385854c9beb16cc2b38569285236d499a8d9f0ba217cc6f8c3b11aad378e3ac854b27f5377e5ce8521172d375e36e816906052ba6187830d15d137163a486c326d936ee02f93149b6f0c747f94dab85aa0ae26d1c3ad0b663a526d0c0cf25ed364e2ed838a8f03204c3c04d6b8da214426a7c17302e1350630983e69a73187c1f44c478b623b249bc8208988b046c2764c3f85ba13ca615c54d02be155a5ffc54d0aae2fd60af851897df13cc34184ea9793102c7cd4bc38b9e0e94029837294a717449e548538b9e0e942f947eb876e4a3a3e0c68f27e11e7e10483150fd61eaa3cdc23502ca0bf2314c0c304d218a4104400b8f36161410387a70f7a1f3c005479b84ca394c3ea87ad04091b9601e82e5017a08cc3e087bd0faa1e9c1348585041118566d18615051e36aa35bc209042a193e93a87a88c2b0a3402085bb04121e9c3de87cf0c9e36847318db724de01f439981c71b4e0a5435b82670c9219446dd930b0a2e0fdc6e885c30c2a375a35bc20100fa002406182151b7617242e883530cae372c2df85ad07ee18546e8464f80fa0b94327800b84ca098c2c5800b0465193e14682951b4d192e3a78505867e08c6a1d869e80e701cc11885048c531f3c3d34505848a36b2118c0731d5e09141188d9287a7008411d4231845a08c46d1432da69609863bc87f0846302f42dd804104620a2c6d3423180fa0a5410487a724de1f3c1338589042a01446a9421383ba4e3a0b8d42b01cd020e061808282af16ec02082088107194422c40739d5e08b40398eb71b56020c2018ecc8107378c02085bb1cfe02f410487a70f5e20146b58eff1cd20d1403e81f900a21d7c03d8ebf0c26020c1d5835e810711d423e8ec105d23b12039ceaf045a020c6d68da31b2601042dd80bd04121e9c3d787ad0f561ea43d887cf0f0e1fb44298765052201cc13485890c92055c6e881710d261ae435b8dbf280e372a0b8c5c305ce19c46e286e102ee0c520abc7cf0f7a34e40ab83f71b6d01ce05e82e51b6e01cc073847508fa11ec6dd8dc51b7e195c35c82e707ee3742039c2e51b6e368405e8345067205dc18683091b8a0fdc6e8870517fe2f44130807d03f20cdc10982110f3e1d7c30280730475020e757822d0106379c01e8e831a920a441248ef50b7208243d387af0f5a1eac3de87cf0f0e214ca1a81578fda0af405e807d065a0b94304817104d2098c11882330dca1b8c325829b049e093403c88430f3606dc0ec8156862704940364171817a01f419682e50c1208c4119826906260c541318629049e093403c864b0c9e1d4c0b8829b1105020e14880830806092474b4083808216ec10487ab10a61eb43f687a70f9e1ef43d8808307a6141411f8dde8a0b0b942828231045e162c3b5c00b04d1141617283450492381c30485050466002c131450580fa084c14e829b049a093c1728d3b03f20cb430482330f3e01e432785050c520c4c18a875303ba220a282c2e50ed60c443a4807d04260a7414d824d049e0b949678df11a7607e419b832d0c121b9c37182330f3e37ec42180790ca21fbc0db8df50a0a079c2838a528ed70cdc18782491c0e189c618415785ca1fb418881e30e920d0c3fc87f1036e1e8c06080790d86055a1e9c0410b7608243d687ed0f4e1f3c3de807d017a11d423e83d305ca098c96782690b1619241188233049a01e4201876a8f370cdc06f830f28c11dae3cd82dd0ed619c23cdc5930b863d5c79182e91e751dae15e86e1062a036c0b88f351a9e1c146a843d3847e11ec23e84751ce639dc73a86570d720f4c3388705080639ea1e9c5930b860ba473d83f71ce1020e2dd8041288a513c10480bd068a01f40fc832d06721e9c3d78787100a039c072835f02e205bc0bb8bc306122fd45e4829b04c2084c10887a10ebe18141e980ab01061dac6a0879a97871f3c15e807d03f20cdc196833917de2f0c615826905360a74108830f0ca2193c3af8c4701560b7462284d10e9e1a7c43f886918821fbc0db85011a9e151461f544f817a0af42dd804100fa0cdc19c82e504122fbc61587af053a1e1c40280e701ca0d7c16e8171188a13449bd54458b76010419b94451bbe0b9410487af100a0d7c16e8223188a310c2f68e00a88b398c77f8df107ee381aa1dc7fb10d550de13487d70f3d4dee3a792b78d3e21ac3fd83429e6b01f419b832d053606dc3fc82db15d22bcc797c74f06853bee2c985a30ce13ba612282909dc70c34615422d845a3abe6cc8e1d0806092471c4e2382460ec498e422da89e388c2d7822d0b7616e476e8ef505020a1c32c8e9b1bce00f4a1d94130f5e1e1c757847308de3ba4a1b8ee29d5f4adc0724e23a89e3bec143937b0082388c6dd8d93017e11d41408da704121ebc3c380e50246354a711d4451c46513c79a8475017e01041408eaf04121ebc3c380e502463622711cf2f289e515ca1d804104121ebc3c380e702da3c1c711545788f611d435a8f289e5f513ca2b847508fa3cbc2df86590ce21c142018f3aa8af010419b8339287608243d78787100a039c1af816d07223c1c13e94538b3a1654301545186be1d9e3b38456a88b09242018e06a87702ec71154378e0a1ad4338537b850e36b46f3803d289e3b7419b83390412) (ReplayFast.packedGroup 6 0x391c1f58ddd04c202940188d74814b029496442618ba216042e485670aca15a499a8387257a390c6b183910776006c05e8123289e4c7423a84631cb102961f58ddd0ba2173c72385810b92159c2b482090f5e1dd405293351ac6048ca1e40a58ba2173c723858104121ea43b287ad0fbe1ebc3ba87870f4e1f3c1f5930f1bba16242b185670ab2352c74580bd04d2099c14b87d10246037c98384eb029a1a4c1c885f7059a01c4927875306120774052826106810fae0e78737056e17442e785810b924b241f5811b0fa200cc10487af0eea50f472883b700da012c10e543d8ace15a41c392bd0722012c03647d18ace15a46ba93351ac50fae2e785eb01b24b242b18567260e13ac34983910fa20faca1e80410066513c1dd8d74a87b0e442c082090f521d94a1e4e478ace15a475093351c8d39a62b385691cd14b262b385692591501e98280770aca1f446cd8c1726864db47148e2107ea38d293ac28726093bf635c945892ef1ddc40747d1a60a37343e889770d264d0ca2785b50be6213c3d88209006635c24bbc7d10d2601dc6e6856512ee305c02085b504121ea43b285f31dfa4db41fa94068fa337342da93051cfe01dc2b287d1008225dc1048c170f5e20141af936d28be11c4743c3ed1e351f46a2e93051b9a4d0c2da8e7f289e3b84726828d1d3e0a1c743865101860a5413387d10faa49d43d6821500020822a30c03300a25012a2ed3051cfe159c2b4933528c251749a18ee0a8bb15a42b3933528c25174982807728c64d0c6d85463a6863a7c9a18ed50aca305c76d8dcd0ac6159c9b68eed09ee518c77383c709d1518e2b385650d32121468c54619b9a16d49828e7f00ee159402089770412305c3d78775100a0d7c9b6945f08e211b47848f45260e046c9eb8d86a8bf3ccc1fa8f14a8bb0a3498254378b8a49fa982c0771b2e4c147059437273e37aaa1bc565182e0fb46f9530580ee365c2b2856907e24ad46f952e38aca15a495a4f558ace15a47aa8c9e9d330e841cb8ee6858f030c328943680ef01dc72982c68e17288450c843714450b1e2058e3d00ee3734385840b058d0fae2b385690ba2173ca2f42c787d600e46c89461058e082a1f5c39107d60e74789475f80a221b2385ce5300ed09963e7826484ff121475040778e164c1403b83ff04fe373403b85b11c5208246e6875f1af139ce2428e728ebf1ea43b28efd069316c43f5427f807200bc6af407780ee3c9a106c651052a099a03bc077069239fc79f8dcd25c609fc71e8e9903ee00e410680c30f4e51743af54618ace15a4029805128bf3c4c99a8e66a8bb087c6c880511ccd4b8e73f8f3f1b9a159c2b48eb5050e38f474c81f70072083406186510f4e1d7c3e78267052a399c99a8f1300a636420cac1950ac6159497141fb876207ea9f8c5d10be14c163859315080a0fcc76d52c98ba2173c74bce0f266a3892727c1eb0eaa0d0c95293309bff158c0e081c90aca4c126f7c5630aca3a5c384854c8713393c1c4470b9bde37cc0e081c901264b240cb870b07fe382a6f7d3f11bfd37762b385690ba2173c6ee93351bdd4fc620493f0a8b304f49834efd8ace15a42e885cf1caa4cd477e54578d2650a2a27c5670ad217442e794459c9a4cd476a5435874a35c2a15c5670ad2397499a8f04a7e33c6ca15931527e150ae1ff8f5aa80f159c2b485d10b9e398499a8f08a7e30fe47764dff9bfe0ff46f9420d8b6a08329f7c4f701054e3e17292ce9ec31a6c43187a49eab158c2b38cb7086e32e22a9c5630aca1c142a94f219eaa158c2b38f2119fd3d562b185671de53a5ea2d8563038207242b293431d2d3ce62b185670ada33ea1b9c0550baa0dca790c4b71a193bce26793ee9c0b10e45474dcd9b9a3c841f88e051d7e3ce2702cf6126da3d546e68f2109ee4e3c23984711c0a4d0c779538f8ac615942b48d0319aa10e4545537d812607040e4856501b205d40cc84f708e62e5a9b6c5630aca1c142a653158b8a4d22982c54f0e16065a6e6c5650ad24c1495a8dcca60b4c147298f60a60b10449478ef2a5c71c242a852c98ac615942a752b9816e105c500528f8aca15a41f283e30022164c4044ff388862c827abd36b0dd53cd62b185651e693d262b385651ced0fae2b385650ad20e1c1c4859b00320faa79dc2b7057209c410c85ac9e6b2ca4595852315753b36057937c9ce7159c2b48e731d993c8e2b185670ad22c6c59a8437166d3bfe96480e09d9b158c2b3856919c2347421d8a969ce739cc21b844f14fd39ce2b3856919c610e454c4e71a6d61bb2731d40300e137d67a483b71b0537c634985630ace133c97149779b9a16cc6f88e711b8625dc7628df51cc60d7c40388010eca1ddc6e685670ad2355c76693351ce636d2766cd571b9a158c2b385691b3e174402885f100da01ac26784bd087633826face711b8625dc7628df51b993b162368e7f1b7937d61a28df5109a201442b8d5692ef37347388d97007e37c42d98dc308f625da73fc5670aca39fa738ce631ce125de1af8977100d39c66e68df10b6639c498386931bea213c4bbc9771b3539c67388d9a9d8311d46de8ebf8cae4c12738c2090f5e1dd47384e97832e153a73fc0cb08c539ee35c84ec9cef0d4c95c4e7390021d9440387770ffe1d8440a4e699cd236d2738c5670ad2046c6ab93d700da)) (q (ReplayFast.packedGroup 6 0xe8492484fb082e4a3c71492c9043e3a8a27dc3a5014a158c2b48bc319ae29f43b080b7089e21246cd85b50be11226234836f074a171c2f58077280e12249248dd4891317ac03b836f0b6211a47648849109e1d843d88bc3082e12249608d9a891316c497192c11c510dbe2e385eb06de01dc9248d5686df3afc6be85c7101201146ab8def251e361c9be8d788243377c5cc411d823a154c0908469072e17ac1b78077280e11662018dd486df00d423483970b660fac70893f2824311a41cb85b30bd6355c6af8077006e048208ec55308d20e5c2d985eb023a01041b78da9024201da1b7c11d008211a41cb85b30bd63bf4982812187d60dba08ec5531b3611a41cb80a50b6617ac03b803707d60d7c40087650be617c43a588070eee1ffc40987610ada02fc25485591a7a357c0298bc327ae0dd46b28633023a048424493eb0152217c43587910f4613ec32684588adb154c75f83a11b7a15b42c747d1903e217a2b6c5eb00ee00dc23483970b660fac1af88070eee00dc9f98d7c8aa711a41cb85b31d7e154c2b683eb007e0d7c40387b1041238b22c7c21f1d4915b61cb85eb260a501c73f84031e7d154e2018469072e16cc2b2858f07d600fc05f835f0ffe201c40987890f62039c104816d1c7a305c2a9856c8b1f0e5c2d985630ace17aca038e3d008208246bd87af0d261dd4276811b27ae36422b6ce291c6a15b49f782851c2515b671a81771c35115666c8e051a150e862f58455074239749828efd0449115623483eb08aa39342d983970fd60d7c40387770ada0fac23484551c9a0e5c3f585b306be20043b283a11cba046ca2b93068adb4f5c6b144f78236388a22acebf1cb231141f580d908d215942b48d6300624a3c72a841707ae33542d884f71cce39849cf8dfe87af014c1a380a50ace15942b48417133a334c66a8bc308aa203c405800d07ae163a1d0c469039e07042f584a9074215b46a580d907d6358c0a087d09a97159c2b48077260a367c73f92e31cb239542428417193d31162b38565017e02f472c8e771c851fae0208e0e8adb15b4234836b0bd612a41e1456d8ada516c6cf456d8fd6395423485eb00ee0fac622856d1cc131162f5807701b2024c6228dff1ccd31162f5807707d611a42b38ebf1cb212143218cfc8fd711a4254836b0bd64a3c1e1456d8ac615a420b856d19ad0fae75f8e0d007a16d41f584690ac6159c3f58ee11ae211bc1d282091dce1ebc6a587750d7231149eb47eb9d7e00f42da85630ace11ec23a83971e5a35f43f582090d721ebc2768775252d38367068e519d7e38b23f5cea501b235f498787ea9c1b0fac23a8e209a9703641b585630ace17ac98783c709d51fae98381230d2621ca1f5c4691bde0faa3b7c7eb1c790fae7068ebf1a9611cc7168d7d00660e94029876f00da046c09183eb1d491dbe3b787611786105c9478f149a9738340528e351b0e16d401983a51a961dbc3bb8761109e2f0c21785f09a97361c0298d4b1e0201b2706cebf1c1a11e42398f2c9c1b3ccc2378f449a973ab46c38d3f80624fca3f5c0b7082e190c541446988d213c23e8c125161513c62b385691d2d11a62f58469260a13c473f8d4a89e30d2c23485eb00ee39a4278945b1a7d13c623484f10bd61f442da80a50ace15a41d88857280e20043b28e0d266a1fac7894e0d8fa216d405287eb1ccd34fe2b38569288913c62f580771cd24c142b185670aca15a473f8d4b09e24cd469f8ed508e23c847844d3f8bd64d0c98244f18bd64c1473f8d4b00ee39a42b1856528b639342388f211cc111a62b385691c1a50ac2348ebf1a9611d423984f1266a39341dd85c7071113c676a8def1e1111a62348e0d28561f4469f84f1043e391a711c693260d11a605f80bd08d2352c3308e2289e339443e880330b6a08243d487650f5e20142b185671a7e50b4723811b1e920e4435c84f09e9302942b1856706be17cc7268693077613c2780c11b07d538363e880330b6a04947808e0d1c463d246a580bf28594b262da8d3f0012493a780c46f1e01395e72b820888d3159c2b280bb017e11a46a54e89807a082273dc0bf08de3a22711c5670ad2388a1f5c5630ace39ea052c5cf0ba217241f5942b2592513ca1e8e51043e0292a1ec5670ad20eec1c352c98b9e1744a1e92c908ea3c02964d43d007e16041d4835f100e1ec410492c8a8bb02f4133543d8b9e17441f5942b014a17ac95ecefd26090fae2e785d107d63c0675f8d4a9d171dc43c14ddd807a03921f5c3eb014a173c2e88581051a4b246ee803d017e50b409287d087d7173c2e88ebf07d6352c236944e87d7173c2e885eb1d7e352c237807728b639a2052c5cf0ba217ac052942b07d601dc7348e8b1a963c04236945b289d3c062e885cf1c8e17ac052942b0d321cdc39486bf1e013c860c9854e9e03073c0e08f21028e2cba745c5eb07d639fc9824e239d164cd472143eb839e070405280d90286173c2e8942b1c8e049c39b85eb0e521afc34c8563168e159c59c84ab165d02962e885cf1c8e16042b18567014a3d243e883eb01b2048c9878d4b09d6388ca2783bb072217442e787d100621604964945b041236d43d780b70eea01c2711c0bf08ea388a6a5c5670ad2396499a8f0087d702942f59274859b158c2b380d9261e13b2130c5630ace13aa052c5d10b9e) (q (ReplayFast.packedGroup 6 0x3d260ff8203056904c67a48130a83713249fb847f10362082711d41f0d8a0c3443886ec908b157c71186c3105a2112a03c5d70c05500e019929b1cb518ce31e8632a7fb09d418053f38e861a7a86fd0df08da432a9f7c5ed1cd14f9602180f8a7c70d4c1a7849ea683180435f427184e20ada734c2c11cd144c613893568e23130c0f280db26824c8a352d131073244b2350c6a50e221a829eec30b0d8a1bb29ecc1df14294b2625292c9093d4f0e37687998f3205fa9e0c42b19b54e8e06d8136a72f0b3c9b853258a924c929c5c3d50d3d4df6010801b01694dc61369288a6d3045c15d5363820a12324bbc053286225dc035535f8e8e14cc2b7534ba61e33342638d10a61f13442648cae984b0b1415f8c24a593044423352c184da36da952c1c30575359607e8d648ec71dc43b152978a2e14440b192f6891f19d42475285a6164b5293ec5450a2d488e99a83c69d5b488c756512387620e9489145cf8b9e3912739c0531ce639ba93ac0c70231398e0198e62a4cf05a40b08466a4cb00cc72d83a500a64a6a92ac13524fa1a7a7f2c11705713f8626b86be9eab00cc01c8f788f57510c3d541a5837612920c2c1bb0afd060e0ee830f106d04de0c181a3030904ce09b81a502653d260d4817e9e8b34cc5a484b71a453ce66318c09057e2c4a79acd1118fa0b0460a4f138e9e3c4a799c4b9098a2c9a789c1e326bd3c26897902707f244e272cce59225e10148134ebb9d762d2468884c31a653c065828c93098631fa770c1690609399e7339139225e0fd48a447b38f6617c2551ca83085a2a8a764cc7108723242762d43b0d453aee75d8b4509822cb275dc4cf0992342a756cff524aa3f5a74cce3d27c53a5e0188f8e8ffb4cc495287fc9ce74bc4035479583b21e52734c6770d45399e733912b07f64492733c3f7081a44da730c15d0601397672e912507fe406272ec41107ee407272cc40308164062406c1ff1019019e019806687d71d241f542c786960b1a314c6510c51368675f8da0911312ac44446c9897a1b2213cc5a904f10dfe343837e8c2b08b430a4e558072311a6a7c0391a9d35ee2d98d7a9c9b1d1c9e04e4383c24e2a43ec4b510f9347e2eb8d1e8ecf4ca43b34da38ba2368a720c3351c8138f626793e49c6b05549b14e238a524a12432c52910c92e2e0898b8a9b57042c6d54e138d0e506a708c30d27f9383e0f793d89c1b07749a54e0583de4e5a42bc1f126d10d161a288568ffb1d543fe4df18aca499a6efcddf1be225cc184891c9be30c2c18788f89bbf25544c3830d11f536f628383e886ff16ac2d4926d00560dfc2524da58a3a4e8a6cfc68f2785361e2eb85d90e7d359e2e0927e9acb19dc1524d6382be14526a5c1ef0af134f669e83ab073e47da69ecfe107263f5a68fc60f0b7a16b266bc05903a9311621e8441087e2a8a5c5c217057126764e78b8b133a0e747ed4b8b9716273e1d589ce971726747e849cf876e0e7c8fd499d87520e4c7f24067a806019a30ac6151b59239e0f1813091cb07fc1a785e70d9921ce47288e70b59202e0ee81e703c627d2400c9cf096e279a3f5c55b0abe347a3b3d265168e49942588d1e8c9b187c047854907d118ce31d85ac8b1f19643384503811a142c1f444178da609b418e830103860aca1f5c52b0d864f1c9ee88790346140a1b7c1dd26e10d1e16082bf168d04760e081c90bd604741a3836f082e370c03b80d907d637bc0cc85eb00ee3d140ba85630ad22e645c584371735105e1a38ebf082e163c6f78f328b1f39cc234456d92ee01a22a9ce5308163d6a20bc469082e11ac2428f38882f146c1b78ebf023a07040e485eb1b7a01dc06c83eb033203640e781c1028235f40928f3486df516c1a3c11d08d215942b485eb1d320dbc20b8077280e0d1c6e18f4f07ee0e8695a8f18868f154c2f58417260a39fc03b836f0b6604742348e99068e36946de8d9b1d8a19440618485008251421a3c5530bd6105c9828e7f023a11a41b7836b07920e842348e99068e15b47098e2d0b1e121432880c308da1d9a2b6c5eb260a16cc020856d0ffe201c40088130eee1d94a14863327ae35f46b38485284918ce2578f548adb158c2b2835f1e4215b21d0c5b308d23a641a385630ace0e846f89429109a20142c7804106be130c2588cb68b1f357c716846d10ad15b623684771e65154e2f5841724e912261838196882f0dbc1f5811d08d23a642d9803f06be20043b288070eee1ffc1b585630ace17ac1e48417091213ee65484b7195912263b0803f0b66047423488151b05105e06c811d0382073c0a0846906d617ac1e483eb1d322c2a1b7c36f1d7e3b821ebc0bf285d0dbe1b78469023a3b9c24283eb1d32159c65483a188d20dac2f583c286df047477384690bd64c147108e7f1dc212142da8ee708d23a641b585630ace17ac6b883c9006632dc65484c3098221ca08ec4690bd604741b783a11df20f5ca1a940687af0dbc08e83a11df238842da8ebf1dc20fac05f803d07ae36c46a78ebb0e0e105c0b8c03d02e1105e2b1856502da05d42a88eec87af04741b78e21007a3afc77080bf07d60e8477c85b508d2159460b8edb1ae23afc1eb8ee0874304741b785650ad217ac1d080771b620fc495a8eda874304741b78e210b6a11a4764884f0f623a221b7c48906de171c1f58469074a) (ReplayFast.packedGroup 6 0x15fa074c5bb08ea0f5a071c0e9000a038a0fbc1f700a2376c102550f8bae38aaa86c5c50c5d51c61a79470a9332dbc614830d18e92ece1858bb298a33144a4c5505999631841878b8290fb147443e54f7846a54122f0c6190bc153062dd94f6930b1d344c2544783c253029e9c74b288d49f6368927c84e31a241384d65858635929cac6dd272944c63449130926b1b5c49a53258da24c927f2c68f1fc9384e0888e1286470c8c9e9550b8e0e0a4258ccb191655542620583f1208951c62ef85ac99b7336c201840b07e24172779cef30806102c8204ef3a35a10148274b2f87e2468a3b3c7671de62cbc6864801a8e220044785471a8e223a425e89c6a8e3133c25a88729de73bcca385207939a277422989baa0ef185c1f14cdb99b60fcc202920699b7419c1f69076963310dc66d84cf1631477e1d491deaa0f1cbc39a84a703861452681c52d0a72340aa33d4672a0154160b294bca66f4a5c6a0802125ee4cdaa81c4c5097233f2a80cb7b085e2e1242dc85b29bd53fe4b78309122d18fe136932a8bc3178431f413181b604c2a44c40b07e241c23cac40b0f2947b6a4491ec90b7216c32354fd8cd613ca9b3c1570b7601049b354fb8ba20d2298ec0bf08ea4c72a7cc3ed08063faaa7bc5b70b66452aa7ac5b50b7216ec90d54f387da45baa78c4b9098a26ca65bccb709622c4274cc3091d3110f621e843f13c553bea778fcd07523f02a77c3b707564752a76c2c115bd539e02894e6a9d749041db8ff6a9d316e42d89142a9cf16e443654e5a12a048c88652ad88324ab2a71d0c50246469aa5ad269028d198633094b4a9c300f47bf54cd8b720822987c70905213cce666930f162525467998950a90f19bc3338632a8cf10fc2158b92a55f13749574f01999a0b046044e99829a084a5f9c2c317e532a682783f323712d7e161944295632ac45af4c2383c60b14a6f4ae584460a4246dcf0128ce236a231c74f299a0d0a067c0cf08c52ac61628ab092a3521c6548cb1096232ea1a3c34718460b1457248d391a625425a3ce991c7a2c4459584c5168d537e3a9834291b7537c58048d391a60b1446d42a38cee0a8aa0dc0db2835308661082bf1689537e2608afa8c8f1d4c32354dd824a42a2597ccff096e2cbaa6dc7530c8e216c96354d9802a009c10194baa9af1d3c3498677068e4ada994cef3265251c6a388b2a9e770b3c7a48f3aa9270f1ca4983cca9ab17b432354d3a9a610041f791cca9a7478c1f691d2a9a30d3c1a683c8a99f0d3c1a683c498a33144185830f16cd31466288309175d1e66362814d0ddf1e643774b5f96be0afc5614c23868e308a4a8c95111e5315e62b830b061e2daa62bcbb50612315aa4fc1f10e4e13642bf52dda98a29aa39dc73d0e76186411d949f010e075242cc1a905e520ee26085331075034e96e80d310b2104c2079206a99b50ec350421580aa0852977c54125dd5316a628a15061a2932a65c627282d53261bb84a6a98f1e2442749858e9e2612684c5430a5a14fc68454c586160c3c50954c3886233baa60c1e303b22852a5fc60f0c5d52f618c8302a97703e4148425b844e096aa5cc62d0b5952de42886e8a75b13749d654b581aa119aa59c0f325fd51b63978735063238fe136946d060106960d2857e9497292c71f82c5058628fa525ca69141a0afc52554b1837215f2a57c38300c152b60f7857ea957189c5074e3d82363a6471e84d1099232b2a54c01500460282a53c37b00c12ede0078bb6a94b06ec15c4c95864a03bc0cb4ab1956a0b0455848d391b60b0446949858e8632524a8c985057e2542a51c31904da1e6aa50c2350121527e0459484a93b13cc946549b8e9e0cfaa4ccb73185e0c3464a40cb819603e25b1c30b16c53d167a2949b29322d12a4dc4cf097a3472a4cc4b5166d525e24983c6a92b177c1c7549386ee13b2a48c3f92195511e3a6874f19212b9e57382c1160530966129446a53700cc94d8204a2db014c028916ca91f318c66682c51625523633a86771835522e5c593f4a85f157ca175489a9120eb41dc8fc0a91347541d78fcca3db47b48e883b11f9132a626484bd1951521e5858b0d095e2c52799cf33097613442638cfe9e673ccc59784ad1671521630c823a9b3f367c97254838b7e501a9a9c62726a54fb664c8b75061a30c2972d3ed25c909e65c58278a90316e4731547f8e9e1d4c666547d8b7a501aa3ac73d0e5e1cec3939474a44b48941cc92168103020403f81d4a8f7003c00880b4a8f301641c55477878e0f3426e838ea8eb4c0c10e47fd8a6a1ff2a39c47506894fce93493f300554c3607982db261951c625a8b26a8df09b46db946d83860ada71ece3d1a1a131c664546b804203e2a34cc690856316aa33c4cf099231ea730c2c31cc1518e16284c9288921fe291814f10fd517e41287f88f2b036c29f879487ab0f543514e618e86076426480db288524d618d82751cc1236e46d82c31269515e16d8144a7e703b409f513185a244c241bc1dd061e20dca1d93f2a8a30cd43a1853d0d8a507c42388710f9a1e4437682eb04b5513e2ce85a30c7d04c60ec8131067d511606d81e3061e150441b81318fea1fe43c687970261510e07e8677271550d60dd84a2a72b09d49ca53c38a824f0aa17c675283d0b1e0fe82c6a85b036c9c5542982ba0c6ca12c26d0601))))) (q (q (q (ReplayFast.packedGroup 6 0x156c212842306ee543c6c0807b197e3304a4f84d70c862c3c66188110d3e21844288667198a14f43744811857a0b0c9448c0480f701ec40895cc80f71654a878d81076e01ec6c74d818b2a0d8478f407b8cae196432483a910223b64742807b07e636ba408c59506c101ee2ae855f047e50dc76c8edf1cda030c22d881100f5263e2ae855b1b02576439a898f0cae57042518377037615fcabb498f8e6a4f8c31d92c906ee10644c785c724ee0054a38498f931e575c31955d99b02109c1bb8a9eaba7576477283b31de1263e2ae8d6f131d57262e38360a6173bdc7a6847b08da38249858f3c9e230d442e18f109b0315642ad8d81084a109c1a883db06ee0e04ae383612b9211dcae985ad087a15dc283943505cd574eaa686572ba557266c08425084e0ddcae384032b91574e32981cd09455726212842706ee0d841c083510ab23524ae982031c3e3a142dc95c91dbe1274286873eab9315742af86510186116c47e8818ab8f156c2e385c30b7e11dcae38ee51de20ecc3218cc70aee15fc0f88507162650d49a555c78b8e170c20184779dee3d3423684771e7a141c7ac4d818ab6571cae485c70b8616fcaeb8507083215dc6c083c3198e558eaed95631ded576e20186431de15726ae386570e6a4f8c31d863d2b9216b2aecc3a9074e3d1aaebc5c30b8e5756ae68f259e4a0fb477b55c78e6a571cae055c98e6a005440495c90aee52b42bf8545295206eca5f84a50832336aae4c55b2b55117645b88b52b92574c39a863308ba128aae9d5990e7e109434383db0b5957460d787132b6d573e1de836094fb111c53e55cd87e2100c76c55cb993a33642268a7caa7f1c9c392953eab9316742d083811e0556562af95519536111c6924a97ab2a2a5a781c6330842109c1ed81cb2aa216b26c0cd811dca0e4c7814d8187360e9c7694d6f9ade3b941d58d809adf0ed41d38d6eab8f1cbc20c940ba816128aae2c55b0879570e0e2841b0a315706250849f03961cd4213543587ae1a0ca1a55bfa71a0cfaa9bd5370b5956f62208a0687ab0b1426883d4ab77036c04c8d948f27157c2ae8c83295a2e7c18795bb0f261fcc70655bb8aba157c9548b33035e069c9778cf8ab730de431e8426ab6f0c3cadac09904252a7e2ae8a9f087e111c5394a9f8aba33042208a9eab67108421187352b63072c25355af838a1462ad6c6332b57278c22388beab53156c68ecd1d0abe156c2238a96ab4f1b4428c55a5998e111c53a53b38a22144c39793b2a6b705a49ad55a3a962157cac955a1887e2cdaacfcc5d08822982a58c75929613c7e78f83ed1de156762238cfcab371574ac854b18a8a52c493e55998daa1b642d65597887e11045475595888e34721abc55d0abe348c277875b0afa07bc1ab8cb514e22dfc1ee80990a7e371c9aa8dfc86af157c2208357143a14fc7754d239bb632ec21f8d22ab2732f421f8d2497ef0d442ae855f07aa0af416182c512f2320c5fb83db04e23cec34685ac99c3157c2ad856119c21384ac555919a5e2a862268aa087ab1c740d381b30e260f52762c4d909521c742ae81a70e26341c5948c79058a3b12786cf0d07263bc2ac7ccbf089a34a2ac6c55d0abe345c2238a94ab17327c21f8ce2ab1332d421f8d16ab0f135cabb5585a80e180c2ed8426ab0715742ad9576ab031cd420c84a6aaff0b0c9448c1caafb126c20d81d4aaf70eac6c54a8d9a16111c5465579802a009c07c546b802251aa21ec43d132533be2b0855b19de111c5405577997e55d62208a9caae7101c2058809008a371aab4c75b0aed4dbe187936e9e23184c2d64e3b87960d82305c4091ba50f661b092491c763c44ab48dd280f715842ae807b0c160f62ab8c7590aed55be042956d808a0282ab5c01b01f13c462af83bb1b1e3c440198976aad302dc6c75567880e3bdaab2c4031eb1558e2008f58aac30edc6b747ff816e1ffa03fc07f010a109218bc5610abe0c5aaafc2c52715557604280a0aab7194413355598d320ee42fb47ff805e01aa0fdc5d100a21ffc0fd926f2795099626f807080170a54102800b0f4e162c132555786721a1439f4d39811e34e2aaac05f2aa9554e0f88578a49b1c9c2135123a49a0872352d55322461a92aaac5e70715554e7cc8f8f072e3e42aa8c68b0949553e87390cb07ea435a32dc65f0cb61cfaaa6c6550ca61cfaaa5c1e72a79552695386db0c3e0c0a755c6c30a4e1ba2625cd210616312a401c0af10053a9e7558ea703a9551e0f8875925121364943857b0a8a1982aa2c5bd0c0519fe340867f0b59390e0f382bf2736390aa5cc62b2971550e08581f126660b641438142aa831a0ca9fc3771102072c213553d8cea4deaa9dc8630d3d123e07f84bd091d54e626a837707954f260f093c8a53b4a74a6f553780460fa2a9ac02725ed01c634184a480df01c4000806eaa671d6c2708576aa63170493b552f8bce0872a96c5e30e7d54ae6c38602aa53138c2bc552783ce0d02a92c10b027d4a0e01e82092506037aa91c223027d548690b8473241950562d485ab282a00aaa8ad5150841547e32b8460aa3b1674301551b8bb6180a351c5ed0d45546625689bcaa2f0e1ca8ac38d00b21092762cec506851ade15f86b686c7011c1b148598fea1fc43ed87e310b20a92a89c2d526ad544608e8dcc9bb707c427283d78eb6) (ReplayFast.packedGroup 6 0x32fc1bb839d09521324ae08b3d079650842f58143057a1bbc645439d8ab6157403d8163041a0c5c65f8377037a0e7426e95c1284250221cec55d034e156c1ce8c1d29ae322a1cec7c10cc20b3c94443178aba156c0b19575041b01ec0de857f09aa2a7c0b1c07b03a206f42ac81632a9a08342bf8e0f09aa135c2be854505ce19c42d785bf2bae5724058841b0a0e0e7418b841f9e3e3bdc0508383880a374a106c07b03a215640b1954d0ab608341c1842106a2107c24a849d087a571c781449d80f6058c106841f092a0e0c21085070d161a0c34781d10ab2553438e81a70e26156c24e80150b32279c4a38809078625fc2f582c10ddf0d0c374d43b0d3912761a88d811e0512267a1840108123b946e085c72689107e0b1807b041a0e0c21083db06a21a2c34181d10ab255342ad95c1083e137424486710b5a37c445f88e9122255e4a5495ba883f156cae4843d0b5a16fc1ce95a487071cb424e95c2841b07440e585590e7e08341a7838108360ddc2ad843d2bae5662106c4a70a1a10820b1c07b0396156c39a863d0c76107c25284a706a6195c0b184db09ae1ad450f839d132619b42d641638e6a01ec0e5841f094e195c1a9841d038a058c93e95d70ce1058e2ad95d72b5904d66108c9080f704d403d8d8b131e083426d86b502c6108c3778426841b083409a807b1b16263c6a495c909e6043470f81630846109cac086570a0e3c4461d41639c3e572403d820d0da2263c1a7849309320e0c37484192b9a14649d9816702c61c1478f802a8dd31b442ac84250dd21cfc38281c70a29387e09a95c49a93156c1bb8423084e56ac6a44d819e22171c61d4d4986a2521a1ecc5c707b23d7a106c13500f6263c10684db06ee108c213860d1a7635242e39345268619c432b95072b02142c2ab81bb064a065a6a4c3dd06a230ec28385572b0249b478f84030816027c6d74d3b8b3216ac3384c3b9e1a30ea106c13500f6362c4c795c91db20f6c10686a90d6a1bbc37488fd8b8618ba377c3dd07b60d44ae4855b083210f41ce8149198e3c34aed88fc841b572476c813500f6263c2ad84f3021a08346c094832b02183466385072ac5083603d8ed907ba0d4409a898f0ab2109c249849907061ba42e186710b561954aa681c71a9a352428a84750aae03c469d413580f6263c25485591c1e135426c84d72b9204d43778ed91c3e109c2498499041a1ba678686e89c3f0f741a895c908323604a41860d1e1a3c9433885af0b320c5c47ecf590a0e560478f926c862f100c7698ef11c3e0c5c47e880e9e4b10641a8871d034e06cc38985ab0cae1f04ac0926d1e3e576c5c28b131812036c161938a9e3f3cf477b8475080a38240218dd29db31094ae695d7297e3c926a8c541275e4bba377c13500f6263c26a95c909ae136470784a90e3a069c0d987130a8a52c42be81b924f6124c2138d811aa2111c5c28b130dde318a6a8ca1713fe296c377c0db2abd04d603d898f09aa572426b81350dde15142be81b924f6124c76c46ef931e01ec09a84d52b92135c2ac86ef0a3615f40df8d511b02553433885c31e1b1004ab34d518a7a3342377c98f00f604d426a95c909ae1bbc6a88ed9884e3604765cccd088e29e26a8c49908320d92377c98f00f6383c09a84d52b92135c26c85590dde109c24c84930dd208362e186712a9a35346a4847504191ba637485590e7e142461dd5651dd51bbeae48719035e069c3898d81170e2c546688c3b01b60c34a418ccd2bb61bba374cd490806354209ac4d52b92135ca58860d2ba901ee6c5898f0aba01ec09a8425084618ec1a783772b06135c50f86e91d3b56446614a1f8b8e49dc00a85ac8dd3135ca4184d9095220442ae86e89023204450f49d78bda3b2a09ac07b131e15742ad8351026a13541bb89d7084e18cc244c5c70b7e0f1a09ac07b2b92263c254855d026a560c26c848919861ba65878e6d0dd23302742c5bf0ce139b61628c5e8dd31574661871d0e32069c0d9871327161a7c06d8861170221440f7932d0afa19c4662851b0b7e576c3744d8b8c7a0e042134489931e04d46c08427070212226c0c41929060e7678683a9073a3b4a50fd57b1de11226244881187525582244c98f026a20442448ef09023263c09a83ab1b1612262df8602826b15742ad958680f7263c38e855d034e1c4c2ad865700f62044332855b0e2606cc0d3855d0e321c74244959b0ab61c4c0d981a70aba1c6438e84890cae19642548559026a3604106954d08321f0450f938b2b79287e50f82c517f30b0c5fc420d8cae1964324855d0abe01f46a68d431a76030c22d828d103235143eb820c9b03195c32c855d0ab2156c26c810d2b02553419c807d1a8634ec60e8295027a351209ac6570b2a156409a810d2b0255346a6847506c2352209ac55b0e2606cc0d3855d0e321c7424486590b2a168c25484f3026a56f250fc2bd25122b8c1608afe826b03642ae80db026a0af416282c325122fe209ac71d0aba069c0d987130d3e21a43c7813527920eac50f81ef06c24a9c92d8e9d0516065a408c4a909aa137426d8377167a34ac3e08d29183a0b0c34f886b0ff6537c64544898cb2168c2548cbf09b2135c5878cc310224e2c34f80d901b621845c088510cce07bc66292a724b614f424486ec80f719642ca898f09521c7438c855d0e26)) (q (ReplayFast.packedGroup 6 0x157c2a3862f02c61084aa8849d190e2e8cadb8a98893b157c22386270f022a220b1c07b0dfe1d6c2ba80e70cae16ac2d4872b0e4e1c8c2ac95c3084a142c1ee81d502c649a407a945682c7168c2ca862f0a8e195c38c855d035e069c0d987130abe058c24e87810f262cdc6438ba31a4a132418782c50f291e4e2d185950c5e195c32187eb0f2613242018ee48f27157c59d879315791fae32b85952686573c7018f4708de3cda3c0c4771e9a3cf49a1846f1c11058e2af8d0119fe33f463b8b95164e189c18782c51d9e0a2c75940e780f61bfc28d86570b5616a42ca859d0e4e1c8c39287190ab2069c22d83772b86109428583dd2b92058c96a84a324da039c3ad85472896180cae9845d195e2df46598c5b2bb64dba22ed5c92ba611dc20195db1e663b92073d5c90dfe16ac2d485a30b3a1cac39387230ab2156c2ab80e702924a04ae98cad198e332c313847681cf05b401686570cb219242af8b4701ee3a4c7958ee51bf202f423a84570f02039a0b1c6ff0e561ac42b881630aad116ead8842682c70ddcabe81ed09e501ee2ad816300f62a321ecc23f1bad0e762e385bf2ba5099ea09803d017a4b2a0b1c16307b211041ce84d507b201ec133439d8afe06ec0de92e108b652b41ec839d0a3601ec2ae8b7d1956316c2a295d11965116e22083d9873a01ec2ae855907b215fc0dd81bd037e2a2c22e85c70b7e575cae9850714de0ddcae0443d8aba135c68384d51956136459484a90e3a069c0d9871318f210f476243d989aa01ec1ec8a6e887b0b141db925487b301ec1ec439d80f615dc0b184d5073a29bc1ecc43f151d0e760b1857709aa01ec2208267888e32ba0b1c07b02c6157c544416380f6157cace407b8abe01ec3f58267265a23a403d81630fd6099c1ce83d90e5e10f42be81b903e2116c9df85150cae4bdc013866f0c65116e38e855d034e06cc389855f083e50b4599443d87b21fac133807b0aba157c2a289c51386521a1ecc2670fd6058c03d855d0abe0f6421e8545083e4aa4ac4443d87b201ec0b187eb04ce1a4c2ac85770afa06e40de81bf03e21094213954d09de0d441bc866f083e1b441ed85152a6a16b220fc55d0abe320c1628b3287b30f64337826687b3099c3f5807b0aba15642af83d9190625ec4bc8545296210f41ed857d0ca616b40de85e3084d0f6638e81630e2601ec3f58267073a1a7c43587fb034e0d0a1cec55d0abe12a4264857f0aee07c42a28b3284cf157c133807b2aa1099e3f5807b0abe279c70788e902c61a4c20f86710ca6195c32a86490b1e15742ac855f073a1cfc03e8d4d1a86030c22d88190fae099c1348295061a35141458d46873b1fac4f381630d26107c33886570caa01ec2af83d90afe06e40dd81f10a3210641ce83cb0bd6287426480db17ed287659b844714090e76ae4839c87b3107c0b186930ce201ec38e855f09520f642779131143a567c50fc2c1106d2876601843f18350f663f589e7083e52fc0b186930ce2195c03d8719035e069c389855f25520f64a318d51060e0c349ca8c2c87b30e442af8b370f26189c1e083d893cf01ecac6441f8fd601ec2ae855f0b26171c2e1841f1c1e346c68b86272bae3bdc9538382883f01ec2af88e913ce1fac03d855f143a287c95495930b7e171c2af95d707ba141c20f8627102232e220fc5c70b86107a50fca1d13ce170c2df85c702c601ec2af8a1f1a4a575caed83dd0a0e107a50fc5c30b8e1c640d781a70e26157caeb85070a1614243c9946301b635443058307061a0a1c1808c2c8f271c640d781a70e26157c57e8b37061e189c3c993c2943b279c28d81630fd601ec38e87190aba1c4c2af8d1b1a2e28742bf84a9143e320a54ac5bf0b8e15742af88111969287ea31830f16664b5c9548877196a218c2f6869a943b15742af81f11906518c59949e78b8e170c61d49c78caa195c6b147eb8ab6157c03d8d1c8c17382420584031b2a516c6f445af8c163d621abc1690dba0c020b1c1630ab601ec2af87eb138e272438c81a70e2619ac690866d0cca18cc64283570b5e263e43d88818ff60d023c9cf3d08ea3bda2d7c53d0dd90d5e2af855b138e27242ae8d15060e312c2d78dd682c701ec38c855d035e069c389855f02c64aa41ab8577295a127444087930cd6346a440c51b255201ec38c81af0e26157c2a2959511022af457e8a05061e4ebca08488180f61c640d781a70e26157c44088e9943a111c5d148819aa20c1c187830d12f625e4616866d0cca375c31985af846e19fc1b2449d9a322ce46448ba50a8a08346934357a55215742af84e11a322ce47078ba50a7e036c1ab85450afa37f40dc938924f50d5e2af8ba516721c640d781a70e26349c6a8830f1911058e03d855f02c6383cae4839d06ae12742d78d2309dd16be03d855f1bb6568224ec07b2b920e7408d84ef0d6a204221ec6d10a8a1cfc0df857c86af572438c81af034e1c4c2af8cbb16fe376c58680db087a568c65e854506ad10f66a8830f18b90e767078719035e069c389855f0afe15dc0f885451ade31745bf8b0d197a08361878d5082c701ec2ae855f196a2a5403d855d0abe113468b407b8aba01ec0de81cb02c608341ce857f09aa135c74e439d8aba156c54e8d2b2b1e0c5e34184db110108360b1807b039606f438e855d034e1c4c2ad820d062e) (ReplayFast.packedGroup 6 0x1f9c03d87190ac206bc0d387130abe1e043c98c6b0fd62e3242dc5471a951fae6738cd30a8208341878b1b1bb6339489888610582303a3c9c6530cae19542d184770fce01eca1a84a303861464955860d03691e0623b87e700f61c642b081af034e1c4c1c181f103de1e044d7890111be25d4106899e8f03157c38981a7035e158438c807b08ee1e041a987e72b321e4c2d647e78eb215142bb47938abe1c4c0d381af0ac21c6403d84770f020e0c0f881bf0ab219c43ad85770a0e1e4caea860f0e7e1a0c3caccd318d6339c1068b1a8f2711dc0f7807b0ac228642238b928f030e0c0f781f1037216bc33894350ddf334c6358ce7163608345c6460b8a2a1c8c2bb45af8a8a49ea1c1c57f0af20f5c37f8670836b06d41c18ef68a0b036c264938a836b102c0da44898912182a24ec10d03da0502244c489081635540928dc089133d340928d8e88ef01ec677445d931e1baa22dcec71d7211f46f2439dab323c4428b41b5880636ba073d3b10dd901ee073807b036a54fc1ce855b188a569221ec3db0f01107e5888b45089a28220dac55f073a56a2073c07b0d620e7407386ff0eb9039e0da807b276e039c61d85c30dfa512a073c07b036a4edc07385c7268a55cc33886fd0b5d0e760da80e700f61d6c3ac839d0ae24edc1ed88fd1876171c33843d5858a0c3c3778f5729350e761ce81b500f61d643ad80e70abe19c430685c70b7e575c61d854707aa340469295db08ed0f563068c3b0a0e1c640d781a70e26157c1ea84770c4e100c5d18c871dbe3b94187846f27850f563068c3b0a0e157c24e8cfc873b06d403d87590eb6039ca9f86712b9218341ce83d519623334668862708ee575a1eac0e700f61d643ad81b50ce21834a9f95c907aa10f461d839d0b7e183438c81a70e26146c2a395d708ba32cc62d841f16f910f6073807b0eb21d6c0da87250ce2554c96a85072bad107e187886087ab039c03d87590eb606d4338953f057a215c1ce85bf0c1a5724aeb8c3b0a0e4a1c22e8c010582316a0dac07b08b61d6424482bd036a1a4c07387250aba19c42df87930ae2107c47484d5087a1fac94493710cc20a1428283d5191a113453143d58aba0b141ea8b43167e0c2c4eb441f883e138c54a47938b7e171c03d845b091206d4073855d073a1e4c1e68a948f270af439288e92a7e14167368b0e88b7156c2ae807b036a1224abb855d0ab6157c68a82bd0e4e1c941bb93ad08b62cf4330957e891306d403d871d0aba069c389855f0ab6122468a8505197e54fc254869f10d61fec1a18c8a8a0b12240da855d0ab6141464586ef1a5114160da850510ce2154244871f0aba1c4c2ad94d51a51141638e87130d3e0ecc34e4489836a1c7c2ae81a70abe12246418d170dde141465a85ed10b514160da855f00f615742448d1719061bbc3ac869301ce1e4c25485050ce20a042e18eb28f271e4c2e385bf0799122603d855d09121e5466084d52a7d1e5603d8759036a1a4c07386710b8e16fc408448980f61d640da869301ce1c742ae8713091212a426a869f0ce221ac2e385bf0ff61e544088c5e8f2b069c3898342891301ec0da80e70aba54fc2448c5f0f26171c2e186ef261632aa377c71d034e1c4c32186ee8f2701ec3ac81b50d26039c338448980f61d640da869301ce1e4a0dac0e700f61e540da84888f2b01ec3ca87270aba156c69586b12a8255da0dac2bd0f2a1c9438f87190aba06bc0da875b0eb234c464788e916820afc60f92891fca4dc412e820f189e2f8c18582f30fce1f2412c48e989b204340f892850285122603d84890f2b15742af855b1a2a1d6c68c4489891201ec39587270e4615742ac855b1a561ac4aa092810d6632fc75883b31d511226073807b0aba1d6c3ac84892a7e330c3c9c39d0ce1122603d875b0aba34bc26a8aa11985039e03d87270e4a157432c865701ce12243ad87590f2612a4282845b06ee3a74244879300f61964073875b0eb212a428284d90aba1e5415e92890fd71fac16282c115c51fae5fc8afe8f2b01ec24487590eb61e4c32c80e70952141439287270cae116c1bb84d90e3a15740d987130d3e21a43c7879515fe317c9e48a6287ab157461a8aef189a17b41ea8f3708e63d4a282c7250e3a15740d387130abe346c6418d1911d214142af855d19060af44bd841e8f2701ec24487590eb6039c32c87250e3215740d387130abe1e4c68d8c831a321facaa9851b11d2218415e897b85824d5c60c48e98aba157c183830f06162e7c9298c4890c31bb49b5949a8fd7157c2ae8d1919062ccc20f855f0aba1e542648cf88f2b1c740d38713256d1e4e03d84890eb21d6c07386570b2a1674393872508b60ddc251928725aa180c0dd85790a361e4cae495d28f271c7438c855d0e2632ac6618cc1198a301458782c309921a7c7a388610c8652da244c55b01ce157403d87250e4e195c2af8d1508b60ddcabb40e78cae01ec39387230e4a157c2ad878101ce14546b181c30f261e54251848919f62e8429f8f3108de11b46fe93431dd51e5603d87230e4e195c0738515038a109c2d1816318761bf447e479380f61c8c39386570f02039c28a81b9038a109c2ca87590af2512c61d816387765722073c55f0ab6039c54b807b0ae2058a3c0c4212b8610920b1c0e700f61bfc28d86570b2a168c39381af0e26))) (q (q (ReplayFast.packedGroup 6 0x1ddc00680e1012a01a222bc125017e00dc029848508ae20643c4877701c202640344a8b8ec22f0a372c50708cd1a8e27381448b1707c408582d5028d160e33a84b90d4515ee07e8e151ac9090e18492d28303053418681808463171c1c88360845b516c0cb400b80163a441168005066e0ce42e3865904fa004c99d836915163d2a005ce2f04863b0c1168005152a39d400582311bee00f4a2d8dbf00ea162c2c186e4846308b4002931528b6092a005c00b1e8206fc395857b04863b0c54a8e7505ca097403e8337038e0ce46fb8291033605dc15e8b6116b22d9c14e81eb0eaa0b741a1823116d5002e00580331afd002e0df82431d862a5473a82e500fa07340e881c700152a5619b8e5f1e2e09047a5822d000a516c1ff8dbe8487091c7a58245081636fa116c4031e96091c717822d1d2201042dd84031e963b0c1218a97152a162e10487a70f9e1ef403a82e5046618a4967858b1e523c5c13486570a0e02ec23342439c5e08b47488ec308063d2c020835500fa07340e881bf038e36fc03982431cea0b94005c00b051a3a9a54bc40f1e812a561208e74845b0d54202822c8e271c4ca1f4a8b87e23c5a544c56726fd28762ca862e93cf30945a449c7938e275e5a2842f163d271e2168ff2935f070c18042138e92053c2978212933f1b5c9fe497b8e8a532a4bac6850d7d240685a8475235923a694484ee91bf078c9cd48678812101c83348378186556a408c5b5040d1f5e3eb884e8fd71014205921a8bfb17e42fe85ac8f2b1cb418046158c2a36623c9d27503a91df6201860a813700e4104877d01351e068d391bb08ea42c23b4c40b0806418238ed48921060fcc91847198b4e166431746ef8b4a165c31742958b36164c30142638d0a0ada117c26f056507e60ad8196800b001475b8245048e36b42058ef4800b0cdc0028e6b1cbe090411f8ed71dea0ffc6d640059c3a01f419b8339000a0b94741944d045a3b746ce803906960a1c6f380bf0ddd001619c8337000a3a0ca268edd0696387411680391b3a01f40fc82050f4e1ebc3de822f0466161c13182110ed202eca1942639c3a08b401c807d040a1e9c93793cb1ad900160028e1d1b0a081470e40059c3a01f43d387cf000a1c6474d4005852a002c00282628e331e9c38c87bd25ce0a3403947198f4e1f3c2c58269017a0a346f347138f7a1e9c9a346ef83ee35b2305c4050802421a2bac56121c6485423a92368ac3437c23d846f241d15660f181e71411154e223875e8a0b159c2b483bd0705127624e85051eb64b8c1f88f1a8a0b1414776939f0939141624e85650ad24ad4743449d9b92154c1f98f1a88ef1714a25445b8b6a396c9bc885287ab057c0f7854703350e1e293885c841b019409741b58d06127a0d9c82d1041069e147828b028501ee2b0820d00f615746368477036a157c2ae807b0ac2083466f84d719d6136458e84d5194212a438e81a703661c4c1629255076e118a1c1c5db070d083610683d508ee01ec1c181ef265a383c0af89c70e46145c33885932556381414781988707083423b81b500f60e0c3ac86d1296215f40dc81f10a2a195c282855918761c1c99b8d4109aa021424e845b28ce14fc6fe81731b8d156632b85c71012572400984d525ed1416a35828f1a821c321c1c20d07aa11dc0da807b0e3215840d781a70e26157c1c195c90c1a30ea1eac1b508ee01ec26b8ce0841b06d423b807b0e3215840d781a70e26157c2a385450706572410684d70d6a204464f420d88ee157c38981a7035e158438c807b036a151c2a2838328ce11dc0da85470a8a0f5426c855f0e26069c0d785610e321c7403d83832b9212a43ca858f041a2c945918af9106e287c15e928915bd083623b85450abe1c4c0d981a7035e158438c871d00f606d42a383832b921e54338851b0a0a083464e946927820c3c1628860841b08346a88307272a5262282ccdd19ee31d41628504893b01ec2b095ca87ab157c38981a7035e158438c807b08ee06d4ac5838389aa138c37741b588ee06d41ea838309131f9c2e385790aee06e43ad94650c150e0e23b83d510b61f9c0da85c700f61c642b081af034e1c4c2af848918d62e343c987eb03e20e0a244c1b50b8e11dc1ea8809002201ec244857f07061c9439185a30cae0f9ca054489836a171c23b83d51012005400895c928b6146c9a1885b0fce0d3403d87190ac215640d781a70e2606e40dd81bf03e215d498c849d091256646a085190cae0b9c2d686830c1e1cfa24ecab914022be4592830f0132039a1eac1b508ee01ec2b0855d07aa516c9a1849d0eb21c142bf848903e22c7224ec1b507aa1c4c0d381af0aba158438c807b08ee157c66f934328b631b4676855510ce12741eb8b1d0c1a12220dac47700f61c642b0855d035e069c389878118da0f5446f8ced10ce0f5c30695d500f60f8c95a86130369237e03d87052baa4ad40da486783e22c740f78b8f041a33521eac56100f6157423b8c6d0e32069c38995531a9615dc58e8b8f0eb61d646758ce907aa33b23c0c7810f2b170c2c9807b2bae4aac0da478188ee216c6b7807b0ac2157c3c0859d070606ec0f88795171a4c645bd479588ee1f9c03d87190ac206bc0d387130f264c6464e8ca718b20834584479388ee1f9c03d87190ac206bc0d387130abe1e523c0c47710b6) (ReplayFast.packedGroup 6 0x12dcaa989b8896f339c25c81850b52165c25784b713d11bbe4e8846b030a16a42cb8cdf29e227244c684b7a62619c2235c185095216a42cb85a50b3e12dc6428873139211ac9ff8b9e88d7321448585a50b3e165c2d48873030a00a41a6801706a626cc07c80db21b6431c23590c2830b26b448d86ef19a60614668891b830a26b437784a91236307c64f491b8952307c4d68ce70ddd061648d8185095216a42cb8025002e02846f18670897312e44cc84af131512e625c9518923726b467286ee84270c3c10944cb869e0d4c25081bb27c61c941a6857f078a132c2548c0517f2246c46e46ef96d6323c62489b3096e1bbc4e44c4998920612647c5a50b3e165c2d48b6b10e62e7e4e884c913652dae5b581850952009400b8b9f1976378c0504b9f9bb62daa3e9c6510fa52dae2548c8f13a223ce60f8b9e91c7070c0a14185830a12a465f8ce719be301447184c311e5238e5b588e299cf12ac25a89bc99bf26cc26089d0997f06142b584a917f232fc6698b9f93662e7c4c644b78ad616a42cb85a50b3e12dc4d984c310e506160c28cde99cb376c6424cdf895226e466f89c917f230144f484c911d5337e66f89b899c30b843514cdf895e27a45cf8cbf132933761d991fa993f327c4f44cd199a2265266ac3351255334e25984ab131533465cf89b8996b18d449541858952533c0c24c8d83e232320c2c185190a32d425684b91bb626f265ac98b095e376c4cc4c85990a32d446e84ad11c532d625884bb1315321665a8c85197f12a460f4cb5895e12f4471491b932a133c4cc4185997a061465a84a9069e0d4c25081c306a24f8c3968519180a2fe448d41858952061465e491b8a9a246c47588f3898223ca65ac4a9180a238c65a84cf137132d62548bf91379132e2548bf90996133426889e8899712a46028bf911d6132c47946ef8952378c4ea85a90b2e16941a6859f06a6273437786270aea03cc65a8872997b26cc25485a90b2e16942cf8cbf10e613242638cbc997f32fc4e489b30952533c4c684c51bb62742661c6270ae932fe4d984a9098212fc65ec9d1183e263265dc5a90b2e19c265ac4a909862c944e444b7996a26e425b88e2996b12ac25888ea9957111c4604c9f895e26e2647c9c9098226ca646c7590afd321647984b11379277e1a6834f06a6473c24291ca8fbb1f74a9349ad935a12a45fc834f06a612849f18c0511e606ec39289df0afe27a24efc4c316d526b62548c05135a133c26088e2935b26b42548c0511d613244dc49ad895206169f18725069e0d4c0c284a092370d3c25483530942072c1a893e30e6a10a40e1872d0a3230145fc8029002e132426189df135a27a46f180f91236232406d809907a2401a641c96326b6271263cc1dd029e05fa63ac6c30e921bb2602c34f06a630123f2c7e51c2131560e4873e989f1a1415a47d381860b9413487d3259d31360ae82fc986b4f9c61a920107fe418243fc74710fd312e18788aa9893009400b80a0986b0fdc208907090970d341a78d3d299e0d3c1a88c351896212c62483ed243d31262dd8053189221b24d7c26d056a0acc39689ae98970d441f68fe69893111c4cb4c3b843a089261ac34d299e30d48d382cf05ba0b6c49c89991156237433b874f03c64ada61ac8ab069a44a415e834d1fae0d3c8fb94cf006608143d787751a7e4f5c86282bf058a24e44cc845b0d0a484c1108287056930b63ad936090970d341a89129226a0fe41fb884b204108562ea8214983b0d441a995a69307043460e48ab9306111c4554c218a8a30625f7c4eb17de129a60fc60129a130761a7835309b2128260dc35106a625649ad89909177228c3e088ba98330d441a98d6a981f111421889a8920f241c2a0853b1371241e48385331225301608684a0830302640c04c0389b62fe634193e297ef439c23a923a971f151c5c74be38d06135c9f14bb3861a505a5d2c1c30376066a5d1d22108ea433a5d0d23908ea43925cfc353097e131c26284ad11d627a454a89c8972b07c42be4b8f82be4efa5c6c3a523f12dfe45b844713752dae26784b716d626f434189b296d712a425b93e313652da6136826296cf1f949504b5982b203bc0cd4b438992510a3e8c675058a4fdc3e8869e967f07b49ed483b9cba3c22381c30b10751bee358875c8a1b1cfc28680688a631c0c37d873e8a3f0594a50403b8a3e14e42988b96807300e480e803b224900e601c804120b9183e30786110e7d2cf6200840920c12cee192819e96734fb459c8b69061e315259cc30917652cce0c98d4a96532ca489783ed22712ca620183f122492c963ad94ac963f44a489d847521292c7623d93669637195c2334b0f810e02243104aff8e6a1c9c35f43df81620f7a577d4f5298244bc2d8912c95c71d949f84adf8bc61a0c1c74abd881640a23f5c7eb157a422255cc40315712af63f5840320c92ae61f8920495431a0c2514a9f83e215fa22fc58f052104461a7837d0222128c22f85ac953b0274a35476b85ca1dac11943df87be109254bc70511f92a56086868309be128a40cc68f26d1203e2e88e948c0f04ac9eb458d80a2181a006c46f0019115e2f3821f251208721bad2f10be5038630d850907d1025672f823d060101a632d8466806f13d469c400d824a02fc1a5803700a60e8c24284570b1a16241ba880f0f12)) (q (ReplayFast.packedGroup 6 0x95415e802516d222ac054825b0eb606ec4428255057a0094342946f16d222ac054825b069e0d4c3e0847f002e22dc15f82bd034e227c44d8453063602ba00bc0fb06a60d449ad848703c60cbc00b814f0ef6208c014818513aa27044cd845306da122a014c1e301f60cb200bc0290236005c0b680f906a60d449ad82e3004a06141a6834f026626dc60d80db06da433485f86b50752434212dc35306a24d6c45e802504da313c1078b69038603ec342946f065e0b8c0c288cd113e23042908639054a4cc444d883906361f0c12d82fc84ab09541a9834f0f82009434280a911560af42358439139211fc21a898c88d7078c2358439004a1a14a378b6901f60d4c1a8935b069e1f0424389d9125627ac1968913063626e42298527015d11ae012868506a60d449ad834f08d624a4493845308fe248c032836d1fbd11fe3ad84e1268111ae012826d189e083c5b480fb03c6061440187c70f1a212c25c84e101b204bc032843b132d095605488ab057a00941a7835116d2072c12a802504da313c1078b69038603ec342946f06a60d449ad834f0f82121c0f18185069a24944d289b1065a240c18d82fd044e094c3e3884b09721e3406c86b5025e01941e38988865b0cbc0a7832c815f00941368c4f041e2da40e1818505fa089c12987c70972207406c847e815322ac0f182bf057a00943c78685015251bc05740a981460d3c1a880a70152095449240af919a1e3c05182bd069e0d4444f88c511e602bc12ad46d085102be3a4802503560d4c1a8935b015e26942358b6904da070c62789a1041e149c2299245106220d43e487fb04aa0d04113830705f91e3e48f80a711450a960c288cd10fe0a923b1c685057116a622584ca8b2f1d1c2b7454b90361f1227fc897089e23ba152c35106a622f49ad88a682670d441a98c828263061442540dd891a06a492240398cee0b0434f402582620d441a9803912de4d6c06e89e5004a481c1a7835106a604ca012c03901ba27941a98351069e00944e68133ab6610b44d5402596fe00e4098896f06a60d449ad89dd0a4a03741a68025241647fc2a6870507e2483a012c8c916fe00e4098896f06a6009406e89e50cea05742d485970ce236dc9608281050e253408288ab11120b0485740dd804a16a42cb932d0ce100965bf803906a60d44098896f26b6277429288c9030a0d3c48b814f01ba279401289ab07a2212c0999207139a13fc90e836d105e265c41184e327ee23ba099c4d50856265a012c03906a60d44098896f26b6245c012834d002e0d441a980a1118a0264099920720be0fb48374133869e0d441a995b281bb00e422288c4807300e465d8131069a0d4466d8241048e10bc223834f06a2037497681c5084622ca06ec447114d00e609880391976009400b80a1047e152c9c3896b089e229a01cc5a90b2e19c45bf803901ba09041238249054a1494099887c854b2dfc9c38c19121e14fc99588ab11920d341a882810c7e2514160925f209504ce01c80dd048e090497681b9038a070c5bf845302661d642be4133869e0d441a984431392129c39a8429085e26a206ec039069a0d440698025002e08fc9c380a0807330645bf813112ce149401c80dd069a0d441a9922d24160fdc91d40dd869a0d445bf81311832259c29288c90e9606141a7835308a6258c3b1867710e618941939385094e399c07d810d11ae0b0c34f886910be1e3c3ec82a50c520374019813290e70d44439923280732dfc29281310b5200a41a78353049221f4229803912c61f0413e487d869a0d441a9922d24160fe483c403996fe1494098834d06a2114c4b188732322480c89b803906ba18a2439c34f06a20d4c1e895b312b91d8e1a7835312c61f0449841318b52165c09886708e071b140f587028e4714440dc85a58e4615f219fc76300d904c60988c1d038a30841a783510846303c460842d11650b9e0f194de8263242c43e8759069e0d4499682e70afa06f40f884230262240c218889a826304c445b8431134104c645583090a5a23240c285a90b2e16942cf833f026221cc45d88e082631d3c162813091031d3c42e888110690cfe455830903ba23243a78155069e0d4c3e0898311a60cfc3fc87970fde05fc71a80db11c10b9e43e932d0b5200941a6801706a202841738cda921721f446489b713ba1d2c996890f0a7e053445588bd061256d2483c45326c523ce31a889e90fb23241a7835106a6241c479890b137627944ee887d2b662732485c4431955241e217842d13c923ce4d48443135523264f78447119122ee1a88353283121167ec8fe3072e3fe2377c93900ca228a265c8af089e265a198c331066a248225cc31904da0a4225bc31b2779121e2af855d138911ae1a78353127a1f044d141a7869e0d4c45d41858952132c254818508d612dc61684b90dde26e442289eb120e279465a81a70e8a06e424393bf13b1211633584b6834f12a40c2846b096e30b425c8cb513721bbc4898cbd06a6241c6258745090e27649df81c3034e277c23691e8890f12e4254818508d612dc6168cd50dde244c65e834f06a6114c4228487244112e665e84ab096a26f465e84b3095612a425c46ef895212dc0c293ff11e612a40c293ff0dde12a425584ad183e2652377c4a9030a4ffc4dc84b30973307c4c544b788d6061425486ef19ce) (q (ReplayFast.packedGroup 6 0x54e44ad425f86160bbc7d49187016e190c81b8249231104c610181ff103208040a582fd1326269c4b4894706ee0c2c1778677230243ec7d4845b230d04b61c383350406009c10080150522097c0968987115226044aa80a70c6a1d1409882ff05fa16a41cb897d28421b040a5893311f6157409793b912f203e454a8d3a825b097c1018291070e167c096870f0c6a1d4c10182011bbe0bf40a582ff0d820a4409894210b520e1c19a8027002a03e469d85d5152a1adc38881dd061e232c4e980a727711c461c383351132242405381e727711c3e48a830f13e10a863f887c30ff20cd405381e710820a840db46b78abe15744e1412d81b2080c0ff839701e622944b688d51a76079c627892f057e03f4a6f87f50f1a04b403282250c02255a2cfc25f04060a44100859f072e03cc4b988d512be34ec67886b712d1167e12f8203052203642cf89f1119625cc48e89bf0ea6549c09887f913c21e5c2948c788b3f14bc3fc87f30f2e214438783c30b3e15044af81311369167e10083590b3e04da387c8f9122a241409893df121914be3a495271c1a226212fc203052203641c381ff040214bc4c389f1119618d43a981e70e1e549c3fc879704be24740a6817b0126092c31194db0bd6089212fc3870a5e232c4f889870ea6080c148870f2a4e1fc43e192c5045218d405382590fea1e340f3889301b207fc07988f51a76313c4a980fd057e45fc882812d04be07da387c98703ce0e1c05382e3066a080c0ff8ddf01e623d469d8c4f12a603f415f93cf29be0b9417587f91cfa06da297c52f0de722a4378c44713011ade0f786ef03261c64125452f84060a4406c874906161adc297887b0ff6549c1a0889903c603cc44a452f86161d2436286ed080e1baa179c2f30a5e0bd2377c75b0af91ade18587490d8a08040ee8e0d029a1fe43f9879710a205ec2cf86ea83ef00cc0fb45d58406254c14880f30ba91a9610181ff05ae313a2d3c3fb1fb1166600b85ab0b32169c2d095368c73194473c86288bab24cc18788f68b53080c0ff820105fe0bf439692a48b3f188c049824a8a5f08ac3b64521a952092a27fc20303fe20642d585990b4e16849938c4f10010996086826489fb0bbc268c2f105360a7444144cb89824d7a246c911061225a2245c8a9114a0c2444c4487a5ee16ba235c30b2a4d0f0e2978c74872f080c100831f18990e1e496844711390db6193824a826305a4098435b8406080418e932a86b31bcc38786f086a719dca9d435189a24fba1a7c6a90d621cfa1a6c193066302149aa430588fa11d48de42d98ba216d42f942a5807e3bfc1af425b8e9239c419e41a79a7a0e9c0d34255a6aa50220d3c3b507363f420c2c5290a8214d4696413383be07740ed8a648263080c10086dd060904be0ee81db1151015628c85130da2155a014c447004b10bc500401f803e3f041d291d4803f0e641cb8fcc802f00a402a818510960094272812f05ba1ad400b80250d260d341a78225041e007c09986a52356116c8d0401f915600a400f801711ba248c45781e30c6a4f34420412f804a0b740c2884b002e0094349834d069e3ecc7da8f8b1af61ad47de40af83c64a74473405580aa007c224812e80ab132c4ca401f80aa007c4628065015d015600f8131004a23bc46284e50896279200fc997030a212c01284e113ca00942738055003e005c0c28351129a27344dd88ef020a22ac3aa8e4f0e2214cc28e891713e64c944ee40af830a212c00b8025069a0d3c4ce86bd034d007e01282d7118a0d3c012834d015e2794225801f132d02be05788ef02620d3c00b8025069a13844cb8065034f3ecc1c98fb48267005c1a78399076246c2057c0af1155047e2729542815f042c01282d9002e061442584e513ca26eca5980af0ffa245a057c10b004a0b645b494b329fd005e0128185015e212c00b84e5023e279422588c4823f02bc224811e825f113446041298cfa241a08fc1851096009400b84e5118211340574017802e23bc057844d112d02be00b80af11ba22bc012813109ca047a057c025015e139c60f40af802e02bc475801709fd02be0128601069a0d3c27083c2815305346a840559806009200bc01700530d3c1a68025003f18041e34017830a046c4258017069e0d4c198801f0f8200a402a8959115e248c4c680a903c2029c2af80ff0ef21e443c58835025e02bc08fc5a9132902be012898b01b619ac47f899b171e0e1c4c84055830a212c01286b5069e0d344ce40298052227c0328922805300a402a834d069e08844e740558052083c08f8129069e0d4c00f87c1002e0cc44ac88af131a157c02a8996815305540a6899111fe2e3c2754055814e18d412c87cb036e113c0aa814d132a26445c788fe8053009415e818510961ad4112401f91560afc4518939089a253200bc8ab057e02a400b88a3123e007c4a485a906a60d449ad894505c600940c28601127e369428e883d1072208c3e1882b29a2136c4a180ff08a6123424587150e3613f44208257042a1edc3df92ce803f00940c2802911560afc00b802517c6250c057835306a24d6c4a2801f0b3e08741a6834f127224fc2298f9f1fbe3f5402a85d506b60d6435b8f94815f00940c286ef00531384425401784aa00941a882bd069e2da40e5801728da10a4459401784aa0d4c1a8935b117a) (ReplayFast.packedGroup 6 0x1e4995802711f20cd408088fb122a23dc0f386350ea64b1c3f8807b0f864b1427e8840825b02e4013888d0406080403c932b11f20e1c19a81f503fe3a048bb90fb229e461c11585b5049e174410387a702021e8447d8915113223dc363867b03ce1d4ca0e40b98406080403c932b004e23e444c88fb122a040447b8753070e18d40f381ff044a0af49e782ed05d60542013c387004e230c31a80b90406080403c932b114a053424588a9025e1d4c12187f90fe21e5c09680d902f610240bf412d8406080403c932b114a0534445829105b604b444a80db116904b63f18387066a080c0ff8201214a3794853909d211e42ec7be82f10b6a014417987a2817302e41c38027118618d42f5820300460804454812f29b6088c311829126aa092a05cc0270406080403c932b0915009e1c386f10172076c053807900ce080c100932b066a07fc0a98819025a009c4b689cb029a157c0d787790fe206da0d7c20303fe20640d789ca804f080c0ff8819070e076c053807904024cac19a85ab004e18d43a992c70fea1fc403d88630f864b1442081f70ef2052c0a6848712c907de1c38635040607fc40c8293040201e4995833501f60acc15d82bd0ce61a143d1822903ee25c2114c20305e243ec11191871f52294c3278e5a83ef080c1008079265625944b0854501fe160c46a931312ad06dea93833b0e9e0af462789ec835f03ec07f82b305aa23b20a9c3870de202e40ed80a700ce080c100807926560cd40ff815303ee15740a7822912da252c4f686cb0e9e0b0433b95270ff221640db80fd053606ba114c14f0aba13d41c381db014e080c100807926560cd42d580270c6a1d4c96387f90fe21e5c0db87c3108208a4126892f05420a6c3d1918509f2119c8c1424d870e18d496387f10f86210496287e30ea6157405380790eb20cd436592a10f4613444a78675089a25042bb84d5126d08a60a782118a3650420fbc1530de202e4033844700f2252c4f689db0e9e0b0433b95270fea218c34f84a90fcd054e3358078825b08a427a80b9002a4cec2cc94a9013241441f6905282071d649b940b981720c2437841018406009c0ff8015059e04b205cc203040201e4995844712d9019e033810112fd019e080898100ce080c1008079265602e2080c0670406080403c932b091a040405c89148203080c10080792656019c184848d12da02e6227848a80cf07dc05c80671296113c45040678172019c101820100f24cac4b68203040201e4995844f1149019e05c81030ab6054c1c38335040607fc033914f05de040431a825113024b0c3fc81b701fa0a5c0d7d15305b623b2080c20303fe019c8a7815305e20bbc1c380b90206156c19a81af04b204043e587c9036e0a7c39041af817206bc1c341dfa5864ac412c406782a60e1c05c8103049a077c12f825725861fe410190fb070e0844081855b066a06dc07e829922fe088c8c38fa90b6a11140334229840214820efc387049a093c2ad833505de0404268410383d6077c47d41018eaa1d444c040b983ee251c0a983870406080403c932b12d208a4488826b029a223c1c3833503ea25fc45f813313c6090c05387f900f611343cb877f036e05ec05c80fd02060404018833e84d7026445f41f783ee22fc0fb844713c5095e2228257029a226212bc203040201e499588a483ef07dc12f86a5040607fc40c9317088613fc16a8f4483ef14e412b415382a607dc4bf8911070e22fc4f192c52562090a0fbc15303ee097e454844f130107de0fb82579132113c48a41f7870e0c240a692c30fe21f0c3f182f50e2e095c0d7c0a70886230a0a9c203040201e49958969114a113c4b6412d85224c9c07c40c18802475a03cc07913e2111c4654079825a1bcc03c81e703c60b6c44a40798406080403c86c10d8a0bfc4b68447114901e609682db0de61d2409682bd06861fc4111838700f203040a981f70c6a0e1c05382bd06861fe419a81af00f6113421d82d7036e234449b893b01f603fc18b894083ef0b3c4a541af870e029c3f887f9066a080c0ff807b089a10ec22787a3036e19cc07d82bb129e24dc49d89470cea54e44a04153870e080c0ff88c3114218d440c85a90d4a22e4452942f118d03063798749025a0af41a180790fea218c3fc8223070e03040a888c3112a03f472088b105ba231c1a88353115a12f426788b92a7222fa0a8c3430fe20e1c19a807b05421e8a098c07b036d03061c383350e3e18d446188ed014e03f40db40798fea1f6c379812d057a0e1c10182010352052c17e80790e3618d44b68891061605440a982cf12960a9c12790f303ee3e8a03cc2030402052c17e81af03561fc43e186f30e9204b41118387066a096412b87a30ba601e4098867d0cea19e413580c1053a0bbc7d493cb0c9e097a14ec92f0d4a25c2060c2031f1a43ec9e587b5018109ae18582cf125d030617780c104d5097e019820482631fc43e181ab070e095c101820102960bf445c896104be272a03cc7f10f8606ac1c3825700f20964101820102960bf4098888b114a0c2c0a882ef21f607dc7d44131840607fc40c87f10f8606ac1c38259066a1d240d787a30ba608040a582fd0262252c4b688ed0cee0a7418590fb1f52461c01980651c8904c63f887c303560e1c12b82030402052c17e844d0876113c098825f12ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaf40e785630ace070413f813f09d909fe2f580d900ee04f62348d9a81cb15a4072827f072a04f46af8d9b073238843888389251e373403b8e251c520364319876e87330e5409e84051b3504f62558405095604f41ca827f0ca20ec41cc8dcd0c9e36d2328c39501ca09fc2558efd1b2e3b049b344ab84fe039425592bd0d7a1c44a2c8dea89570e5406c85f5093a158c0e081c90aca15342a7832b032d04f61ca813d01b212ac6b8928f1af218cc1f88d908c6717d46ff849c89570e543198d56827b0e546ab827f01ca356c03b813d095518ce1fc84111af2394c6c844698bea12742b185651e410e8671085b307624c747284395a5c6516c1d08d791db638a41d585bb072a373405284691cb618cc43643a1a8b60e546e683a107da38821d0c3ed0b6a02946b883a1076e396c319c7a90eca3c2a255c6bd260d0e866b88e2108d20edc43643958446039213fc27f072a0e8477384ab28b6370a255c5650ad2102c1f98f4f1bf63c621d0c3831b0638c41aa85bb078a0daca15875f016e370c2b2856907da0e821cac5630ad2328a1c1cdf507220e0c33d8f04868b1944134427f81ca0b742b1856705b61d9a130ce2d1cfe37620e9ccb7023b12ac2618b0c81cb074c0e787290ac6159c0e081c90e6e35a41a280d9027e03941c882611d4e4b941d186bf07063a82072c1c1039e0d1406c813f1ad2385c0e98567039203941308ea70c663afc3668b0d1d4a0e0c13f40e58382073c1a280d91ad2385c0e981c901ca18cc75383951d3e17dc06c811d1b990e561e0838928b637347508da906eb02dc93240e58066074c0e781c103920dd474f83950ee61dc43c287a91cb637341e08ea71d7e3a9405f846f01c90e5601986c727ae391a1bac5bb263a3afc75243459c2e35a401981d3039e158c2b381c1039237841a28ea706ea13a4276839102360e5474f86cd0c9e3a849eb87710f52055a366cdcd2a221bcc72d43959bc25124a2d80771b510dd634986b50066373403b80a51b523914a2d83b11d3d0d1673f8ea51c2e073c39485630ace070439b84a9028e1d9c35f83451d3e11b41ca9366868b4a3c98a8ea307e23ad20fdc5fb053d04760e081cf027e04740528ebf0ac6159c01f85b303f635f438d847509d613b41c886cc83f716cc01f81c1039e04fc05285eb0ac6159c23483b106ea07ec276869325d221343ba880500da0d1409184751d4907ee0e981cf038207247538f2d03f651ca38dc03f1ad235f46c18da3298e39ea31fc0bd017e18fc1fb8f3e8cf337ac6f983f71c150e561c88383072a19e478247118ac6159c35e83c109d10e262b38569287a0eec2c883888e1f18043b34679872219e46e683831aea0ebc76a4679875a19e2379c86f0d8d1bc62fa936d09391b3634993a906bd0dd66e683b9095211a405281cf0ac6159c0e0930502820c4c99483748d8f00cc7a844f19c5a121427846b7817a039233fc5db071d0e561ca8d8307323b9a33dc39b073e360a1cac3a3072a35c231cc2e50c710e0e2b38569070519e677383b91ae1193e2b38569077e0e0a31fc5670aca3a3c73b8f148b5b16b45c44633824a049c6b445fd97322e6c2278a1a8bef073c0e086b5027e4c1a2fac5f507de17da2face530be917de2fb84011db517de2fb8409273e36e2234c05100a611a2269c05309a517de20383ef1e4d17d62b28569256a4a3c2fa8ef9082636c22fac40d081e37522eac4c12645174e31e863b0b3d16b65b18b6c8b532ba4559830b1569167e3368665053d133e2cf8acd099e2f6a2cfc4c109862b5a269c485024a02fc26988290ec2204c724459984fa0a146eb452f804e14bc2cc8327119516662978027064e111c4f8452f804e0c1c2cc88c30e8a22a41928319113214bc45287f310a2189c2a18bb28b33009c2238325063224544c0896d0132150c3a48e988b17405405b8f8a8b071d6c2128421037a15fc27084d7071906060ed85430301160604c821280bb017466b455f82d21b7418c94248ab705a436e940108ca0c022accc1707d2186c386452183da4c440cb44ff816600aa27ec23709f319bc14f44f5813e027415040018002002407244d18656067a246c5f70b0217d2189c0310625122e2ef952c890f132422987d0802f005ca5c446b802e17f21cec0170739115e00b959883f3005c0fc415b802e056a1efc0170cfd0f0e00b935c872f005ca5a4387802e3cea1a8c01729150cfe00b93f28677005c319431d802e347a179c01727e903c600b80f085e3005c40642ef802e4afa0a4c01702910bb600b86cc85d7005c93542a7802e49a2150c01724d900ae00b802a853f005c2d6429d83e254a214dc5ed281d0a660e38c5484f3079c1a1426b8e9211aa12fc30f0785095e02f845684a3136caa041b78b5606da126c4e30b15090e2da8e88845f07ac2ac422b8b82573a087c10f045d08a618e863e840318ec1ef41f7861a1e620fac1d925dd06de3448278835f0e944bb417b8e924f720a9c2c51e25054632b8da0825f14fc681412d82b23252080c0b3294d01e63a78e6880cf3fec09290e6804f009c4618067088622fa013c02700f2111c996844513c502e68c7840b2071019e013932d00f1009e03c8067004e02e444c88fb04460404a6c88f710ae19ac482890912320b04257954a8173009c44c8387014e04b405c82030402) (ReplayFast.packedGroup 6 0x484225fc46d08f642ba08ec4bf0239231e15b8f4905d522de01380f10f091efe3df81ff05652076204840120a10fbe1f7881c90fb100420391ac90c31d0c430473fa5fa14621e1cf490785152e43e88b7081241021a3c3470e7d12062a58480918b301c58882bf18c1230e1fb91b68607467c201919484f7009c13d83029183471c20191a8917f03440e0427584ea0bfa45ed1a7034242c245dc3ff236d22e60768142916f21f48d448b58a7e150c68748b384e60bf2458d38d026d22be59e907f080a484213dc23704f60c02452c8a51f9522b62d1861d107a0722455c309187922a6045823a914f0a842498060914b47c488e845b23b922565ae830f17e1207644a92db10391f663ec81c8811b02341f248a387e23f4a450c1dd0685227e397870c913b03bc07b802a867b1d3c19e489b81ea03b401548998806102c828485990b20ed41cf91da8f571eac104427f80fa09fa44bc5090a99225696d906291273f048ca8123216d0e860ad83a09123170c33846158c2a01ca447d01708124472446c53b16f90fbe20483ef08024172063c0c701f1222e136951291130f1c2459476910b0e24338439b9d5a0e9c1cd8cdc90ff411c41b90348bd31a2c2f447d18d161f4243ec401080a412a28ec51d17551ece2e887b314a521ee1f8907490e716442ce867090b33f0c1cd8fc8909b53cc8b5484ba04e0fcc89c4841aa1232a215dc1170d1e09b415d483d8bb21a4241cc5a9158920d641a8b1515ba0b0457b48359cca0afc1628c0a8f7f1e4415b47a18f224d5a1bfc7bf0f4104461bf81111c2520c62df86f9073120be09180e890531b5c36d846a903b0fb4839481b8dba3b8240cc68104390e561ca92f6901b01741c648058cee287a400cff7242a0ec492047fd8952367a3f3ca5f14060afc52247d995121a2c14f47d186fa17a239fcbfb0e7e324a3e2c1e513f91f0636d829e8ec71d8c7c381271fed1efe96f8f63024e3dca3dbd04f208a0fec82547b59a72034a3d0d2df1ed51e66a4890d68f2731f459682bf18291e463468689053d1e3e33b8ae08f17110c3c5461b8c3607223c5c44515451ace3a5874d198d1aae35586b303911aee34881c88d5b1ab435d81c88e7f0b0c58047378e7e04ac39b478583da065a3c1cbbd057e2b5a2b2c565233d1dfe8ce83b71f611dee09c813b0381007e00f91df23951dce3b191c48edf49e466d476d94920afc53347638256048c871473f9efa049c7e44737824642e2398cfb129ba466224bc49700a915962b291f480ab01542a747299f360edc8a5471f838a06f40cd471b8e363e3c1db912c8e370ea41d58f98831706440c581c0874b0e94739471184e600aa13dc27b053d1bce02885d11d790326064802a8de31bc481385b120491bc62da85b921111bb65208a790582296a366c2a1094d1af622b85108cf7309457389e68cf331cc15f8c108cbb1d8c15c85d90c05196ea008e5e8a1f316421d8c6285ef0bdc17c824a8533143c14c465188ae145a0b2c16502c200aa327c5bd289518fe0de93648c6707c492e460f9bae19822fbc3db0db256bc21445f5a78e4bd4922458d8a8206522b4c05b00ae07022b3c1c52566496c31d84268acb42f47e791e10ac61dc43d482432241158e02983a5024600c403645319fca1192286cd6105ae4a22282c08b03810d46167835089ef0f9c1f2861b0a2913c627884f70256049484644f79f16049c7bd44f1a9ca3e5a03bd51d0ce1017603b805c891701dc245434f80ee0d3a255c0770c1d127603b850c80d301dc034446980ee2cfa22cc0770a610e8603b8792819f01dc067439980ee54aa040c07701010e5603b865a871301dcaa6438380ee448a1b3c0772aad0bc603b8d8685df01dc9ed42cd80ee197213fc0772605098603b82f083ab01dc17741cf80ee4a02063c077018d072603b873e838301dc0ea41958e861bb2073c14d0d8a039a09ec1dd061256fc99740e580ee01741c540a582e6026a03bc0770bea12740728d57027a35c420880a4827b17d46f7849c81cb01dc9718d7901ca516c6b840e580ee17d424e83f7014b4db46c84077827a17d424e85630aca06540e080a500ee3b9c2a7936d03263d3c2088dc280ef04f40ca81c1014a0364378846901ca01dc22c8db081cb15942b185f5093a153c07282bd039e159c35a94b309d902960199315008e4a3c2e39277072209fc1b38dcd0d9a029427b8e448383065407282bd0bea12740e781c1027e09846f781c884ff3d3c1f88f1884c3158c2b3839109d60e0a0e4c5f5093a3afc072813d0ac607040e4856504c216ec2a6854f0e0a1c240b6819725c619e4091863f250509860ca813d01ca0af47738deb0bee048c36641958952039415e81cf0382051c2fa849d0ac6159c2b287670cd6153209ec0e5057a17d424e8731039e1ca42b185670382072439b8d5f027a051c718812b04fe376413081950ece386c35f866b050e0c04166846d1c42141471284851e450b3657d8b3106162bb213fcd5f006204f471883b501ca04ac15e81cf0382051c2b38ebf1c5a11bc73d87830ee216342788b26827b357c07282bd039e07042b4813d04fe0364091813f059a0e24a2d928f1c4a366c95c8e28859b0e84166427f827a376413f82cd8d6a373209ec3951b9a0b346ec94491c42101409e42cd81ca0af4166439581ca)) (q (ReplayFast.packedGroup 6 0x276627f8426886f10dc5334977811625da4ebc1ef032d2756333801693a706f42bf4393800a0e4c1d58d7293a342dc0928fc0939b06f42be49239246273454749cf888e26924e6c43119b1272e2578a04939314b469649c5898213244eb49c39cbe1cea21bc43714c9016602c80b493831bd437e8398937f10943c540e381c601b24deca090886282a4ddd2511373111c2218a74874303dc1d048a983de067497588a8936f446c9b391d0921b15c448649b5a12a4d9c86249b39e0e4f9201ac035007e3dea4d6c007013522de61588b70aad260e04e809f0055255637a86fd0cce26a248ec20f00fa2552097cdbb250e358201dc03b025d23fe97d91d2825f260c097478b8f162472455c1c5037a065a3cdcdd70f360fa22d6c5ad115623fc171830d0b5926866318ccf061e2e1221bc437089e2972494c43b18dd24764948a81085e2a8a457c91d1671106620c83c68ea32a9c2238d348e8f26143a387511a6d13fe05884fe8d8f0b7430686fd0d8e1c142bb899504920b6c457488f82e64262363c60d135a088c10f86fd0dea1c14123802704920a3433382db248e134400b84f309de15f424181bd037e362c245899d1342519c7c2853f205a1b1c447909702e6408a363c2050f4e1ebc3b08775253e1b1c06d90ce936319dc9bd49ad8446091c01383c70dfa1bd4382866705b6005c245837d037e15f427649aba61245022f4c3810bd126a613f80169297252c1d3c3b5074e0ecc7ed49a7888e318a22cc5d908b1269652f8a1b061229424d1d597134332bc2238a6e9337297c549830f14350a86202800481230244150425b8616096a4cccb05169a0c3c5614997887e2ce2457cb47115d265611183cc923f16a4264891e932729ec667843b194d264653d8447199d263657b8b6d18ca39845f8498b816e405a4c4cfcb23a60ec48f848c3918644723e9d18b22f6482c3e992028a4b14f429f8525175522ae4558c66825f00ec0974987821a128c3dcc7250f71197e943876685ff375c33082ff05fa197c93349838a4a14fc5d447d9975e149c5d447b98e5a1cd43ec42158f7208524c0c439144210ec5c8497f8e5a1cd439c87d892eb32bc537844f1959183e307944c88ab248c22a496f94ae0c24512495f84da222c39682fe91db1b6c47640f181e24bfa290c96f0a41146622b851892af100c1f891cc929301442e8895e859b0b344ab894892e325d44b8497da89a1b74330497983e254924bbc05d0382021c0154971864a25c24bac0f312dd25ce3c8934e92e303cc290496f813e027415392fe8a0b021c2824949859a25224b6c6831fc120361c6880d003205aa24ec495093925ae212893701660e324b4cc67162e0afc606445d8e9211724b3c115016652ba4b2ca79058a27fa4b1cab116b62ad41618b7692bb32c458582c518b523264648401080648fa461d36723a50fd61fa895d081a230a1fad1ad238e0fd48dc4961a27e11d484d4901920246fa49ec4a912791c46a7b871105fd257e97985f08787027c04e83c292bb46a41fd91a292b702040504959846e52f227dc4fb0141255e11b829e92ab03bc13044fb810a08e431041d383a613ea460c1cb1541220618488809073230459791ac8b5316a441c8b0706122bd248fcc57123d254e2e39464929f190c246494d85e20a7a4a5c94b1fea0ea47eb494b876e0eac9094949a6ea0a7a4a3c1c909161a424a2c00f2ad5250e3c882b49283186430e81ce927f14c4a26493d879a2d1a49dc0cd04f912b62568b2a81c73a2c07149399bae4a9a49bc33b084124ce8138173213524c65cc8c7b0612310228ed4df06864f4c6994185830a14cc28e492f880a475a48fc91f18660c3464d4927a18a436423890e091f3249c47c8ee319011b7e36f838c925b206c11e83569257316c659830f16f9219e23991ce8efb1df44334929888e530a493d43911f1219e43392190816418a492c5b50ba2395a491c42f14f924662b889190aa904be0978b988963248c25884af097a2bea258cb05096231fa491cc8915fa132463b407189b601c2490c76106e5247e62b8b768dbf1b7c24548eb838623aa48ec44318a1246e22b8514917f00fc99e40cd819a22fa48cc45703911e663ad897488231e641ff841121810f8e30d83e28dcb36f42d186e4922f186c1f44915888a342a334d44f0711186e30b861a89f713ec58541d58cd2075239dc423084206f40e5873a92270ce434284aa9223164470c490f88160fc4839490d81c2072217cc2f9121738cc13e49098d0a0bca483c5350a662e22482c15d1151240e69c83571cbd23fe1878c2691f7119414848f996ca2e741858b7091ef06fc0cb44399726288c21c8bac91eb0cec21348f3856a1a2433848ef8b462872476c26d05fd23ae0dd81968c0f0e8c30344878e9e121a443c1bd110d0cb60ee832c8af71d0c2bd41f9804e07e246ac1e311a922d629c88b480731d3c01c45998cb2166214dc74b053509d636b82748bef18ec2fb45d58e9a1752470c5070b260fa4010859508cd2376297802a84ff083c13f47dd83b61f7246bc1d91aa10cb62ae832c8af70b0c5a14333866615ea46ac4af2a790bce7a482f291a71d9c00548cd8a7a2eba465c537116a2e623b4c769242a101484148c188060fb48dc427b82c209ea25fc4bf215611bc8d2487d90fa2302464d215080e) (ReplayFast.packedGroup 6 0x130622784c090eb3aec33d84628983292c52284c108c520b643a8677147e2fec2278bfc8abb4cb4544882d11b6157443aca69192e113c649455da7a621d434d8bcb191630bc6488863066a18d42ae86cb0f4920b6996822f27aa21d460284c9105930165048b2b888e2d12544cb2b180a2a241628c0a96572cb4501844f1655302e9e9869d10d61fec5fc8c0598fa300e63d844f14bd2fe6117834290eb07a443a4bf5a65a26ea0a4c32b265a05244dd48f7838e23da4a6c6ff0dee0e244a64bf3813e20225f1c74f0d391f165a3949c8f5716e43d543fbaa9e1f1486383fb218125b607b80489043208423d896c9043449c2379090834b06944104bdb91a619b41ef41d5841e01f40ff81d48a1f143c52d4bbd844e083c1294bb381fe12ec9e44baf83c612f433a882d858a4dea410c4d506ee54fc4e98426835b19d4361845327ee2084411882d0f4a06b492241a586ee1c9c39a84d503492eb66638e4f18c523b647683cc9757174c2134abd957a45aa5d4cf49056a196414f4b9f8c1208ca3f2c7e51c191b3634186cc881b47048e2840d234d01de2df80769733498c8d491bd08da470244fc727113d2e5e2a393fa971300cca0245318a62183a5c0c52b1711038e01880e281af071406b4977993a10ec537449b967e126c4bb452b8a8614ac5c04b91956e0c3c57b4b8f8a5634245cb4b7fa22a456c3af8fc096fb0e2c26a838e96d73e6409290988bbf177c9564b698b464a9a379c6430de52d96092909a96c713b4a4b84f291733da42058fae8f0308e41254107820e22e225fc4bf0f012016262880496b7450c3219144871b122c1c641a18b220682350c5ed0d412d0e02f83bf0449219e23e8866967f07fc02f802a8183101c0604b3da3520c148594b31841e01f4a92931107052cbe3689296894f25fc25349e9a4e627a2586c72b2749169ea7c85a695fb4bc403741a79296509c0d34af5844a36ec4ce450b8a1602322cac59d0b2a180c61d4a999b76089231cc6090c7127a613a829e939b0704066808a83d308bc0f44929845e24a40f08a6481af072c06b84fe9393178c1c74929845e07a4580478f8cea1e3a44cc899125124be2018f789147228c7ee4929925e416a2d3cfdd0b4e3f4a3e2c40d07ee435221bc4371d92113c49441e983d21f12405c80b156926e6a768af888e711cc8d240a983b202a24d4c247029109c60e5827083ef150c0fb462b8dfa1bd431585c30f4225cc32c89a8930309fc10e427b804209ec11d496d88da424a29cc87328ca1462090c5390241256655f93e9158523f694487a109d923ee54e929491db19fc1e248d38eb6138435f431786f223d20a4c149044614bc18b82dd05b6183438286f50dfa199c00b83cb0aee0df4469848a8e7f02fc2398170862f052436385c50446087c15e852f09520eec35c860d0e0a1bf416d8667002e0c5c3c584d50afa075c4ef892313ba27a433a898126f610c463843178bd223d44e684ec829323ec2979343052219640a4862b05f225620a4c24911f609040a4860d0b8a180457f866b0cca4b641129343101211dc48888fd0522003c10e83670f3223b41558317033e051439f896d137200ec9da878a9373415c1f991e292db16a447c84c318a11cfe3c593b7007622bc8f54317922211dc96c85c50a5e0c5c39f48fb8a5e23ec31582f90cce256654c822491f723ec3064955a22a11b488c45f38b6a35dc2f94317862e1e2a47dc60102920f3239fc54d0aae30ac5fa873f11f505260a483c1044a083c03e82f91227183447e86b10d5212aa0a4c52f0292244c11285fb13aa1832489c52f02920be430641498c02136c3588225078e29245588379122605223b6c76d14151e0e352859e8cf31e0c33c44d388de134a29cc5391391243e21f89b885f307fc4aa408b81160be2484c407121d23561698908915b0b1446a45e98c7a17a23a3c56b0e8d229e3ad896c90631b6c4ac40c9840603221a9c51b0ef90b0e16183528e7f115c39f47d9801e229a088c5950221125e0e184968ab3186445644fd8e0220c21cec0850ab10d6e1ad84fc830b170c1ce4121824206143ec4ae98a5e25c213bc937084609dc27f49c5954a271422a4ae7844a35841e54a998b7a07ea48fc91f11f126065338a8f1416235454c4783858a2fca385c783179d0dee1bd89d88123070c0e58090887310e44c0844f0e152b86566817902ee400256bc15b03392b36854919b02ea40fa559d28909d907e60f781f8956308849114aa7868e11145254a85950a1e2a130c20f00fa0982551c4ff0f1525fe392897e951334442218d0c950b085c0898100950707a49ec4a8184420f3253fc3770f151e463c8838694fb28742238b3894b341a4842902308b63dd252bc2211fc9294e2fd82190449294652584470cf529261e38a279ac208924e4c5431391287e2708b24932f265c2d64a1da5ba531452c8309144d286e05b929a93e72d2c560830f160527c62aa955293df10842118727139927b6223843119e927ae2aa81b90af127a601489dd085e111c46a8a5c93cf0de431e842093cb1094211863d0719278e27f833b084927864ee84bd13bf277c223843119e5277e554842f150927764ee84470862338a4eeca99085e29fa4ddcc45137525be4b78a6893b724dc3c5442b887e10ac2208a828ea31d4422184451555))) (q (q (ReplayFast.packedGroup 6 0xd2442787b1040e0fc471343879aba36246c68d731caa354a144c72b00e606fc2bf83c100fa083c112872b037e15fc144807307760f041229247070e1854405892188163632405c39100fa014450d46159ba2372c6238db2870f38e42058d9885430e1ca23880a80e701cc1508614923302f406f407381260014039427f8dee1bfc13f48f785e21afa470c493015922863a988a082f313fc211417782ee42f4807817921cd05d60ba8ffa91670ee4189487b816e285a0bbc87b02ee05cc843487ba0b605d48f9485b8b52036c47c481383ba3cba372cca3265a519a234c63504b10e7e14f82ed09561c3205fc40b006f40943a68407210a00dc83d808391c2202400880130dc900de9a1900d0e9a020c840846f1eee00f401b94cc81073ddc228803d0b72058c8358053073e41341459059050240ec234863905c6397c8194037817e1e9c3d788130f0e3774091904d05160a0482c903b0c72020c01b90328c7316e431c47b9811213fc1f34255821a020412a474d9572516c2d5471187aa4e4a352d46b014116ae205887a89a70c6438843a3803216aa088c5a302210dee352874c8697009c3dc41fd869607f200ec01d06f507a61d184d283cb14cc0f2416182c222ca068c9290ad607a2045c0d10115209e0f58a82903324642ab43a181e60e823ecc33b12d51476951851c84ef080c13b449d893a0e52166c02705991c4601387108b5700743ec41118b56044224bc4d5092d0dee007837a8f37009c56b4755a4e61e6a10ac21506e51b760b486dd297914062238431194906ce28081b327ed1d3634283508d771d6c35f879910311ace16784b88b2f151c18f855a83cb07942618596891f100c20083ed246507ee2ff81fa870f07640ed81dd13f90e165708acd209605cc85943818eb2135435d436b962227fc2278b1285cf216c16e863d084a06f40e5814108420e041c285db13ce166c4a882e7034e0dac2bf87592a1a53ac1f88fe7076e48ba1b5cc4505cf18f421281bd0396050442d82bd13ce10841c088f705ce0dac3598cc90eaa31921b5c63d084a06f40e5814110b60af44f3842106d60e044a888f705ce123c2f1859b0b22209c5fc87f510460e1c3a6482798c2113c631474da6b224842278c06891f0af453c89ff14ea123c3a688270ff62fe452d42e78c7a10940de842106d6279c2bf8741124e29e452d89ff14ee123ca2f82e6924f269c0f383430fea208c22389219626123c66648f794e2111c65c485b8c7a10842ed85e704491d7e96c8aff0c411cce01982090ebe1e9c21d89208b7b216c9c8880888b30edc2da803300a2500c10587a9088e2b8a1fac5bd28fa180c22c89108727083c03e8bb700ae016c0c54193800a4a5402181930aba2a720fec1fd1bd9044e08982b286734d0c1e64005851a0fd408d833906c600140498eaf0b7601f410782252846091412485bf0d6a180c03b85db161a0d341c9946129f10fd654e9295067206fc395857d13750ce6a2d828d0672010c9c4865700fa083c0df8225255e180474280e301950ce61248391000a024c75785bb00fa083c11286010672046ca3084031b190ce63998339153a4d5494a8d63045e3a142d192a714a20fd243ace8d047516161dc85890b0a3a52410c327064a2de23c2c21912e518a62e189c088d3409481d862920f50a9e968878483db208458f414383da03cc23482e1028607b4297831f27c24c6c04f82a690df14bc1cb446981e607b4297831f27c24c6c04f82a708d21ae431f40cd819a24ec23182ab010120b632191108f730594976473b8a7a25ea363c1590d8d1bce06d88b08b6f1ee424f40638012018c941455d827604e44ad455984ae36ea037c243024601ba2a4c5db09a316fc715406f90de01ba1cfc39f249d0b4e1698262898302dc379440d8b7e1ad44a68e8487872f0c8d943238786498415c42a58946009c27a88ea84fb42348838475221508be071866b02024cb411584f309da29fc1e3422b879a26ea0b8c9a913750406080815993524d32080c1010b8e2fca080d3430b8e0cac013819f1156202412580110c9a04042e384250676521432c8322829328245808ad3279e2d12080d32d0f15038e07185bf0656009c5fa85fb0c020524996866704960a7c1118221047242840ac86ff0202043c0b8896d150a00aa0b8c5bf0456276a080c24b046e08e408080f10ab1040601381bf039a23dc09680f7020200aa0acc0e302920cac0138bf50bf616fc333824b21420a7c11c822109a2495c93080ef01ee00ac03083bd19b5038e11180e281e31e2c1bb873a81c7038c996832b004e05245fa822f270a2c34078822102b24d0c1e1860109da1d9c553840c82b3061c0c6809f09ea07040778aa281c70cac148822101e20524195822f113e4e1404e85bf004e2fd42fd82ed0c020e44996816d0cb20a7c11f8223270e18841e1828704fa51345d280bb02b213dc5f994c909da1d9c15281711fee47148b985750ec6014407142a5924e26d20b8c2a50b7205c49418fef02462e62152d12925f213c42db82a488c700ac10b827c81e30cac5fa932d013a027c01382a704460884078810182021e2a117c09d013e0cac0138193032208bc1539522845f08fc9c382210446152428d8bf50c0217ac996855d0ce60f0c9ea882d045e19dc43a84c1182630141a384c908c5) (ReplayFast.packedGroup 6 0x80422a407998fa1804688874f151e17ac60a8f35060212a403c886b0ff609e2180c6011a22305433b8f3518fa1d3c54781e70bd64b341808c4301e62e6c18486e929350c06297828706021b5c36d81fa806b010401a403d807e00f474b408d906602341f29077161e07024dccbeb14762d5c0c08bc6936b1d3c3a48d368e472f3c5168bcd17a22d445e0874b01324d4a2c0c03d1c9601b21f5c441087e2aaa1e8c58114da29cc53d8a1704260f44187840b07d516062188b7b1942160465345138e46144a3a6c7270af914b63a692428a5714ac2968b808a5714ac66249a78e4e10924c3c9e1005300a459084311415210e223842f143120d6525867b089a20d23e6c7cd108517162e29001130e516c85545c5930e42ac20590b50b8a0fcc20490ad21661c14a254987880642d4124840520011bf637e81c88f0b14bc2c8859b0f0922c62a188b11c1925ce353861b0c2120a637b86ff0391044e10b81128e171c2c5638ac88f3b4e643ce458390524b62059c4250166160a471c1b911c519463ac93608c97192c9808fd508f63fb2325cf7f1f0611b47c044bb9352092a252c1e70c9512761b384bb075f2604112438b87160ebc1d68ffc8717486c1dc8fdc8317109c0e584a4822b0e2ca3c81150315125601994e0872b027c024429989de2e542744069893a0e540348651092a0a62158c2b10381016e02b805a8193010c10b81172512020406443f7a4120fdc915497189321dea4adc32b12b5197e254865e92d70f144dd495b850e0a040d6494d902e004c05641ad804e1484117407b80f606b2441c07b11050cce03d8332928f01ec7b0494180f6514249dc07b1c45241e03d941e908f01ec9d547a580f61e923cec07b0f391de603d87788e4301ec390484380f6211a3d1c07b10851c0603d87a28df31c0437c81c8918f199c337833a911b032446347198e32332c5c1854119591c66483888d1965062e0c58bb68c2316fc1c4829e863b1844383893b004e0c72308c7191222184249dc6290dea073a308c31d0b7e5514308829e8333151c0af81ef033106d62db81b51df522261d685b306bd184630881ce8d4b15743524237935208dc12544cd91122af2259c4cd09662c9a02dc05b042e203249ccfbf08163daa494d0150816444a482c52f05b625c20cbc23d047e24140cb4927864a4c6a490c0f328ad245e23592d89227139c67082e10796289c1439332921b2f642238a3091ef0c9c898835b12bd239e30e834e91bf0afc600488f8e9e1ba440946cf8d9e1be49c141759f0e05d47bc4889880a100c8174255a04a223c88f4005800a09521c0c0050701221600288f6873f00141cf4853800a24ea063c005018d033600280cc8c53001431443f5800a0fd22aec0050ab914160028504903300144a6440d800a10322dbc0050b6d0e36002838c8937001424d480d800a2732405c00512251fa6002895a874300141d047c1800a24323ddc005130d1276002849c8f3f0014406418b800a062a36fc0050dbd1dee0028946872b00141ca4771800a206239ec00512811ce600289168c37001430d43e3800a0f8a334c0050cd11cce00288848d5b001444444fd800a13f2355c0050ef515a600286aa8977001435644ad800a15a2072c00501c90176002805c89170014245434f800a0d3a255c005095501a60028068819f00140674399800a0e62040c00501010e260028388870700141c142f1800a0bc20e7c005039d072600281c8838300140e0418d83a6063426384bb19f506362568b34830f00140c3889d031a0172395c3cb24fd1c3e6ed855084770014282823a8cf30eb458e45f1a2424d9c8eb44f984ba359225ec66709f1124e0f887ba870f1acca51889a81531b14054437385ba0c640e34151800a124c0a84233817a05cc06f400385ca16e43738609062a1fa43f687bd0f5a08cc0018208866f00f43cf42898f4e1d842188372839b073485e82890816400a144c28928b642da189c027053e08ec36b827a8513073420190bc840f170440441d1a8623b4425e8852839b07341249002839b056420290b6838f009c34289af1c7e086433686650f8106fe0df8cd9089a32720dfc43b086a32ba0a0c939049501ce3a6921a80d700143828912800b01cc00295c88017237c4734005870e088c039806b0016357400281bf038e38dc19b8e39048a081c116956e80fb19e44dc8b22801706fc039807d00d600140e683c10282002c39c83bd094a0a24387407d866e01ac002839100fa356410287a90eca07442e885b50be20c4c3218d8c86270cdc1c8807d03a2174403580051ab208143d487650b6a17c43d7877500e6014439986431e1e381c1dd8313001507461c8833700d60014144807300fa1cf40e88f5d1c02362430a812500160eec213878a866f01ac9cf807280d726a4035833700fa37443958dcb0ba20d2442787b11cb63662395c06b066e0e44039807d0782002c1118da70256366430ac5b928c101ae19b807d00a20e4401789a9070e088c05b806b0eee1dc442787a90c2a3d749a38e368c2b01f402885d128060d2471c4387851201cc0e6873924b20ef41e08601094a002ca118766866f354c4d48920851326a4039945b05121cac03981bf0afe0f041dd8391066e092c72f83870c2a081c3a6461580fa01446e88a1b1c71081e03e85d10b62)) (q (ReplayFast.packedGroup 6 0xa62442c09f013a23522fac14d0be9220e5488a03058a297a433c0a712192156632830f170d10ce226843314ba280415f8a4282af20440ab9413219119ee61585390a9901f6525867b087601f236cc6d9089611345a246d99416112450446d58daa1b6448b483d829a1b144414737917a2dd2398c7370e61149668485248c23009c39285d90c2120ce66682c518c5137626e8464806f00dc84446db925e3dba18dc31b135e50a410c86db0f05096e362825a905b136464648218446295a29bc537106520764ab91e707da475a290c0f30a411e56a2d83c682cb0c6413686b32946044c02181650f2a0bca32dc65b1a7120664ca89ba8fef168c41e861a8f0b02dc1d246478c8e222a09fc109027d1a1e34088848a03110428043178b220c5a088c687022112563a989b48083010424a401d8036007216ac2d50f0916f643388fe87032624461420389c20e02066c203019903c607889ba893701142de407b8a4e01ea231c20308c507fe0ff849a8a7334ec29c472d8b7e2062391c02713d10c5e2ce831687d70fac4c8455d80861572346c26d056511c634690e5219211c486e468daa4211f45d04689905a444a1adc35b048a09248fa435ba0b2091c844422984521a34344835a8c8f1a3447b45258a4a2e3c5ce45f59c1a0c3c9c681f4834737140d185f48c5f199ca3782290d1a0d6a2ffc1250b89031e02380c6893b166c30d851885cf0cec17385fe875b4d9c0fbc07508f617120eac5b3075906ae273880e81cf180425d8bbd0449034e023804312da075400a8011001e226c5288287057a034c1108fe5001e0054008889b093a0754023804301b20ad4339868d01ce06ac120852281cf0a842f58307064e07dc03c80e7117a191c69b8aa9013222c2073c62f01cd191e45e82c5136a14fc505872d15e107de19383070542191c0fb82c50e46111c4fb47238c6a536c22394aa83ef0c1c19386470e960a8425887230c5e0cd431a81f710422d8436289468c8f0a84323862f03ee2dda323c8cb0ff21fdc3cb8855137218d432384470c4e2ab2291ce5f19b5127618c849c834f0e440d3449d81a608840ea80f5057a26bc52841ab849612ecaa240d381ea06ac15e8225093a08640238043002a034c4ea866f0496199c8508cda81a70754021804700220af4112820f093a06ac4b685230abe155477d860d01a5148e53e881d0a4518be31785430a7e3202317cb790a7a2dc2291c2bd01b205fc1a9c2872511039e64c80e716e905fe150817e8357127415e8225041e0754023804301b20054008800f060e091c193889b113a0c6414182a125120d4c0bfc5230c5e232c3fc87f10f2e1f0c09b817f265e02640d58a2b08d22952465c341258e26d2317c8bd0c5e2e745628bb5115a2e9a317c74906821fcc428862e917b2ec41628ac08c5f25ec2238a128a470a840fb8a15088e2dd20fbc0e71932111c53540e783ee299c64b8c3101321d0c07341f783ee111c52640d387d2034a24ec00f03aa0054008889b14a1075615e80470086003c0ea849d044a08742c8859b0a4618bc143828f0eaf092c4818cda8a47003c112821d0d02166ca3a804300221d5c29186f913021b4c9c147dd925a4e0a24ec6b50fb907563ee86b50fba003c45e81d5093a010c00883730cd60a3ca4288c19016092a0eac2bd0fba1a1411282190e5e0754405804300220dcc1479377049522a611e88a8917b011c3ad875700860054008800f113a155c4dd89a90ef920ce45a88cd11951f7615e87dc901f18041e647dd808e003c40787dd0455203e332828f00860054300828908d61cf412544b58a0212d21f7c77d28960fba3eec6bb04491e866138aeb057e2fb2396c14d0fb91bf629781788dd3138c48289f08daf3e6c9b38fdc88ab1d244c78c74873f19bc1cf41f78e8a189c0fb40d7926e108c32b865901ad10e622a843901b6271a331c27f10e517fe21288c10fb1148e37a86fc875b0eb440793a7111113066b083c6826b130409a844b0ed913062268449148e299415f8a08896b10bc536443d89e62d1c03a431d904e04cc5b9407580ea3ee2144c31d28a6198c4774075887a01d48e182891ace10f4945824923890a2625a82892532469a144c4b5238a01d48e1910d0b720e4401983bd044246bc8b6820910da0a248ab44b5849210f621e89a9087a4124202934d234d10f6949904880eb01d48e285eb096a0f34946840b20920fc421e44b580ea4714946840b2092100c93f91a680eb4a444d4928d016e0904123910d22f246642da840500ea029445e4473805e16c41db84c0887b4d148da43058c020c9c74241df967a0c1423940799a2231f415e8f35058a2cb43c280791a1609343018221264e09b4621825d120a2e6c3f2843c80f33cd46888c7d058a2cb408582bd151e079c3a7807919fa4dc43478fe51886243410780a703bd10f63378d1280f33cd46888c7d058a2cb408582bd151e079c3a7890d014e01e4445934f1886083c0efd4b317360c240a6952703be1fc438b884680f32a3c03c8301889632ba03ccd11096a120c2b58c7d058a2cb479a913102160af429781fb29662e6c1808079060e4c5c28d853b0a4611546898d0507b62cba180c7350e5a15ac136846518860c2498b852308aa10f4682407998fa34441628b2d057a0a442ff852f00f209343d081131136) (q (ReplayFast.packedGroup 6 0x49e41118221048a4e141488599104236ac2764143877e0f0435a85bf0512050c3be8211042a0a5ca3286711df61954953851503720714926857c852f084414483c102861df42fd84d50a5e16fc996875905da3c1c2be870d015a06e418285af16d1085614492b52556168c77d8305020508460a183bf13de1ad41e0828909c600a409882890efa16fc111822110fa01f409181b1021e0fec99693e48287088c2fd8289078216fc10a81430367336c12590a10cb2240a0a1c2150d6a16fc0a1819308bd050e2b885fb0512138c26a852f077e0f0435a85bf028612f42d187f7126e01f441c4143844214bc2df81430b4619644a1414389aa0a2410a8103265a23bc37b86e1047e08842b8851b09c614bc1df83c107221ad425485eb03f6105c0a1863b0c2e084441c81b3037f277c014842f088e0b1452e41b385a20c0421881b28287181414981c909f61884339802d079e4ad420a8143037e100c14b87ab22290a5e2018625088e2dfa0a1d51f052e050c18489cf04fa2404223840329ce4552184c07104fa1eac4804297852e01c41808c9716062dd4643932128350c0645e830918a60b1457842d19416299c162896e852f111c441896f0e961a6c43487ef052e0b1450a8a6310ca298214bca0726a227ea132c2ad261d085635a87090512138c1e085bf044209140d88a511de506ce5b78c2918da31ac57c8c6918e6053436584530365084640e92b5113106fe8b1821523c106c62c788f28303226c31f414b8512050a0a3c28f0b89050e7df89390806516c7d94131a9f2228a082cafb15da0c2455d400583e2136400240e786424e0203cc62708b901c663e807100f20b440388079151e255c3c94071951e084443380e71a220a5c3fa87db0ff2051c67e8071065e2a3c1328b9b03b6050ca818caf049a305408293bb026209740a6814f188624b4682414381ce34443a782970fea218c0a393eb19f9039e168807181ce344416e80e71a2219ac13280e71a222cb40a38cfd17362a3c68981830fea1e345d98071195d039e596832f04ca2e6c14b87f50ff21f6c073814b0286344a0a3c32f04ca2e6c0a38b2d0362344414b87f50ff21f6c0c080e7028506060d88d11052e1fd43ed87f9028e2cb41978d130296039e54782651736076c07382cf0301052e5968a8f04ca2e6c0ed80e7064e052c0c0cc1501fa060409841b1922e1a0c0d88d0b037e0b7423f41bf85ba2a3c0d88d0b09ae1d6c1328b9b03061fcc42886830a5e229c332846b04be341436a81c90c7606fa168c1b11bb6342a0a3c14703e208420a3c21109b2043416d8146852f09944098b9a80e318040384265951e24544828b2d04ca287c688829719fa2ebc63e4297834a248a132ca8f088232ba12cc0f3054d084668581b1888a2a3a0a5cc7d121a0cd454781e7014e0844596866b1a220b1479787f9045e2e6c0a581b10261084616a8c7d151e079c168852f0c8e2754621866b1a2201e43a78f2f0ff21e5c290890d17360dbc0a5830904424d3c10893848297052c0a692c1188506c668882c503c606c40d480ff19fa3f949b8868f041e2434621830929361fc43e188470e2e09620c0c867151d050e3fa87db0ff20c3c54781e7065e039c0a18c1510ce04c407f8cfd26e21a3c4a38c4282871fc40f3832f01fa219c3bc40e7829a053c6218d050632157c1ab84f9182901c654786930cd631f468981e704ca01c43a48c4306860c2c3fc87f10f2e039c19281811735039e8ce9105102216d43d487650bde17342e5890680e309943358d130d260c640388b9b061e0a5a038c373182a0c641328a8f03ce14bc3358d130e920d0c3f887c30fea1f6c3c6890d014e050c5968301195e200c66c807119fa3c749fc407186ee01c427a80e686030e445d98301114e33f214bd19d220a20443d487650efe1232132ca8f121a029c0f382bd11fe01e45cd866b1a260c3c1328e0d0f261fc4342837318861b140a6884684cb2a3c48680a7057a01e44978c15052e310c1128e0d0fe21f0c4868c15041e35841298265044e33f436e8105065a341203cc8ff17360af468880791e6a0b143a78b2d02162a3c486836f1a262624993868d04ba1f924c4cd131c1a1fc43e187f90f2e029c1078253044e263c18c8988931f344c70687f90f2e257c4c4c18118850dbe053913105aa079c29783270c8e005c6218309029a549c3fc87f10f2e1f0c112820f04a6096411387170496211c04993850a360dba401cf1d10051f963f28c4292af2624433895693130af408594b3125e2e6a4abc2bd0f262cb41628d110d0a23fc1b98b9b188605341848917128f079c362826b108e1fc214bce0d0fe2077419787e5029a0a5c3bc492f86e64ccc621825d0fca245e3358d1291ff31f447f89050f2523fe1928a8f121a029c47f8c4303ce14bc15e8521165a08bc1628d131a22245c13586c50d0a1fc45c587c3108e22140aa8d051c0a342c22580e7195d23fe19288fe922f0c1c187830b1736310c47fc8ff01e6050c3598f3491ff0af43c98b2d038e0b1468843018602342a47bd0812042249481545c195ee1f9457543bd8b820ef4a8d48ef8aba26ca46ac3770f2910a6043808f08510a264d48288919b03cc0a248cb8d2a173472243f593520fd2461c9a91de522c67f2888b269e0ae427584ef03761bba445c7250d0a) (ReplayFast.packedGroup 6 0x5e408883bd009106ce46788d911e20c844684187a2b2471c30a910e828f088c0a5805500ea009c0c38125028d061e013823d02ce01841428095030e2d245618b4d160a22843f9885104be2d0440d8af30a86096a0c3c02700aa088c03a816700c20a141838221012a17ac0c3874b03661a7443587fb067a12c20d9c673056a1e3a0c3cac1166e0844581407780c201da084c061012a088c02a85eb00ea04240a583b5162a2bdc10a8adc82cf0c9401340eb80c201542df80eb078a0a54a03897f031503ae2ed83770c0502a602a8391004626dc9aa8166804f03ac05480270046018411180550b7e01dc22f8043078a061c05040a9815203ae9a1806101d502ce111805501c202ca0bbc90902ed02ce0308095044601544b18821044202cc4ac40e186fe102c3b140a98512092c0d9802300c2025411185bf1de61df466d80e11a72187c05488730b1e19c40698206836716fc13d8289036509ee02a85db12d5081e125938304f624d4a5d402385ce004402a820700c20a242df9407052a0254011801100aa54c403b872d2ae22d1c4644207840e0f12173c22300c20ef414483010b7e176c173822300460804110829f0cb2250c030809514a10c8633b888e860320e40428ef285cf01842ed80190cfe208414485bf0c060ef404a822300fa230c0428838816715dc2bc8725294902a6081845e80c317e4297859f00c20a3c143873d24e61abc353861b0446088415a866b0c020d8c1808289012a01544dd80b3164a25144cb8d931072216419080a90e8a25a2030c3010c020a2404a805502121d8c173806106433ce4220876c80c3191403042e78d5e1a9c2fc852f0b3e186c33282210c02088c02a85bf104219743ec81bb07ae328a030c6af0d4e17e4297859f0c361cf4332866b0c0201542df80a9194604d42e982e7118a25a40e78061089e1b041838e4d0fcd02a60598b2507ae10cc0dc897713265404418899701521e82184c32504950426111805502110c06180856b0c020254184844906d50c26180856b0c02025436c8b1286030c042fc860105121a9c35782450a5e167c30d95c919b502ce29780b286030c0401385f90c021a9c357809500aa0c245898a0b0b3e10d430d8b210167174c059430987ae06f4184843f13fd0c26226843b1612167c2e9861b08490c1622389fe86030254300841e852f18ec212411d823a0632084c14b0bfe01d2072d441049502561118055028a025408486af0a5e088c02a85f9052e03940e789730daa508454a951681cb0a5c04a81090bf2088c02a92cd05a203940f88ca285a314bc2e942978212025411180550a5e221c6ed8bab1945042604a85bf0a5e088c02a82950c06514ca0380770bb6221c39686510a5e23d4651409585a24d0c16880f50212199c079822300aa16fc4438095052e0c043c5429d853a0c14190835d061251847e443219f8218548eb430988da0d74a308fc6860b457c8ad846d22b90c0602a8c8c853b255488d409585a20a1c084852f0b7e17ec176866703f60a7402a8223110e4b34144824b012a1864212876e853b0a3c16842158cee0852084c2d1051e088c2df82d10c02015496680f30212146c33894650caa145414e812082130b44300830104420a241c8811b060a088c02a82d10c0203cc29785bf01ea3beca3287bb0aae07c41cb855504464ce40848055259a17ec29785bf0a320f7447643059f9645848f9861522390c061118055259a03cc2df80f50ce2267c59c8a1d06021c9c22792a918a10c0677d80550a5e16fca3287bb0ce2088c44383890eba07c499c8397021223b421283dd0dd10b46111805502890a5e297833b2aba109210acbe328763cba108c675111d077e3b3810308c106062ba87ab03d905e6a3281b482cf17c420189d11f82445430a915a8287129c27640e3838a06f42d285148163077c2e240618c1e2b9201ec03d2121015602a86b500c213442eb85d90df221ca030c05509a21ad4439805509a21ad431485d70b420a542ce840d0bba15242df8061044602c493c92ab049502c605886d12962145c2888b2f09e607140b393110746226a058c9bb27021d642be82990376129c49f942105210186111805509a21ad431485d70b420a542ce840d0bba15242df80612702040c3ac839901620e744f740b18d9e10a4125406189d213cc4b388f50162060202ac3bf0a5e050c030817900aa038c2ab854f0dee1bfc28385f705e212f2071c055077e05e403089a90d6a16fc0718671126a270c19286b50b7e092c111834d08bd01561df817900c2050c29786b50b7e19ec49b84230cae0714071805482f3050c3c5406180c208444d485bf0d6a51940a1852f078217ec0bc848f0d7a048490183f1243105e61e082110b7e0fbc03083310d6a0914075c5bf0446117a030c1430b7e1ad4108946507820fbc29783bf013e02743c580eb0ace0c94986822102f21c7c5d288f500c250520bcc4ed12ce2272075c17901ae56cc07584ec8423050c1df83c105121df4108878b0842091444f421181c60f04144877d0bf6050c29783bf0d6a16fc1988211053e4a9c32b927b0372070c253952309d9084610883c105121df40718331028614bc1df86b50b7e168c47a81cb839606f43be822304420914a91887d270a0ae4553421187820a243be80e306623c1c0a186b5256a))))) (q (q (q (ReplayFast.packedGroup 6 0xaf4038817b198e130c2998bac82f7318c038853d05b62c4c15e81e30e920d0c3fa87f10fe61f0c428831703de0b74666934b115a0b0c0bd8cb9181230e4136811705763134177820f044e028c1298bd4865b01c4702932d1982333c29384548643402c82581231ee90c5e0f187490dc226841a087f90f2e2e1418b80710a824e8a18bcb85013229da182c01d04490bc624c89c885cf13541e64027804e2ada16ac897069d0b1e06182c70faa1eb410490f50c1244ba15cc5c708bd0ade82a840b23dd0ad688e82b308024452159c2b52b92516c15b81d30b620e44159911b1f1a262c32182b9220a04ac57e955885730adc0e9945b202e3e34239821f21d50adea20840b202d0ace159945b202d0ace15982b582b24482159d4551f1a024c4c582b3222e0eec15a42b3812651540e98f8d0c8616c44c582b2856b074c3218f8d076e29da159c02f0749074e0e991f502b2475420083ed23e247943098a9683a70acca2d81d28567102c82c41d3880647520c6c125039904760c6811d0966074a14ec3b9024a2522085c9bb28fe333408581dd1e5e1fd443182db10ae01c465c8675095e1a7a14bc6c50b19005e00b93850eb20e7a09bc68d0f3d0416143866f0209044e1368113026d09ee4dd810b821609ec1628b13021609ec162830484f729e40858b15088e20ca085cecb04be09ec08541b3842e04de2978386821724140858a7b142e0c3c70685430fe6214453b862706b1042e48282bd036604dc482810b0a3614ac5ca955311621c94393850109b236ec15b842708ca038a0d9c447170904de16a8905057a04dc18385ad135e257c2af826d28da34e40d983d0826f079c3a782bd06821fe43cb8099026e03644bc427b84be09ec4b2932d0eb20af4aa38b9514f2285c538851b0a8a29bc0ee8a730c5e2204527427ba65a1d6412f827b172a146c223947f057a2e1404c8e990c5e30e213dc447291d097e376825f088e3c0212fcc63088e1bb210ac1db03ce2db2108c845244a0ec45c64207a63e030a0fdc6d906d507a636382248397091c0e541df8a261224a3284d70159072e36382908367545412b842083631b1c1249013080a0fcc87e90ff262a542c23b418785c2061c30095c8830f57242738aff0b8e061c023828706d20f2c4438425044a143499a41878d4657220c0d46b111905e666384c3175904be097849f250e128434581c30705059e58588df18b5052e00e8798828f04e409d850500b60cfa088c5b124961eaa087c225021e54ba061c0c30689043e02f83ca82134ddc0e44105856e1efc16993851df500c6439821c801b210449c80eb010600349a485c4801b00c4092800d208e410c0f4848500a610b4222856d06e103ae075840b0812471a075d04f080e412a006c40b236600348df40e58ce21bfc37b838c816744dc8a483ff204502a697a8c74812b39bc1d2884908622a2a030cb37095e2d22015c9cb1419009e2e08b16804714bc25e401d8a5e16fc01380b30dee018437f839900aa0074111814b00460f1403a82890442025441c88c3069a171409285df0e5a20e4384861f261e14c425f8071088e280a011c055044601d42df80270dee018437f83990e120a2401183bd28b6210401581110c3e0392015c1030afe0fa41f281bd0c2e109a00ec52f004e02cc37b86ff05e216fc02a8223012a0184110801d097a516c1de8709051200ac38e861f049500aea2d86ff00563f94528402b8cce4d0c070852f0ece15fc0de88f50051007604a8027045e16fc05986f700c21bfc1cc839105e21c24144852f0dc2008c110822300aa03ac08484bd0cce18143b381df0afe06ec0de8147082e043c15982b9050e1cd44c3801d084a397c015836d005a02a408287630256049c2018f7e828f1fdc14b807c8213015404a80610b7e009c14480b30dee1bfc1cc822f01d6008c3b493551e0e02845db802d11da01543b485bf004e1bdc03086ff07320f1404a822f07220bc429786e10442088c25e8667118e181497b877b082e02a4082876309e2100c2dc87ab1fae154c8b34105820a0604325857503da111ca4040a9812a009c11785bf0dee018437f839907221c24110822300aa02a4398829c81670a2402a81091192042404a8027051202cc1178055004655b438e861f06d9042604a8027051202cc084806100aa55c411082230ece3f9455340eb8a5e0184110809504463f94075807c8213088c0a5887d00aa088c03a8061052a0e4401395710b7e088404a83bd2686171409287670212202475d9441002621040c38b1b08f20f6c58c4109ab821e2a059c09500aa009cab880d1051214bc0308223016601d443e83bd268604443fe81088223018404a80550b7e07ec32b85b70ecd02ce14480270a5e044444f86110046018402a80b307ce051c3be83bd0316092c4a6865a828f008c05983e70512009c2978111113e184404a822f00aa55c42df80610442088c9aa956f119203ac55381cb25ca0c5c5d440b38512009c2978111113e025411780552ae2008c03080b326aa028402281cb137d02ce04a8027045e0a2402a877d0e3a4d0c0bb80b28223018427e85fb0979009e2df80610442088c04a80270362294203bd4650ce2194c25140278bd602540308167044616fc11081471fca015403a814b004e0a3c2e28125036601dc01182450ce2) (ReplayFast.packedGroup 6 0x102c7fb402b80c200ac03580b3270624d44f5899e81670f541ab8a7c80c31c741f483d506ae29f415b402b824a00aa006c80900220d840ac8391108201d449c814507ce00340928377005700ac2238061165900ae0158a02815b171c40b95c902c60154a2d880b001e0044009802d015a00542ab855509c2138c26a85730ae2519477d858f0e661f7414580b30a060f9c20e81c1082a046414980e3125224e410287a70ec21f3c43f840b07864722071c055015a5724a2d880b102e004400a85550aae138477d85c70b1e15c439987dd0516003c27183190166089410784d507ce10742b98503038203ec18386310a360e44254817f01d6038c15084470816220c0a189fd13ea283c50689fb092a536c34a893a8287036c0918a1502a62892071c0e3006d03ae150807101d61cdc06d8b3715aa2bc45a58b490cea029c4a040eb9416036c51140e3888e190c813806f1ef102ce2e386710caa163c77d853903861efc1d740158b8e572400a84e1015a15c440b80111df6516c9a1819907d219c40b180b3051622ac2118668802b02b4ae48817002a00442e381630a9a30ac07186a90d62136c4a6849d0cca276c1f3833b05a9038e05685c710e6163c77d8817002a0044007945b02c64d0c07188b711d6043a071c055051623f461d40b3864a117a056c1431016516c02a95c90166138427386b901d602b40ba40b381c6205c00a80111016516c02a85c702c64d0ca328efb10e6066c14580b307d2246c0e19311032a043a0cdc0e30b8e5194405945b00aa058c059865b049502ce059852d1212489c84383751ff50656ae495331df6135427188170022202ca2d8163268606e40e2857d0e4e109c1f38195051605dc01489dd13be210c5d78b74832b058c0e281b90afa1c9c21395c909c603ac0144143a8b64d0c59d410f8b8e519477d814281d74d0ca2d880b01d62cec071c817002a004c00881632b92171c29b85252a66077ca328efb10e60f9c071891b084e06e43a640eb864203ac20590e702463fea056c8b504624d0c2ab80eb021e1a4c0ca80ad02c62bfa056c6930aae4d0c075810f032a058c96c80ac832b102c52c41759582110c55f410f82ea439c8a49087248602dc03740ad8ad20d3c0e785c7101200440098195033655a4056810f063205aa087d5690a6e19942e388090026119c087924926860a140e580eb01c205140168011001e38ecae481f30339043e9a182850396171c9248809005a38ec08795c8833b1a4c27b841b04a2070408c829305961f843ef87870f5a081484b913d1cf64502087c0eb01c21a4c059852d04161eb43ef82cb0526043a0cdc5c71012005400781cf069e38ecae485690aae15543ad88a717b615fc4698687129a06e40ce4195869e06542ab875b0afe06e40cd4195839e171c4048569069e55a429b9343028a005471d92492b9219940ac80eb032a03844e38379053e4d0c2b4834f0b8e051492495c9046e16a20cdc5c71012005400781cf069e38ecae485690336155c2aa875b114e2f6c4698687129a067656f83db0a31066e0e793430ad20d3c2e38809028a005471d92492b921994ab4853702b203ac07089c706f20a7c0ca939d0b51065615a81d302fa415a056d3430ad20d3c2e38809028a073c009800f1c764924ae48285039603ac07081950a2a02b412889c6832b0a140e182632a5e08920bdc47b007e0752035cf8d02f63f040ce817b1f8201ac0ca840107da3f2c7e2864f182e15140b8419582f63f042028f6c82f7066c0bd944100d706540358fc0833b100c7e7406b880a10041f68f6d1f963f141a6806a832b06540cdc1591f9d0656205945b1ed905f620581590722024c2da8fcf016e398c93291e107760adc0929343039901ae0e981cd00d63f2433c945b1f8101aea2d8fc1080601ac7e7417b88163db20bcc521045d053e19281ef02be151c0a793c50335053e192819d03362d641308322825316d42d891208217078410a890515ed03f600e88a6801703f45898c6302f6042c6678c630e9203f458981e3001601c4297853d062e199433681790686096c3fa8c391046057441883df02ba20c400589bb0eb6053c038852f063611ac60486bf114e12a465c8597025233020bcc0fd1626053c4dd8c630216333c18b81e300163ce4342831b171630e4442830b0659042e335800a81fb002c6ed89ba8017042c6668c630e9e05e45c2814f00e22c4ca47934b01b622b400585c5197203f41a98c08821705e45c2810b18c505e6482948f199a053c589934b045e333c03a84ef18c6078c9bd81790cee0c2c6049371187105e60388b13067a078c9bd87f30e2a214429e8194829f01c415e813d029e331c63192a303d61fe441f8179170a05f466684cb0656333a0bec179170a0af40a78cc718c64a8c3fc883f027a01c416f8329162607946674179857a053c6638c6325461fe441f80710a6a17540bc8ccd05c22c4a0a7cc63029e1d6c0be8b1309ca2a7a0bec13d02f70c945c28071064e0c6466785f51871053e09e8327199a0af409e830718c60cf43f9885100e2333c1928319170a0a5c61c413d98c60b6c58982dd269633340bd8ccf24a24cb45c286c7020633040a780710a52036c0ec8759057a51fc797813d00161fe461c80fd0f2e1b4c604817d051a5724a7b82290e7210420bdc2db1626)) (q (ReplayFast.packedGroup 6 0x3a48f591e901aa23848ee856300d5022602088cd01a101660448058816b02d47d9815928b624e205ac1051f7602d47df85c30e0a512c7db813707f23daa082c105026f02d41248fbe820b103c7b540b586aa100c7d9408d8c761882033c2db10ae07c448280f501da069c2728139020a15c40d9821500ce166c2c985a30c361a4409b850b011a1aac1f080b500ae089209bc59b0c2e07ac1ed8dbb026d08560d980ed01ea080c42b8a990df906ce07681a709ca0414190836307ea03d414a806719b504160d380550602069c190813909ca07c419f834104be085408282871df64c9c12581b30475085619f81a709ca0c0412f82150c190d060d384e506020cfc42b828304be222ca89433f86c6267442b8a988603069c19083630a95069eaa981f101ea21bc6ed8905066218cc1b18857191a069c12f830107ea244461d433d8a8e156a19dc83103390cde2fc86810d7d0836263820c8357061c0d54331801e00644a281f110dd0cb62108202863b004418e430d972610c4511413d863204f214bc30d052d0cae04f896c86471b1c1254165859e059210ac6c70429042e0f3810a82f30cac0bc406180be0182190c0f30ab906c60d89102811b184c046431d8dea1b3a18dc23f11510c5e4b881c88627008418942f182da216a064c0c91fc9071e16b81c685cf126cab7407b8e8601ea15ac8e70339098e3138b0284b303d40244133a256485c2e791f8808304cc41380410639080e21584b5001505f655282c5138d058e1599114827b267c4188142822b10bc52e40a58306284201bc0370db6102c7ee4095909a100c1f8916480cf140c15a86aa806f101436d403582b2516ca2a8035006e4d0c0ac945b28aa058c01a8067248e02b411880951ee2311c7b240958de2029480d86430129029632186e11cb64de408840678de2491c0339026806b03ac40b8011015a1b840b1945b02b24d0c2058115006a01ac7c38f9b02e616d419b82e307e6092c4e18feb0c3e0f9a01ac115081603ac11895c902c605649a180b7006a05f42da886d24ca001c05290d2822b102c118816328aa05647fe914b245202dc029929a81d70454205811501d602b4384816328aa0564101813d0812490a101c115015a1c240ac84091ff504f605b92650812489a08ac0eb2686516c923816328aa0564378811500cf41b48448f791dde019a08ac15928b6515437880ad0e124d0c923823102c6101c01b80e320d202547ba40eb815a1c24a2d815901d6408c203902681d705642058f9b006b04540ac80b728b603ac01a411582b202b43848409229103ae056815926860acc49980eb0496102469c91490a8a28842218a2281d7040405640e582b2102c01a84092292020c89f8f9b016e4d0c84d945b228a04942378a03028a061c15e800d051632341598259126617f201acb2928b6212c20583f12039001601a866b000a00f416d84ec8083079c510403d806a19ac00282db09de0b3c9968667048a1b1c08184610446516c57782810cde0a3411f8795007a0de40bb8175040500f65db945b256a0bc4a4a882929a62ca424783fb0052248c3e980db0e7e101c9074035806a4cb45db8759048a516c33586670cde0014111857f12960f342bb81bd027a03940e184b4806b516c40c40058446001499682ec800b0c5ca2d822305ce001200bc035008200f2002c6670cde088c146828128b608fc18b8f07048a1b1c0818467002e1bdc10f82630286181400282a1059e1d6433586e1022a18ec41484fb005a268c18d832101d61eaa190c67304461b1c15e85610aea25c44ce813d088e29e49bd8a5a86371b1c38d813d01d6258489740eb8c8603ac0e94115848a045418d42638eb209142cd848b0bd2098c26a831b933a12d409e40178cce09143638317020600143ac945b051a088c44f8017073a087c2f487d10dca268c01480db07f50c5e11182ed937623543c5410f8a5e043a0bcc52f02f1005e297801685d714bc48d41478a5e051a0b2c52f02c9035e29780d685c314bc2c140698a5e01a216fc52f13050b562978520836b14bc0da42bb8a5e231a15bc52f11390ad629787b8854f14bc396429f8a5e129a131c52f0b6d09862978baa84b714bc5ed42518a5e1b32048c52f01210856297862a841714bc3c841eb8a5e27620f2c52f13c5077e29784fe83b314bc1d041d58a5e25fa0e7c52f126d072e2978770838714bc47a419d8a5e167a0cdc52f09e906162978184833314bc22b415b8a5e056a0cac52f28e105fe297835082ef14bc19d41758a5e0bb20a9c52f05d5050e297829e81d7190c201918d241a44b431c917c81c7190c05f40b380d60edc0e94077860e0f642d640679eaa0822030d3352aaa0df45be402b8f6e104c45d400d815a171c9a188091df619c42c7887302b2003c008800d0b8a088c1458e3b039a00ac030838f00ce1d9c03b80b3037207141f489a70afd01de4cf89d714f9019e804840b21c500ae15392d1133e29f2006c5c71df602b49a1800d05b600ac030c0ad0b8e088c71d828b101200441b081591df64d0c1bb807707ce070c0dd88eb0e3a14e42aa8525121215e40bb806702e900ae05685c704460a2c404802d00220d840ac83910b1e19c477d934300561d9c03080e321064204321821f11ed038e20580b7248245148f794030b6a05cc4d640619ee6) (q (ReplayFast.packedGroup 6 0x36e51c80db088a2f9206dce0d0ff21e5c3fa878d061e28e40f381a517ce0b5c342847f01b6002a0d2c19503aa2b520cac1df177606940df8be5049a002c482819516a906960ef8bbb1472047c5f281ab0349077e0ef81ab03be06fc5f38be50582138c16d890d00ea215c2578bdc83bf002c0f48be703be24320f4c00b1bb628e42258be483bf20144828b54830714f418780990de6060a0cacbe7032a24320d4c2cf00e9065670687f310a228e40f38195052e20145f08bc50abe2eea06dc01317d228e46ed8ad5121a036c0fa81a9041907665e2844714550756a31890c839f004400c82350695072610d88dc837f11142218a38834b112c00541818d0a4d5c0c041a3811604f4485419b90860c320cac30f0a8211520c7c423084206f4a0641558c4e0faa095c12b0bfd045e52d844f18c1023e2278a92810f064c04789a90976021c9a18154810f0a340478225032612ec0c4818f095a0adc11c80870a0a0654079822f09da045c01841958312063c25684db03b2294c3c1408f851a08941018189031e12b415b80f701de064c04789bb00262302047c1df011e1bf40ff89e4822b27b408a4185930a12543a38c92821305c412584ed0cd61544a3582870d621aa41ab9485021105567028d3919b5054e26b84e11b760b741824147828e092a096c45922d502be52d8a41142e0afc057411586022a1a081c5730f82140c158407380e6217a07fd433052103ee1a084470229039e75d88db279e133a057c0db288a02bc07f8a9a81bb13843cc40cf802621ca048c38b1001017600994fc80b31e2c271820280af015c10e402988360162012c029141e00944fa89fd1c1a1fcc428830f1416189c2a183588053282c00980ce804b282c06783251416004c507862700521d6c501805d0a7a009407d868309ae27ec5cb86c50e76281c43c887101ba05543f787e308a20bd49a88aa1054a089c1e7819b01ee0242014ca0d1406282c4fe80fb13f61c0c504843f00ba27fc0d2802880bb282c313805c8153149c054885c80bb281407380fb13f61b1401289fd065e282c3a28a0d0cea1bac438805d0e0103ee0128a0b137a189c29e80fb140e10bc06e8a01087e114c4ff81a5140903ee0ae831f273a151c18d8dd681cf282c21f8a1f13fd009601289bc80bb18d44fb402593fa0c2c4fd8307141607bc02e80e727c204b407b802481cf282c04f80e7004b077c01240e7847e058202eca0b060e0c2c4fd89f70c6a07bc0ae832f0e8a0bbc07d805d013e02740cd8153140a0cf44fc867d140e5524361842f08a61e8c50088252742124202ec1ef061627ec505815d060e4e743708e05085e2804073801900ba0fa421140e783de4f8415b94a3046a147c18489110c9e08740f440dd94161d140d189fc819f110c50440a1889e2c0a04ac01d25b101ce229807280fb076c41e4073903e20ac06e403d8cc24a24067827108c1004e0098705002626a43ac857d037a080c31689a90cd6561417c81e8802719ac03981030eb24cb4333866f04ca004c66d8f07007a119c41c8095191a15fc47d81bd00fa0aec212407d93be248c014807d037e0b142648575250e4c841fb4095812a0a54101409580aa336c37b8759078e135424580a1028608fc046401380e61bdc08182650cde199c1938759265a0d84924881726864aa4125800f002602540dd857f092e046407382af05520a4204ac667020601cc40b8013265a0c9c008866f2492092c3ac836125521bdc132866b01ce1cd404a816b030a1c742bf81bd084a277c49184c9005106162b983bb0382073ca3d40958e6a0074193866f2492199c3358237045207543bd809481cf00740e48619032a025601a8e3a80e7040c3ac95710afa06f4193866b01ce1c349c2866f00aa05d40c295b907c601cc40b9249063901ce24783c70b4e01cc4728b2908b202520c2c66f0e1a05d414c8d8b0405040e0c28327020506163ac85450afa06f40dc94b10e0e26a40c283dd04050616368870d0cce06146a0863d0916109a1a0cc710862299a19fc21d06090cce0e6812300d50c8e16885e082fb05f421b42e185c253da190c2cf1fc90c064f6842f1555028637f80a125521e2a050c6f70dfe122c1c78019001e0eec13187050cd613b499680a119b50a5633586ff0dee0a5413187051376151499695c915de0c0466d8b2902623c1c5db8b1b0642046c033882d28c2279431f821f01290c8699695c919b62edc335832109de274c4f2432199b608fc04695b30916008a180c2632b9219ac37f86f7052a267424583010576545a180c94b0576098c210849910510a9e321800a852b16fc1cc427f9f32190c7cd426384ca09fca2d826313761e2c15d83db10520a9c01185e3078d09fe333866f0e121c1412590a104fe240c140830484cb0994131854f12b60d34002930e84c7098c2a282659a721c141b6426384ca151499686ff069a02145db92a70e72166c131830484cb00f42a287091a720c8a131c2650439090e02888b283c3029c0f0833284770404ab6421583de4ef209bc263160d00ae09b802b238d06ce0b19119263a07320d3cf6507fe3e4a09bc51b00561edc1fe91b8820b0f241cd800a81d339bc424884f0ec21ec4a18929f04123e2206ac28705a62aca068c2db0236466c0e68291223a572400e81d304861ebc3ba91d30cf2) (ReplayFast.packedGroup 6 0x9cc25b839311b9023632c80ff10a6035c9be4069850a0c1400783950d5219b40118d6105aa016404e8251149213aa02cc285072a1aa433680231ac2092c475808b0646275c1a7897d09822fba011c2ab02fe082c04e8780801f0a1c007401181021e02007c285003a00441828d6100460e6c1e4810500b2004c007887304be087405a85c5075a012c0858580801f196435d800f0032006c049846280b3051402c866b04be10f202cc14503f61cc4221950480470c140118059002607c42728873166101661428011060a008c988817100b219ac337805b0cc6086c0348273039e4bb446e823f04b101a6a2680ff24f63c1c083405b843a04f400d80fe80b300740b88aef00220c146b0802302360164439821d0096016c5c480b51492097a02dc01d1339016614286fb26220c1434986a909ce19b426f846500b222bc01d813d0aa204842e482110149008e1428011060a358432c8023002601a44398891043a2edc125805b0ae61df200fc06b039a007c2b285810806224a034c01309520a1400e869309c203f4232899d07d6002c02c892b1722111c057405980d607340e9845b2396465c41791d8804700740088023149253f2011c01d00220c146b08023149213ca011c2850df60c1400b86930d52267401188af00761544330812102664d9c5d085cf174500ee139859906460d92011c17102ae1ea43b281d3129e1592008c01d0022008c009822a80470a14136825d028a29f41e691ed0e62009a008c30504320044249817100d2008c01d804902d20db201dc3050432008c3378175092605c411f803b011a016201dc6e1003a0c14988849302e2055c3d487650432098c054839109ba0bac01d80170222100c5fb93668223485c90c80d18c860442054c493137501a6008849304da0a1400e85370aae060c53e80d109ba0652008c26d0022090411f8522802301a41428305055609b432c8011022602a400982f906da02c60f98080815322441258085016100460348285060a0ab4136801d04ba004402482490152030600982ed09d902a61828a7d015203048e9840323e502a62ab816b00c20f1c05441958b7a07320b5c557015202c420c87c0816329f440e40a9932e01ac0e694ef004e048c1814069860a08640348323056901a614283050432067415686b10c3612ac33682ab042e09bc13682930cb2092c0348113010207cc0f280a880d3007401c801100d21e2c054c4e1040501a60ce86b10c3612ac336866b0d260c140ab87a90eca1eb43ef820f002e0b4404681cb0d820664034816b0a4a060c05884710592065427080a9114a08442d64195866a07cc0e080a313760e442f988cb091a172c23487530f99060e47c838082d308e4089412799864d9a08fc10b016a3f5c0938f7e82270ab40bf410ba576538a083c7b50495036e0f8875b09ca047c33688e3020e025457f80ff0d0e0b32054c0130eb6229c36f40a58be6074c238892a80f30ca40d640739df6519414f406587961d9c1bb89c4807300e45168447179900e60d28169121a01940398079095e00e416d81f1255e111c519407980f200e601c80db004901e603282db09c6093403a82c1088e28a2039c90d030600e4032807300f202a422686a1004a21ac48287fb014902a603c818300722b2c517810b120a0b6c9bd80a90cee2ee203cc039098a12bc5658bd305b6215a039c90d007201e415e807309521314565863304bd01ce160890d030601e403280730e16097c48285ed02262d3a039c2bd121a060c01c80650352009456585ed02262abc0a78ad10a4e0654567867500e60a6a089c7531c1a0c3c08941a9857a24340c189050151044e3fa87f310c6214434d87150b1902a60548a1103523832054c0a904d6044a054c065015206a63f98851052e044e08981d88307004c1f5801300722b640f882db09c609349578bbf17be0b042578074807324340c181a5002628f4032807917d6308c3fa8863089a2f5c16284c9115a00e45ef8bbf09aa06a20d2c1bf0349060e0df8183034b036c51b418380ca111c0c14195859e4e5c94481d904ba0c2c5b3826a8307078c03c80650ea628ec162890d28c613245088183146a1b0c243852710c228cc1858a2b272e28a431382c310ee3aaa0c1c32507aa0364146857b029e28a20b4c07900ca111c51d40a9889a2d4a049c2dd0eb60cdc336813d03720f5a03cc0db00ca01e421f8a2e80f3036c03c81bf146d01e6270875b030619ac51e860105ba19b4453825b066e2bfc4868a3300f228ac166823702ba05a40498a11042628d203cc0650d8a0c2c0548a35172e28440ee8078830701943a98307121a19ac06d8a3d064a0c641478a1103b233840a686c511ae009206dc44700cb01945f480130305019606d8b55064a060c06d8b55032a2b543a48a3903ce24340328be7058a13240d281ab03b21b141858861094a149c33b8be1029e2eea0d5c90d17ce1b840d580d90af61b245dd939717b906ae0ae939d03de249c1ea860d045a0fa441c41a5832a2b54032890d17ce13241628a3903ce0b3c4d88bba80cb0b744868183032a2b5451c81a517760dcc34281d908fe0c2c005806500d506960ca8ad50e9228e40d2800b098e390a0d2c19515aa0afc0c1860109c202d403a83390255060e0df8be481b7065456a80db17760afc51c81831219)))) (q (q (ReplayFast.packedGroup 6 0xc00780550522091411e8039066a00d400780b90b7200cc10287a90eca1ebc3c387a70f7a000c77987eb0246493c2058349129e0344465806f1232001c026804f2062172c34b807d173d00361c8800d0097000c00780eb05210036001800f00aa0c142ac899c800b0eec2ac4003851a014400186c71f0e012c00682dd04463ff401b800529f210041d480851ff61b5c23a8efb1b7a3fc2028c28d00ae012c9b3821f0446000c16e86c700a2001477d805921d211d423e83ed247a490c174923480b3012c9b380030d8e0fb4200845922de45d485182e908ea45c2028c21f04460034363805080af0eac0254051899a11643f5404b8d8e00340018fdd0446087c096921a80070a3420180030096003400b94cd0f521d942dc822305163f6c32183f11fa60034035800f1f56087c11f8f9d1f4a1d549f882e508822952001c4030446014400685b90006049402c83a728c2087c8b44003801a015c0288059242600340258017299a1e9c3de82db05ba08fc007918d03a645f49c78639240a48345b182ff00263bec17882e90006485a02cc21f00ae012c0068017299a1ea43b287a70f9e1ef4007834908b2161c2c4915b22a208fc3b5914c80af09140254051801a088c8648017299a1ea43b2821f29f6427a025c4030096003436380368097102c0068017299a088c10f87a90eca4194a7d9028806b100c2059004801b516c006801d006a1b1c7fe828b00d63ddc0078fad0e263e9c1ff89031fd100d6146800f001a1b1c0258faf1ef2087c7d08f55051620443d487650f5e1e1c2da806b1f0e05cc05e8d4f123257241c882d9099200d47fb404b881600d4006821f1ece0a347b9924700950036145801d0d8e003c019800d03a608143d7878700b2464c84480352482016c14690e8801b0a3401a8e5b0f5e1dd410f82db05ba1b1c15e80592b92015c00e800d00a2004c032405b824a08ca02cc0350066087c16e82bd001a004cae4840b0722007416d82dd01c6019447b4057a10640bc121900e80a345cc02883b70ffd012e32183b3124900c6000806c801f0a04007402b802626ea00dc18d00d500460e1878a801f003c0ac82870022012c03a800f016a00741128285028a04ac2e3801b00563584018872b049500c601c8025014e083c12e82270116094c02d87c70f86166c10d87db0fe200c417d89810e8209e458282a315b500ae007945b001e171c125802b08bd006e00782850b8e004405a804b00ea04ac0a2801d044a083c02c8d6100361cac13982e10496068c113821b066e1aec3a0808900ad0166007801d00964b6457f82850b8e004405a807502560514112820f0556052c1b3820b01121d0402b822704964d143af405780720094053825302921f0c3f883430141012e1438285001e516c1258011016a00cc10287a90eca1eb43f687af0eea1e9c3b0801d044a171c010845f0dc200ac6b0808b00b6166c331838500620b8c18a81d3232e16d440a403187a603fa015c00f0b8e0074112826d055a0aac1058e5f0c3220a4015402184960c8c0184011850a00440108287001e007411281450b8e012c6b080570e56003c2e3801d044a0bdc02d80cf154d015e00785c70035012e00785c70096004c22f404b801e007411282ab042e09b413781450096011416f80b10225012e2e3801d0496397c1b08145005b019438e4021806a003a008c00f003a0894142804b25b219b414380110d6609cca7b8d610e56092c0d185e504361aec01088ab15ce09846514021803a08946b08ae7003a2bfc3358145194604d40fd818b001625d4462811d089e02ba008c00f003a012c143866d0d260894142801b052609bc10b801105be491c10287ad0fbe0384165401b803a03fc6b0802100361cac43a824a8023012c00e8287028a19b4142866b0d2608941498217055a0aac0a5820b03e60044179802d040a1eb43ef82cb115e1cc2025c285001e0074112945b04960c8c143803184960d3c15a82fb0c3a08649c1802101fd008e02e85ac801f0a040074019a79e285a007c287050a00740ab87af0eea0c1400783950032008c025826f042e00c416f81f902e1012e00b8d6107360f2412f80b5075a042c9eb91a080630a1400782d5072a0c14137826d042e0b7c0fc824b1cbe24f461a4023803200740078023164a05c2011c00f050a0c141ca80310cda0b5403c816d15de007c6b0810507360f2407f802300361aea018c27302ba0b840e4833a80470fac142944d01fe06d409380bb023a047c94190c4803f0ab401140198cb2003c03c8059112201640078395050a0c1403c80690032027400f81ef006209cc0ae84ad11b900c60f7865901fe214c5ac866300ad007e007807900b20a1400e80690032027416a8395060a1964553801f08c623740ae88310436050c52487c4803f006c0184019850a0c146b0801d15de12a400782d502ae1eb43f687a70ec2083c0b680390496067c45588eb044e022c406851b0cc63bec4eb81d7043a13cc2768185009600641c88483003e4e0c1718311011a094c76680a701560dc404d886d1ee102363e587c3107e1fc42b783470a3901a6142800f05aa0e54182826f04da085c0ad82df13ae092c2768e5f01e10166007807910160a14336800f0d621aa416a8395060a00740118d6100b208fc04e860f00d20f540f78739011a) (ReplayFast.packedGroup 6 0x49c489691270ba20b9416340438002100c5949271028229f201bcf0711c1006e000800300363962019c0011f1e43b489684732031006e00980ac801f00040e981290365000e1468002801b2e444f985ed1331000e0018325043e0b741678039006e003411f809d0066003c4dd80011f2e43dc878824f228a53a48a1801b066a0e445ad93d105da0f343d9948d27a60b0c11d87a50dc61d42007c0011f2e450c0078001228a0fc41e682e7226900ce01b8033000600dc022800d8002248416e821f061200ac00682dd008638f2006cf97001a4082015c013005500de0018921004a00dc2238441001500de00182bd043e0b7401b8045813e205c1e6403796760c244908045005607ec00089210612089c59d8045005605249238025072200dc8789143228a3e5ca74844f1291011600081010c9a20ea01bc309044e2484012802b01ce0522015c1ef1df6065a007cb5b076e002a001c00f05b6000c122802b000226ec0098033228645147cb83b7001100ce0008b6b0766002c3218b6504fd00ae000804d002600ac002c16308064482001c001001e0b6c01c82cf05ba087c15e828b0496089c019801b1376004c002902100063d92019c0010072009401b80330026026402290168087000402140038002000c0928ffe808b000419a8025006626644f982551266190431a93cf258a2c1c56d87c90dc619dc390400f85b60b3c00781f300962edc78383cd008a0bb408c87e8809b00942228b2a8097000400782db05ba087c021c06521e2450c8a28f9708e6408201bc025088a0522019c025156a4f3c560400f80020a2c16d8039043e0af4009800f047e2edc1e682b3008a55b453e84d30e5e01fc07d819b061e0452015c025088e27ca00dc0010036446a007c0010026491c25d8227079a0acc00290211ffe3d943789025204e4044321829c800b00040028bc9001b000400190f1228611cc8a2400380022dac09280032135001601289f301324f3c55a400388e6422a000c00104920012000c003060a0014007800d0522010c000891d2ab90006000813128b60012006c2450009001e2aa80130a9d001600e80051352000c112800f0ab2000c002815902e2004c00080b5001e24441238241052201ac06985c3000e52fc391839b0b5a080c07781ea800b01349a18003044a491c10287a70f9e003c2e38291006e00142f3805f00020c9c10e82570526253400686bb0ce21924019802a801b000c0078291064e0c940064005800608940078004806f000401b85c71c76012c026c001006d012e9a1804a806b171c279895309d23bec086829e806720dca2e8f808057000400788b8801b00042ab85371eea102c7fd400180020a2400182250002003c4d48559000226a42e18171002652fca25832c800f05c4009880a8003001c0018305001a0004540800f0ab1000600e802b001a001c0008033001e2bbc1e48105009a08243d387af0f521d843ba8765009e0a3c01a823f121e080c40a84470026063c59991e10eaa287201ac0010056001c0198aef04121e9c02884050056001c0198aef04121e9c3d487650f5e1dd43b08035211101463b08033001e486c83391fd00a64994a18809709064e248c781fd241d013e9208607245101360198003040a1ea43b287af0eea1e9c3b0802b239216d48e491b303a201d201ac81520d900ae0038003060a003401a8a810056002201ac003060a08844a5400d80060c14000800d00862474352400d801e00340038756801b0a3c000400982aa002a003d343000300cc001800f05220c1c18282050f5e1e1c3ba8007028a00340268025006a0004027806d0012014406f809904420d6a028c003001a0c14000822121d1013e00e8090806b000c003800d009a00cc0078305040a1ebc3ba8787052200742e380012392464c87492411cf61adc303923d08f248a432b92430bce050c98780831df608f43af40018006001c0a2800d009a00940078291048a00e40538003000e05140078291001a013419282a10b6a009401982050f521d943d787750f0e1e9c3e78307076e01b4004804f00a2018c00080990a7e00d48414051816e403a026c12b0ee500d681e8dcf209e1e742c2814d04d10036003800d006a000c0a28055004a16e4019800f040a1ebc3ba878705220c1c028805700da013402780630002076c04c853f06320c9c09b832f0f3a05342238af080af00744a540558256048c03a40358bd6001c01a894b079a0a9a01ad45b000e003400181450066003c10287af0eea1e1c1488231006a04ac0708074806b16e41838033004a01b41928319064e01340278063000204dc15080990a7e0cbc3ce8643029a2bc2006c403001e000c148800d006a014600e8245017d00d6001830504424322006c003001e0a44006824500690036a2d8007000617142dc8033040a1ea43b2840b0bd640240719558800f00341aa805500a2001c3f540518006003c774400780a200341d5936708ea000c00780070b760d543058cdb1de64c3c037924f00c605b404c85550a0e41f2028c003001e001c0068291080a0914807400d800e000c007805500660c1410287af0eea1e1c148804b2196486c8d6918f0246158c133891923fa14fc0b685e72432091498785570aaa336c2b8806107b60f74284841b0bbe0e240ce8103062d001e201800d0096)) (q (ReplayFast.packedGroup 6 0x35844ce825f0012011200ac013002900460018001060e0c9418c8327003200740c38145044a12a427284df1b76004200cd457095200641938319064a0c1c0018001003a0a141828559006a00464ce800b0022045a00cc3270029005e005825f00c1005600181f1027e124c439833e8023010400583eb0e324b1c98b87f3186e21444bd40038d8e088c0014001803a0002002c029039a074c00d817b0085000600f89a90006089400c8011004a000448e80870efa19ac00a4001803e26a400180110032009426d938909c212a4112820f007219ac0328693072225140198001050e001445782e3038e24b410e81210aa21724028802b002e00bc97487d7018500164d48004800307cc9c484a901b226a41aa945b018e00041258109014622bc113940104a6048424040258672007e4d4801900060a4411280110cda0094010945b00d2027c00f8a48805b00b40244069804a26a400c801100060894148802128b6136c23284e1095219ac1c8803300be014c0168551115e157c5244033806601c4546844f1335009600889a90032000c3368291044a01a401283c9072a007c6b0402580d226a40018011003219b40128095052219ac5f9824b167601ac3598e5f17fe03c4232406b9352000c5734069879a26a40018011003201643358065000216a40e38ae680cb244c00840638e3e07bc10a80cc802326a4008400180020aca030c0010d11017e000827c80bb00044d5405b800207b202cc00109e10156000871a80a7000497c405180024402027c001220d0136000911080970004887404980024412023c00122150116000911280870004875403780024512017c001227900ae000912a8053000488d401b8002058a00bc001228d004600880190006089400d8017005600bc043891d0efa00ac112802f123a12ec04380f70776294410b82b70f3608d40f78028805f0894148802f28b6027c04e8113149100be0bc82b912da0f1c5a181f9292605f2015c001005e08fc0158e58805f12ec4d9802e800b0004002402f89760304148802b07220f1c524816504de238453e802d80d60734091800e8057516c25d85c7005a011c07c80c50056004c06a8aa6805721cc015402d8b8e516c25d83bb08be004c55384b90053270c0be40178006006400b83cd02f24d0c15c4017800600a40088019079a000411f822507962b9c2f3802d008e005c009862f0196397c32f9145226a0ffc81040178002011c1598017046e528c2e381b7028500b6573823f09720ae472f8013005900ae77d831280530f3400c945b0975005e59c891f002d006e0008019000602d400d802b047e40540148001005e444488985b1077644243448784805712eca2d80288037000c00c8011005608fc00d402b844a12ec015891d013e0274148811315cd00ae00084bb220a000403a8ae70d1201940b2801316710046001802b044a00640088139027603d407693430086020401b404381da03d409d8139044a12ec2828037967e0f1a008c001000600ac112801905aa138c08d83910522196426e800f002229243598a53042e0ab4457866f02ea00dc97c88290dfe05dc356403780e22694227893080230a4432c863f09c60eec2e3801080570f340019343028900661938019005613842738003044a0c940f98037050651ac0218a490052034c1bd404389ce25140638047038a06041c18591269100de00180190056091426d8225015a01245248ab114a61e0c100837a80672a342fe807118064c5c29d808e8057006440780010006009412283250aae14dc0729022804b037457340198002006412280ad1cb100661e6800112a609141478003028a0094072801920423ffc237901e804b0004278858b004900a600091130806441a00cc01900e1006e00089288033111c441401780022d6a001c00100060b7400c8017051a0b6c01984f3002607bc2a38efb015a249c1f48b28802f000400d82dd003205b410f800307220a04146803300562bbc16d8017213606c489780bd117e00dc4b04017802e0f1c0118191080600a201bc6570e222d8a015c2dd07760a3416d945b11d6092c080802b021d00ce000828d00360b7400c819f28b600cc025912e8067000420184072255008e0008e5880370b7419280198002000c16d801b0032516c019871b047e0a041468037224244bc011816126561b744958b1b12c100de000945b0e36002c11f803700464cac00440378c86074a019c2450033000400d828b051a00648138f9b0e524484499887a8033000400d821f00321c6c019401980020a2c140801b05b60b3c00182bd187e171c15980130ce2006412589030b560edc0d340198952002c011892b07d609d44c68b91288a00e411380188067002c01986430085006e00082db043e000c00d81f3006e516c1e38281051a005c0148403008a426a025c00108024522022d493087100a6000945b225e0fc48928029047e05440224037800200dc72c40438002101481240378002006c16d821f00060eec146924709da120c01b914b204e3e6c89980b7035d00de92380bf0b6200041dd83910c8613b424180e91f2243bc239901a80370b6c10f80030516006c11f89b30002516c57780130722005c1408efb078e00dc0228043224243e40d88961227e0b94103835e8087004c021404580022bbc87690fd21ea) (q (ReplayFast.packedGroup 5 0xfac5c88855099224aa004c00d000e004400d8013001e000c000825f001607bc0a7895d007a4a1c4a8805d0c6e002401b400b80020044006825f000a005c0038039001618d400d801307d6003c001801d050e4a2400a85ad172221541ab82c518b6317403d8c5e802b00a40e986990029003600280070036000c3ad814b066e00349ff81ef03120e0c182400d800a001c00d8003003a0c1419886ba800b001c0088003003a001402780750b8a01340fb803f1112201c3c4877700b200c405a40058006005c00e829104ba001c008801b0026003c000801f04be12e41378005042e006416f832b03f10016000825f0522004c7f280050b5a0f5473b800c803f052c07e846500b6059a00ac27b18c9003602d895c800f0004008801b00260fac0078003000e003400b80210092008c277801d060a007c043891d1ac2005493085c300e5008e06c84a900160fac3a282a110aa2e4400f8b5f1129008600680070022003c001800104be007e14388e8801b001c25480110036000c00b8291003a097400f804f009a01242e285b3001a05b41ea8661008e017c99f400d80061714000801b002600441f58039001e0a842d68855001a12e4010830f02de296c0f08bf080432db44d88b5c803f000c0038001002e0074112829104ba004400d8013001e097c25c801903de0cac4938112803316b41998026800f007400b801b000e00640f780870ddd0066003800f28d64d5400c8007001e006c4a282a10006005c14386650cda08940a9875b0002004c00883eb0dde008c0dc81bb037a188c12082fd05a6070c4cb89810a1e1b0422e40198036001c00981931016008a003c003002e1994182801d003603f414884650022004c0008019049200b4003805312560cac03140078036000c07e8001002e0c146dd866d0d520a443ad8573000e0f54195892704061ce413b40078032092400d800301fa000400b801d05221194008802d002601dc00340198036000c00b83050522004c4058020802f09141238022802b012402586e70089004611880570022003c001800100aa08842778321106a02d41d5804e80230004001801b01fa007457a400f801e376c00d400f803a006400780f500060004112801f002204ec00a817109d2005c94480c9028d007e11880548023000c0078001002226ea00bc171002d004607980130c660cc4008859511210066147800e802b0004033800e802307c496682250c660e0c0d08018801f000c008801d002a036c0b894570d620a4426f8465001e1aa4254866b15d2089401988af0042071c01d945b0e1e014a007c11b0166003a00ac015003700044dd4019844a) (ReplayFast.packedGroup 1 0x180012b91000e00080110036004c0078003000e005c002800d001201d400581ef12a20a1c4399289060a0e0c097815f2841002e03a80490002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33387 : (runProg 6 (evenMask 217) (s33387,get4 s33387 0) p33387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h38 h40 h68 h84 h86 h88 h90 h104 h106 h122
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33387 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,Z6889,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4743 u72 72),Z7743,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5610 u106 106),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u84 Z2693 84),Z6158,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3882,Z7028,(R u65 Z225 65)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z4879 u72 72),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R Z2162 u58 58),(R (R Z5737 u96 96) u106 106),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u127 Z3049 127),Z6407,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4158,(R Z7223 u82 82),(R u15 Z524 15)⟩,⟨Z1496,(R Z5008 u96 96),Z1496,Z1496⟩,⟨Z2318,(R Z5842 u106 106),Z2318,Z2318⟩,⟨(R u122 Z3216 122),Z6580,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z695,(R (R Z4542 u96 96) u120 120),Z7579,Z695⟩,⟨Z1808,Z5152,Z1808,Z1808⟩,⟨(R u49 Z2509 49),(R Z6011 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,(R Z6742 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R Z6912 u82 82),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4764 u72 72),Z7783,(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2024 u104 104),(R Z5647 u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2750,(R Z6196 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z3998 u72 72),Z7064,(R (R Z295 u72 72) u102 102)⟩,⟨Z1361,(R Z4896 u72 72),Z1361,Z1361⟩,⟨Z2237,Z5763,Z2237,Z2237⟩,⟨(R Z3095 u58 58),Z6460,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z576,(R Z4324 u87 87),(R Z7246 u82 82),Z576⟩,⟨(R u86 Z1535 86),(R Z5033 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2351,Z5859,Z2351,Z2351⟩,⟨(R u63 Z3247 63),Z6620,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z723,(R Z4624 u106 106),Z7643,Z723⟩,⟨Z1826,Z5179,Z1826,Z1826⟩,⟨(R u113 Z2533 113),Z6042,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3464,(R Z6777 u68 68),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,Z6972,(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4828 u72 72),Z7846,(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z5689 u106 106),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z2870,Z6242,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z423 1),(R Z4036 u72 72),Z7129,(R u1 Z423 1)⟩,⟨Z1401,(R Z4918 u120 120),Z1401,Z1401⟩,⟨Z2254,(R Z5780 u120 120),Z2254,Z2254⟩,⟨Z3124,Z6510,Z3124,Z3124⟩⟩,⟨⟨(R Z613 u68 68),Z4446,(R Z7283 u82 82),(R Z613 u68 68)⟩,⟨(R Z1630 u24 24),Z5049,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2367,Z5895,Z2367,Z2367⟩,⟨Z3264,Z6674,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z746 79),(R Z4672 u106 106),Z7678,(R u79 Z746 79)⟩,⟨Z1858,(R (R Z5443 u87 87) u96 96),Z1858,Z1858⟩,⟨(R u113 Z2570 113),Z6083,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3522,(R Z6829 u68 68),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3859,Z6996,(R Z139 u68 68)⟩,⟨Z1248,(R (R Z4853 u72 72) u96 96),Z1248,Z1248⟩,⟨(R Z2130 u106 106),(R Z5713 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),Z6280,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z481,Z4092,Z7163,Z481⟩,⟨(R u84 Z1440 84),Z4985,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2285,Z5824,Z2285,Z2285⟩,⟨Z3177,Z6548,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),Z4490,Z7349,(R u79 Z656 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5127 u96 96),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5966 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z6704,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z763 15),Z4706,Z7703,(R u15 Z763 15)⟩,⟨Z1917,(R (R Z5500 u87 87) u120 120),Z1917,Z1917⟩,⟨(R u113 Z2633 113),Z6124,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3586,(R Z6851 u68 68),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,Z6896,(R u1 Z9 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4747 u72 72),Z7754,(R (R Z887 u20 20) u22 22)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5614 u120 120),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u49 Z2707 49),Z6163,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,Z7034,(R u65 Z233 65)⟩,⟨(R u90 Z1326 90),(R (R Z4883 u72 72) u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2203,(R Z5741 u96 96),Z2203,Z2203⟩,⟨(R u127 Z3057 127),Z6414,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4166,(R Z7229 u82 82),(R u79 Z543 79)⟩,⟨Z1503,Z5013,Z1503,Z1503⟩,⟨Z2329,(R Z5846 u106 106),Z2329,Z2329⟩,⟨(R u122 Z3222 122),Z6588,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z704,Z4560,Z7586,Z704⟩,⟨Z1813,Z5156,Z1813,Z1813⟩,⟨(R u49 Z2515 49),(R Z6018 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,(R (R Z6748 u68 68) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,Z6922,(R u65 Z32 65)⟩,⟨Z1037,(R (R Z4800 u72 72) u87 87),Z7794,Z1037⟩,⟨Z2029,(R Z5655 u96 96),Z2029,Z2029⟩,⟨(R Z2775 u22 22),(R Z6204 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4006 u72 72) u96 96),Z7107,(R u15 Z309 15)⟩,⟨Z1377,(R (R Z4901 u72 72) u120 120),Z1377,Z1377⟩,⟨Z2242,(R Z5768 u106 106),Z2242,Z2242⟩,⟨(R u122 Z3100 122),Z6475,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨Z582,(R Z4352 u87 87),(R Z7252 u82 82),Z582⟩,⟨(R u90 Z1545 90),(R Z5037 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2355,(R Z5863 u120 120),Z2355,Z2355⟩,⟨(R u127 Z3251 127),Z6654,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4636,Z7648,(R u15 Z731 15)⟩,⟨(R u40 Z1830 40),Z5183,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2537 113),Z6056,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R Z6807 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3793,Z6977,(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4835 u72 72) u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 Z2047 40),Z5693,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2912,Z6250,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),(R Z4044 u72 72),Z7134,(R u65 Z440 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z4955 u87 87) u96 96),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2258,Z5784,Z2258,Z2258⟩,⟨(R u63 Z3139 63),Z6522,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z617 u68 68),Z4456,(R Z7288 u82 82),(R Z617 u68 68)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5054 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2384,Z5915,Z2384,Z2384⟩,⟨(R u63 Z3268 63),Z6680,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4680,Z7685,(R u79 Z750 79)⟩,⟨(R Z1868 u68 68),(R (R (R Z5457 u87 87) u96 96) u106 106),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2594,Z6088,Z2594,Z2594⟩,⟨Z3540,(R Z6834 u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z163,Z3863,Z7005,Z163⟩,⟨(R Z1260 u26 26),(R (R Z4857 u72 72) u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2135,(R (R Z5725 u96 96) u106 106),Z2135,Z2135⟩,⟨(R u122 Z3002 122),Z6306,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R Z485 u26 26),Z4106,Z7170,(R Z485 u26 26)⟩,⟨Z1454,(R Z4991 u96 96),Z1454,Z1454⟩,⟨(R Z2289 u106 106),(R Z5829 u120 120),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3198 u58 58),Z6554,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z660 79),Z4498,Z7359,(R u79 Z660 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5135 u120 120),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5984 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R Z6718 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),Z4716,Z7719,(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R (R Z5507 u87 87) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2645,Z6131,Z2645,Z2645⟩,⟨Z3598,(R Z6860 u68 68),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R Z6901 u82 82),(R u65 Z20 65)⟩,⟨Z934,(R (R Z4753 u72 72) u87 87),Z7759,Z934⟩,⟨(R u38 Z1943 38),Z5630,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2731 113),(R Z6182 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,(R Z3963 u120 120),(R Z7043 u82 82),Z244⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z4887 u72 72) u106 106),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2215,(R (R Z5747 u96 96) u120 120),Z2215,Z2215⟩,⟨Z3068,Z6430,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),Z4174,(R Z7235 u82 82),(R u79 Z551 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5017,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2342,(R (R Z5850 u106 106) u120 120),Z2342,Z2342⟩,⟨(R u63 Z3233 63),Z6595,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z712,Z4572,Z7608,Z712⟩,⟨Z1818,Z5168,Z1818,Z1818⟩,⟨(R u113 Z2525 113),(R Z6024 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3446,(R (R Z6755 u68 68) u82 82),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,Z6936,(R u1 Z37 1)⟩,⟨(R Z1045 u22 22),(R (R (R Z4806 u72 72) u87 87) u106 106),Z7810,(R Z1045 u22 22)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R (R Z5660 u96 96) u120 120),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2806,(R Z6216 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),(R Z4018 u72 72),Z7113,(R u79 Z341 79)⟩,⟨Z1387,Z4908,Z1387,Z1387⟩,⟨Z2246,(R Z5772 u106 106),Z2246,Z2246⟩,⟨(R u122 Z3109 122),Z6483,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨Z588,Z4424,(R Z7262 u82 82),Z588⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5041 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u38 Z2359 38),Z5868,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3255 127),Z6659,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4648,Z7657,(R u15 Z735 15)⟩,⟨Z1834,(R Z5190 u120 120),Z1834,Z1834⟩,⟨(R u49 Z2542 49),Z6064,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,(R Z6818 u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3809,Z6982,(R u1 Z91 1)⟩,⟨Z1145,(R (R Z4842 u72 72) u106 106),Z1145,Z1145⟩,⟨Z2083,Z5704,Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6260,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4070,Z7142,(R u65 Z449 65)⟩,⟨(R u90 Z1423 90),(R Z4961 u87 87),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2262,Z5788,Z2262,Z2262⟩,⟨(R u127 Z3153 127),Z6534,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4464,Z7322,(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5091 u87 87) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2397 u106 106),Z5947,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3272 63),Z6690,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4688,Z7692,(R u79 Z754 79)⟩,⟨(R u38 Z1873 38),(R (R Z5463 u87 87) u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2598 49),Z6094,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3555,(R Z6839 u68 68),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3873,Z7011,(R Z167 u20 20)⟩,⟨(R u90 Z1265 90),(R Z4862 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2141,(R (R Z5729 u96 96) u120 120),Z2141,Z2141⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6318,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨Z496,Z4114,(R Z7183 u82 82),Z496⟩,⟨Z1465,(R Z4999 u120 120),Z1465,Z1465⟩,⟨Z2293,Z5833,Z2293,Z2293⟩,⟨(R Z3202 u58 58),Z6559,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z683,Z4506,Z7386,Z683⟩,⟨Z1787,(R (R Z5141 u96 96) u106 106),Z1787,Z1787⟩,⟨Z2492,(R Z5992 u68 68),Z2492,Z2492⟩,⟨Z3352,(R Z6722 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z791 79),(R Z4726 u120 120),Z7727,(R u79 Z791 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5598 u96 96),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R Z2670 u20 20),Z6138,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3614,(R Z6872 u68 68),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,(R Z6907 u82 82),(R u65 Z24 65)⟩,⟨(R u84 Z952 84),(R Z4760 u72 72),Z7764,(R u84 Z952 84)⟩,⟨Z2015,Z5638,Z2015,Z2015⟩,⟨(R u113 Z2739 113),(R Z6190 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z3978 u72 72),(R Z7050 u82 82),(R u38 Z262 38)⟩,⟨Z1349,(R (R Z4891 u72 72) u120 120),Z1349,Z1349⟩,⟨Z2223,(R (R Z5751 u96 96) u120 120),Z2223,Z2223⟩,⟨Z3091,Z6444,Z3091,Z3091⟩⟩,⟨⟨Z562,Z4182,(R Z7242 u82 82),Z562⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5029 u106 106),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2347,Z5855,Z2347,Z2347⟩,⟨(R u63 Z3239 63),Z6612,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z719,Z4584,Z7638,Z719⟩,⟨Z1822,(R Z5174 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2529 113),(R Z6034 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R (R Z6761 u68 68) u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,Z6961,(R u1 Z41 1)⟩,⟨(R u86 Z1059 86),(R (R (R Z4810 u72 72) u87 87) u120 120),Z7837,(R u86 Z1059 86)⟩,⟨(R u40 Z2039 40),(R Z5669 u120 120),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z2826 63),(R Z6226 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4026 u72 72),Z7123,(R Z374 u24 24)⟩,⟨Z1392,Z4913,Z1392,Z1392⟩,⟨Z2250,(R Z5776 u120 120),Z2250,Z2250⟩,⟨(R u122 Z3113 122),Z6495,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z595,Z4432,(R Z7270 u82 82),Z595⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5045,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2363 38),Z5879,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3259 127),Z6664,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4660 u106 106),Z7665,(R u79 Z742 79)⟩,⟨Z1838,(R Z5433 u87 87),Z1838,Z1838⟩,⟨(R u49 Z2548 49),Z6072,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3505,(R Z6824 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,Z6989,(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R Z4848 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2108,(R Z5709 u96 96),Z2108,Z2108⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6272,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z459,(R Z4078 u96 96),Z7158,Z459⟩,⟨Z1430,(R Z4965 u87 87),Z1430,Z1430⟩,⟨Z2275,(R (R Z5820 u106 106) u120 120),Z2275,Z2275⟩,⟨(R u127 Z3164 127),Z6539,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4476,Z7339,(R u79 Z645 79)⟩,⟨Z1726,Z5115,Z1726,Z1726⟩,⟨Z2401,(R Z5958 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3293 127),Z6695,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4696,Z7699,(R u15 Z759 15)⟩,⟨Z1897,(R (R (R Z5491 u87 87) u106 106) u120 120),Z1897,Z1897⟩,⟨(R u113 Z2622 113),(R Z6104 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3572,(R Z6844 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3878,Z7023,(R u1 Z211 1)⟩,⟨Z1277,(R Z4866 u72 72),Z1277,Z1277⟩,⟨Z2149,(R (R Z5733 u96 96) u106 106),Z2149,Z2149⟩,⟨(R u63 Z3030 63),Z6338,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4142,(R Z7200 u82 82),(R Z507 u106 106)⟩,⟨Z1490,(R Z5004 u96 96),Z1490,Z1490⟩,⟨Z2301,(R Z5838 u106 106),Z2301,Z2301⟩,⟨(R u122 Z3210 122),Z6564,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z691,(R Z4530 u96 96),Z7429,Z691⟩,⟨Z1797,(R Z5147 u96 96),Z1797,Z1797⟩,⟨(R Z2502 u104 104),(R Z6000 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3366,(R Z6729 u68 68),Z3366,Z3366⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4738 u72 72),Z7737,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1931 38),(R Z5603 u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u84 Z2682 84),Z6151,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3618,(R Z6878 u68 68),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,Z6890,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4744 u72 72) u106 106),Z7744,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5611,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R Z2694 u120 120),Z6159,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,Z7029,(R u65 Z226 65)⟩,⟨(R u90 Z1320 90),(R (R Z4880 u72 72) u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2189,(R Z5738 u96 96),Z2189,Z2189⟩,⟨(R u127 Z3050 127),Z6410,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4160,(R Z7225 u82 82),(R u15 Z529 15)⟩,⟨Z1497,(R (R Z5009 u96 96) u120 120),Z1497,Z1497⟩,⟨Z2319,(R Z5843 u106 106),Z2319,Z2319⟩,⟨Z3217,Z6583,Z3217,Z3217⟩⟩,⟨⟨Z696,(R (R Z4544 u96 96) u120 120),Z7582,Z696⟩,⟨Z1809,Z5153,Z1809,Z1809⟩,⟨(R u49 Z2510 49),(R Z6012 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3413,(R Z6743 u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R Z6913 u82 82),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4765 u72 72) u120 120),Z7788,(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2025 u104 104),Z5648,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2753,(R Z6198 u82 82),Z2753,Z2753⟩⟩,⟨⟨Z300,(R Z4000 u72 72),Z7066,Z300⟩,⟨Z1363,(R (R Z4898 u72 72) u120 120),Z1363,Z1363⟩,⟨Z2238,Z5764,Z2238,Z2238⟩,⟨Z3096,Z6464,Z3096,Z3096⟩⟩,⟨⟨Z579,(R Z4332 u87 87),(R Z7248 u82 82),Z579⟩,⟨Z1536,Z5034,Z1536,Z1536⟩,⟨Z2352,(R Z5860 u120 120),Z2352,Z2352⟩,⟨(R u127 Z3248 127),Z6622,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4628,Z7644,(R u15 Z726 15)⟩,⟨Z1827,(R Z5180 u120 120),Z1827,Z1827⟩,⟨(R u113 Z2534 113),Z6050,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R Z6782 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,Z6973,(R u65 Z66 65)⟩,⟨(R u86 Z1112 86),(R Z4830 u72 72),Z7849,(R u86 Z1112 86)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R (R Z5690 u106 106) u120 120),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u40 Z2871 40),Z6244,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4038 u72 72) u120 120),Z7131,(R u1 Z426 1)⟩,⟨Z1404,Z4919,Z1404,Z1404⟩,⟨Z2255,Z5781,Z2255,Z2255⟩,⟨(R u63 Z3127 63),Z6514,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z614,Z4448,(R Z7284 u82 82),Z614⟩,⟨(R Z1631 u24 24),Z5050,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u38 Z2368 38),Z5903,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3265 63),Z6675,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4674,Z7679,(R u79 Z747 79)⟩,⟨(R Z1865 u104 104),(R (R Z5447 u87 87) u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6084,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3536,(R Z6830 u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z146,Z3860,Z6997,Z146⟩,⟨(R Z1256 u26 26),(R (R Z4854 u72 72) u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2131 u106 106),(R (R Z5714 u96 96) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u122 Z2992 122),Z6282,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4096 u106 106),Z7165,(R Z482 u26 26)⟩,⟨Z1447,Z4986,Z1447,Z1447⟩,⟨Z2286,(R Z5825 u120 120),Z2286,Z2286⟩,⟨Z3186,Z6550,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z657 79),Z4492,Z7351,(R u79 Z657 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5128,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5968 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,(R Z6713 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z764 15),(R Z4710 u120 120),Z7708,(R u15 Z764 15)⟩,⟨(R Z1918 u102 102),(R Z5501 u87 87),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2634 113),Z6126,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R Z6852 u68 68),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,Z6897,(R u1 Z12 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4748 u72 72) u120 120),Z7755,(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5615,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u49 Z2719 49),Z6164,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3895 u72 72),(R Z7037 u82 82),(R u65 Z237 65)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R (R Z4884 u72 72) u106 106),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2211,(R Z5743 u96 96),Z2211,Z2211⟩,⟨(R u127 Z3061 127),Z6416,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4168,(R Z7232 u82 82),(R u79 Z544 79)⟩,⟨Z1504,(R Z5014 u106 106),Z1504,Z1504⟩,⟨Z2330,(R (R Z5847 u106 106) u120 120),Z2330,Z2330⟩,⟨Z3223,Z6590,Z3223,Z3223⟩⟩,⟨⟨Z706,(R Z4564 u106 106),Z7593,Z706⟩,⟨Z1814,(R Z5165 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2518 49),(R Z6019 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3432,(R (R Z6752 u68 68) u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z6927,(R u65 Z34 65)⟩,⟨Z1038,(R (R Z4801 u72 72) u87 87),Z7803,Z1038⟩,⟨(R u40 (R u38 Z2031 38) 40),(R (R Z5656 u96 96) u106 106),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u86 Z2788 86),(R Z6210 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4008 u72 72) u96 96),Z7108,(R u15 Z314 15)⟩,⟨Z1381,(R (R Z4902 u72 72) u120 120),Z1381,Z1381⟩,⟨Z2243,(R Z5769 u106 106),Z2243,Z2243⟩,⟨(R u122 Z3101 122),Z6476,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z585,(R Z4356 u87 87),(R Z7253 u82 82),Z585⟩,⟨(R u86 Z1546 86),(R Z5038 u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u38 Z2356 38),Z5864,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3252 127),Z6655,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4640 u120 120),Z7649,(R u15 Z732 15)⟩,⟨(R u40 Z1831 40),Z5186,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2538 113),Z6058,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,(R Z6808 u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z6978,Z88⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4836 u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u40 Z2048 40),Z5694,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u49 Z2927 49),Z6254,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4046 u72 72),Z7135,(R u65 Z441 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z4956 u87 87),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2259,Z5785,Z2259,Z2259⟩,⟨(R u63 Z3140 63),Z6523,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,(R Z4458 u120 120),(R Z7290 u82 82),Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5055 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2390,Z5918,Z2390,Z2390⟩,⟨(R u63 Z3269 63),Z6682,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4682 u120 120),Z7688,(R u79 Z751 79)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5460 u87 87) u96 96),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2595 49),Z6090,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3542,(R Z6835 u68 68),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,Z7006,(R Z164 u20 20)⟩,⟨Z1261,(R (R Z4858 u72 72) u96 96),Z1261,Z1261⟩,⟨Z2137,(R Z5726 u96 96),Z2137,Z2137⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6310,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨Z486,Z4108,(R Z7177 u82 82),Z486⟩,⟨Z1455,Z4992,Z1455,Z1455⟩,⟨(R Z2290 u106 106),Z5830,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3199 u58 58),Z6555,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z669,Z4500,Z7360,Z669⟩,⟨Z1765,Z5136,Z1765,Z1765⟩,⟨Z2454,(R Z5986 u68 68),Z2454,Z2454⟩,⟨Z3327,(R Z6719 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z768 15),Z4720,Z7723,(R u15 Z768 15)⟩,⟨Z1923,(R Z5508 u87 87),Z1923,Z1923⟩,⟨Z2647,Z6132,Z2647,Z2647⟩,⟨Z3601,(R Z6861 u68 68),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R Z6904 u82 82),(R u65 Z21 65)⟩,⟨Z935,(R Z4756 u72 72),Z7760,Z935⟩,⟨(R u38 Z1944 38),(R Z5634 u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2732 113),(R Z6184 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3971,(R Z7047 u82 82),Z247⟩,⟨Z1341,(R (R Z4888 u72 72) u106 106),Z1341,Z1341⟩,⟨Z2217,(R Z5748 u96 96),Z2217,Z2217⟩,⟨Z3071,Z6431,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4176,(R Z7236 u82 82),(R u79 Z555 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5018 u120 120),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2343,(R (R Z5851 u106 106) u120 120),Z2343,Z2343⟩,⟨(R u63 Z3235 63),Z6596,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z715,Z4574,Z7630,Z715⟩,⟨(R u40 Z1819 40),(R Z5169 u120 120),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2526 113),Z6030,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R (R Z6756 u68 68) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,Z6943,(R u1 Z38 1)⟩,⟨(R Z1048 u22 22),(R (R Z4807 u72 72) u87 87),Z7813,(R Z1048 u22 22)⟩,⟨(R u40 Z2036 40),(R Z5661 u96 96),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u63 Z2814 63),(R Z6218 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4020 u72 72),Z7114,(R u79 Z344 79)⟩,⟨Z1388,Z4909,Z1388,Z1388⟩,⟨Z2247,(R Z5773 u106 106),Z2247,Z2247⟩,⟨(R u122 Z3110 122),Z6487,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z589,(R Z4426 u96 96),(R Z7263 u82 82),Z589⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5042,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2360,(R Z5869 u120 120),Z2360,Z2360⟩,⟨(R u127 Z3256 127),Z6660,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4652 u106 106),Z7658,(R u15 Z737 15)⟩,⟨(R u40 Z1835 40),(R Z5191 u120 120),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2544 49),Z6066,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3498,(R Z6819 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,Z6984,(R u1 Z92 1)⟩,⟨(R Z1150 u24 24),(R Z4844 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2084,(R Z5705 u120 120),Z2084,Z2084⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6262,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4072,Z7143,(R u65 Z450 65)⟩,⟨(R u90 Z1424 90),(R Z4962 u87 87),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2264,(R Z5817 u106 106),Z2264,Z2264⟩,⟨(R u127 Z3154 127),Z6535,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4466,Z7332,(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5092 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2398 u102 102),(R Z5954 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3273 63),Z6691,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4690,Z7693,(R u79 Z755 79)⟩,⟨(R u38 Z1881 38),(R Z5467 u87 87),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u49 Z2609 49),Z6095,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3557,(R Z6840 u68 68),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z194,Z3874,Z7012,Z194⟩,⟨(R u90 Z1267 90),(R Z4863 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2143,(R Z5730 u96 96),Z2143,Z2143⟩,⟨Z3018,Z6326,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z497 90),Z4116,(R Z7191 u82 82),(R u90 Z497 90)⟩,⟨Z1470,Z5000,Z1470,Z1470⟩,⟨(R Z2294 u106 106),(R Z5835 u120 120),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3203 u58 58),Z6560,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z688,Z4510,Z7390,Z688⟩,⟨Z1788,(R Z5144 u96 96),Z1788,Z1788⟩,⟨Z2493,(R Z5994 u68 68),Z2493,Z2493⟩,⟨Z3355,(R Z6726 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z4728 u120 120),Z7728,(R (R Z810 u72 72) u96 96)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5600 u96 96),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R Z2671 u20 20),Z6140,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3615,(R Z6874 u68 68),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R Z6908 u82 82),(R u65 Z25 65)⟩,⟨(R u84 Z953 84),(R (R Z4761 u72 72) u106 106),Z7766,(R u84 Z953 84)⟩,⟨Z2016,(R Z5640 u120 120),Z2016,Z2016⟩,⟨(R u113 Z2743 113),(R Z6192 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z3980 u72 72),(R Z7051 u82 82),(R Z268 u22 22)⟩,⟨Z1355,(R Z4893 u72 72),Z1355,Z1355⟩,⟨Z2224,(R Z5752 u96 96),Z2224,Z2224⟩,⟨(R Z3092 u58 58),Z6454,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z565,Z4184,(R Z7243 u82 82),Z565⟩,⟨(R u90 Z1532 90),Z5030,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2348,Z5856,Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z6616,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z720,Z4588,Z7639,Z720⟩,⟨(R u40 Z1823 40),(R (R Z5175 u106 106) u120 120),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2530 113),(R Z6036 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R (R Z6762 u68 68) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,Z6968,(R u1 Z42 1)⟩,⟨(R Z1075 u87 87),(R (R Z4811 u72 72) u87 87),Z7838,(R Z1075 u87 87)⟩,⟨(R u40 Z2040 40),Z5670,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z2846 127),(R Z6227 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,(R Z4028 u72 72),Z7125,Z406⟩,⟨Z1393,(R Z4914 u106 106),Z1393,Z1393⟩,⟨Z2251,Z5777,Z2251,Z2251⟩,⟨Z3116,Z6496,Z3116,Z3116⟩⟩,⟨⟨Z604,Z4438,(R Z7278 u82 82),Z604⟩,⟨(R Z1627 u24 24),Z5046,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2364,Z5883,Z2364,Z2364⟩,⟨(R u127 Z3260 127),Z6666,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4664 u106 106) u120 120),Z7673,(R u79 Z743 79)⟩,⟨Z1846,(R (R Z5440 u87 87) u120 120),Z1846,Z1846⟩,⟨(R u49 Z2551 49),Z6078,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3506,(R Z6825 u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,Z6990,(R u65 Z128 65)⟩,⟨Z1155,(R (R Z4849 u72 72) u96 96),Z1155,Z1155⟩,⟨Z2109,(R (R Z5710 u96 96) u106 106),Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z6274,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z472,(R Z4080 u96 96),Z7159,Z472⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z4980 u96 96),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2276,(R Z5821 u106 106),Z2276,Z2276⟩,⟨(R u127 Z3165 127),Z6540,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4482,Z7343,(R u79 Z646 79)⟩,⟨Z1727,(R Z5116 u96 96),Z1727,Z1727⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5960 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),Z6696,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4698 u120 120),Z7700,(R u15 Z760 15)⟩,⟨Z1911,(R (R Z5492 u87 87) u106 106),Z1911,Z1911⟩,⟨(R u113 Z2623 113),Z6106,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,(R Z6845 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3879,Z7024,(R u1 Z213 1)⟩,⟨Z1280,(R Z4867 u72 72),Z1280,Z1280⟩,⟨Z2151,(R (R Z5734 u96 96) u106 106),Z2151,Z2151⟩,⟨(R u63 Z3031 63),Z6342,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z512,(R Z4146 u96 96),(R Z7216 u82 82),Z512⟩,⟨Z1491,(R (R Z5005 u96 96) u106 106),Z1491,Z1491⟩,⟨Z2314,(R Z5839 u106 106),Z2314,Z2314⟩,⟨Z3211,Z6570,Z3211,Z3211⟩⟩,⟨⟨Z692,(R Z4532 u96 96),Z7449,Z692⟩,⟨Z1798,Z5149,Z1798,Z1798⟩,⟨Z2503,(R Z6006 u68 68),Z2503,Z2503⟩,⟨Z3370,(R (R Z6731 u68 68) u82 82),Z3370,Z3370⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4739 u72 72),Z7738,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1932 38),(R Z5604 u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u84 Z2683 84),Z6154,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3619,(R Z6879 u68 68),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,Z6891,(R u1 Z5 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4745 u72 72),Z7745,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5612,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z2700,Z6160,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z227 65),Z3884,Z7031,(R u65 Z227 65)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z4881 u72 72),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2191,(R Z5739 u96 96),Z2191,Z2191⟩,⟨(R u127 Z3051 127),Z6411,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4162 u106 106),(R Z7227 u82 82),(R u15 Z531 15)⟩,⟨Z1499,(R Z5010 u96 96),Z1499,Z1499⟩,⟨Z2321,(R (R Z5844 u106 106) u120 120),Z2321,Z2321⟩,⟨(R u122 Z3220 122),Z6584,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z697,(R Z4548 u96 96),Z7584,Z697⟩,⟨Z1810,(R Z5154 u120 120),Z1810,Z1810⟩,⟨(R u49 Z2511 49),(R Z6014 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3417,(R Z6744 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R Z6914 u82 82),(R u65 Z30 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z4766 u72 72),Z7791,(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R Z2027 u104 104),(R Z5650 u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u38 Z2765 38),(R Z6200 u82 82),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4002 u72 72),Z7071,(R u15 Z305 15)⟩,⟨Z1364,(R Z4899 u72 72),Z1364,Z1364⟩,⟨Z2240,(R Z5765 u120 120),Z2240,Z2240⟩,⟨(R Z3097 u58 58),Z6472,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z580,(R Z4340 u87 87),(R Z7249 u82 82),Z580⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5035,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u38 Z2353 38),(R Z5861 u120 120),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3249 127),Z6623,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4632,Z7646,(R u15 Z727 15)⟩,⟨Z1828,Z5181,Z1828,Z1828⟩,⟨(R u113 Z2535 113),Z6052,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,(R Z6783 u68 68),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,Z6974,(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4831 u72 72) u106 106),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5691 u106 106),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u40 Z2873 40),Z6246,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4040 u72 72) u120 120),Z7132,(R u65 Z434 65)⟩,⟨Z1413,Z4920,Z1413,Z1413⟩,⟨Z2256,Z5782,Z2256,Z2256⟩,⟨(R u63 Z3128 63),Z6518,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z615 u68 68),Z4452,(R Z7285 u82 82),(R Z615 u68 68)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5051 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2377,Z5907,Z2377,Z2377⟩,⟨(R u63 Z3266 63),Z6676,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4676,Z7680,(R u79 Z748 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5451 u87 87) u120 120),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2573 113),Z6086,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3538,(R Z6831 u68 68),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z159,Z3861,Z6998,Z159⟩,⟨(R Z1257 u26 26),(R (R Z4855 u72 72) u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2133 u106 106),(R Z5715 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6286,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R Z483 u26 26),Z4098,Z7167,(R Z483 u26 26)⟩,⟨Z1452,Z4987,Z1452,Z1452⟩,⟨Z2287,Z5826,Z2287,Z2287⟩,⟨Z3192,Z6551,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z658 79),Z4494,Z7354,(R u79 Z658 79)⟩,⟨(R Z1761 u102 102),(R Z5131 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5970 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R (R Z6714 u68 68) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z765 15),(R Z4712 u120 120),Z7709,(R u15 Z765 15)⟩,⟨(R Z1919 u102 102),(R (R Z5503 u87 87) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2635 113),Z6127,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R Z6853 u68 68),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z6898,(R u1 Z18 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4749 u72 72),Z7756,(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1941 38),Z5616,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2724,(R Z6170 u82 82),Z2724,Z2724⟩⟩,⟨⟨(R u65 Z238 65),Z3903,(R Z7041 u82 82),(R u65 Z238 65)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R (R Z4885 u72 72) u106 106),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2212,(R (R Z5744 u96 96) u120 120),Z2212,Z2212⟩,⟨(R u127 Z3062 127),Z6418,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4170,(R Z7233 u82 82),(R u79 Z545 79)⟩,⟨Z1510,Z5015,Z1510,Z1510⟩,⟨Z2338,(R Z5848 u106 106),Z2338,Z2338⟩,⟨Z3227,Z6591,Z3227,Z3227⟩⟩,⟨⟨Z708,Z4568,Z7594,Z708⟩,⟨Z1815,Z5166,Z1815,Z1815⟩,⟨(R u49 Z2522 49),(R Z6022 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3434,(R (R Z6753 u68 68) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z6928,Z35⟩,⟨Z1043,(R (R (R Z4802 u72 72) u87 87) u96 96),Z7804,Z1043⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5657 u96 96),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u86 Z2797 86),(R Z6212 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4010 u72 72),Z7110,(R u15 Z317 15)⟩,⟨Z1382,(R Z4903 u72 72),Z1382,Z1382⟩,⟨Z2244,(R Z5770 u106 106),Z2244,Z2244⟩,⟨Z3107,Z6480,Z3107,Z3107⟩⟩,⟨⟨Z586,(R (R Z4358 u87 87) u120 120),(R Z7254 u82 82),Z586⟩,⟨Z1553,(R (R Z5039 u106 106) u120 120),Z1553,Z1553⟩,⟨(R u38 Z2357 38),Z5865,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3253 127),Z6656,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4644,Z7650,(R u15 Z733 15)⟩,⟨Z1832,(R Z5187 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2540 113),Z6062,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R Z6815 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,Z6979,(R u1 Z89 1)⟩,⟨Z1141,(R (R Z4838 u72 72) u96 96),Z1141,Z1141⟩,⟨(R u40 Z2049 40),(R Z5699 u120 120),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u49 Z2929 49),Z6256,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4048 u72 72),Z7140,(R u65 Z446 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z4959 u87 87) u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2260,(R Z5786 u120 120),Z2260,Z2260⟩,⟨(R u127 Z3151 127),Z6526,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4460 u120 120),Z7297,(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5056,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5931,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),Z6683,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4684 u120 120),Z7689,(R u79 Z752 79)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R (R Z5461 u87 87) u96 96) u120 120),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u49 Z2596 49),Z6092,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3543,(R Z6836 u68 68),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3866,Z7007,(R Z165 u20 20)⟩,⟨(R u90 Z1262 90),(R Z4860 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2138,(R Z5727 u96 96),Z2138,Z2138⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6311,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4110 u120 120),(R Z7178 u82 82),(R u90 Z488 90)⟩,⟨Z1456,(R Z4995 u106 106),Z1456,Z1456⟩,⟨(R Z2291 u106 106),Z5831,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3200 u58 58),Z6556,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z671,(R Z4502 u120 120),Z7365,Z671⟩,⟨Z1770,(R Z5138 u96 96),Z1770,Z1770⟩,⟨(R u40 Z2465 40),(R Z5990 u68 68),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3328,(R Z6720 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z785 79),(R Z4722 u120 120),Z7724,(R u79 Z785 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5588,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2664,Z6134,Z2664,Z2664⟩,⟨Z3602,(R Z6869 u68 68),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3701,(R Z6905 u82 82),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),(R (R Z4757 u72 72) u96 96),Z7761,(R Z941 u20 20)⟩,⟨Z1977,(R (R Z5635 u106 106) u120 120),Z1977,Z1977⟩,⟨(R u113 Z2733 113),(R Z6186 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z249,(R Z3974 u72 72),(R Z7048 u82 82),Z249⟩,⟨Z1343,(R Z4889 u72 72),Z1343,Z1343⟩,⟨Z2218,(R Z5749 u96 96),Z2218,Z2218⟩,⟨Z3080,Z6438,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z556 79),(R Z4178 u120 120),(R Z7238 u82 82),(R u79 Z556 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5019,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2344,Z5853,Z2344,Z2344⟩,⟨(R u63 Z3237 63),Z6608,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z716,Z4576,Z7633,Z716⟩,⟨Z1820,(R Z5172 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2527 113),Z6031,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,(R (R Z6758 u68 68) u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,Z6959,(R u1 Z39 1)⟩,⟨(R u86 Z1057 86),(R (R Z4808 u72 72) u87 87),Z7815,(R u86 Z1057 86)⟩,⟨(R u40 Z2037 40),Z5667,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u63 Z2815 63),(R Z6220 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4022 u72 72) u106 106),Z7116,(R (R Z349 u72 72) u87 87)⟩,⟨Z1389,(R Z4910 u96 96),Z1389,Z1389⟩,⟨Z2248,Z5774,Z2248,Z2248⟩,⟨(R u122 Z3111 122),Z6488,(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨Z590,(R Z4428 u96 96),(R Z7267 u82 82),Z590⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5043,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2361,(R Z5870 u120 120),Z2361,Z2361⟩,⟨(R u127 Z3257 127),Z6662,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4654 u106 106),Z7662,(R u15 Z739 15)⟩,⟨(R u40 Z1836 40),Z5192,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2545 49),Z6068,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3500,(R Z6820 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,Z6987,(R u1 Z104 1)⟩,⟨(R Z1151 u24 24),(R (R Z4846 u72 72) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2095,(R Z5706 u120 120),Z2095,Z2095⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6264,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4074,Z7148,(R u65 Z452 65)⟩,⟨(R u84 Z1428 84),(R (R Z4963 u87 87) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2273,(R Z5818 u106 106),Z2273,Z2273⟩,⟨(R u127 Z3162 127),Z6536,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4470 u96 96),Z7333,(R u15 Z634 15)⟩,⟨Z1712,(R (R Z5099 u87 87) u120 120),Z1712,Z1712⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5955 u68 68),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3274 63),Z6692,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4692,Z7694,(R u79 Z757 79)⟩,⟨Z1887,(R (R Z5470 u87 87) u120 120),Z1887,Z1887⟩,⟨(R u49 Z2610 49),Z6096,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3559,(R Z6842 u68 68),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3875,Z7013,(R u1 Z200 1)⟩,⟨(R u90 Z1268 90),(R Z4864 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2145,(R Z5731 u96 96),Z2145,Z2145⟩,⟨(R u63 Z3024 63),Z6330,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4118,(R Z7192 u82 82),(R u90 Z499 90)⟩,⟨Z1471,Z5001,Z1471,Z1471⟩,⟨Z2295,(R Z5836 u120 120),Z2295,Z2295⟩,⟨(R u122 Z3208 122),Z6562,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z689,(R Z4522 u96 96),Z7393,Z689⟩,⟨Z1789,(R (R Z5145 u96 96) u120 120),Z1789,Z1789⟩,⟨Z2496,(R Z5996 u68 68),Z2496,Z2496⟩,⟨Z3357,(R Z6727 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z811,(R Z4733 u72 72),Z7730,Z811⟩,⟨(R u38 Z1929 38),(R (R Z5601 u96 96) u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2672 u20 20),Z6146,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3616,(R Z6875 u68 68),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R Z6909 u82 82),(R u65 Z26 65)⟩,⟨(R Z969 u87 87),(R Z4762 u72 72),Z7770,(R Z969 u87 87)⟩,⟨Z2019,Z5643,Z2019,Z2019⟩,⟨(R u113 Z2744 113),(R Z6194 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z3990 u72 72) u87 87),Z7057,(R u86 Z281 86)⟩,⟨Z1356,(R Z4894 u72 72),Z1356,Z1356⟩,⟨Z2229,(R Z5761 u106 106),Z2229,Z2229⟩,⟨(R Z3093 u58 58),Z6455,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z567,Z4186,(R Z7244 u82 82),Z567⟩,⟨(R u90 Z1533 90),Z5031,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2349,(R Z5857 u120 120),Z2349,Z2349⟩,⟨(R u63 Z3242 63),Z6618,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z721,(R Z4621 u106 106),Z7640,Z721⟩,⟨(R u40 Z1824 40),(R Z5177 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2531 113),Z6038,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,(R Z6769 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,Z6969,(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4812 u72 72) u87 87),Z7840,(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5671,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u127 Z2849 127),(R Z6228 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4032 u72 72),Z7126,(R u1 Z414 1)⟩,⟨Z1394,Z4915,Z1394,Z1394⟩,⟨Z2252,Z5778,Z2252,Z2252⟩,⟨Z3117,Z6498,Z3117,Z3117⟩⟩,⟨⟨Z607,Z4440,(R Z7279 u82 82),Z607⟩,⟨(R Z1628 u24 24),Z5047,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u38 Z2365 38),(R Z5886 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3261 127),Z6667,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4668 u106 106),Z7674,(R u79 Z744 79)⟩,⟨Z1847,(R Z5441 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2568 113),Z6080,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3517,(R Z6826 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,Z6993,(R u65 Z129 65)⟩,⟨Z1235,(R (R Z4851 u72 72) u96 96),Z1235,Z1235⟩,⟨Z2121,(R Z5711 u96 96),Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z6276,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z474,Z4084,Z7160,Z474⟩,⟨(R u90 (R u84 Z1435 84) 90),Z4981,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2277,(R Z5822 u106 106),Z2277,Z2277⟩,⟨(R u127 Z3166 127),Z6546,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4484,Z7347,(R u79 Z647 79)⟩,⟨(R u38 Z1729 38),Z5117,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5962 u68 68) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6702,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4700 u120 120),Z7701,(R u15 Z761 15)⟩,⟨Z1912,(R (R Z5496 u87 87) u120 120),Z1912,Z1912⟩,⟨(R u113 Z2624 113),Z6108,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3578,(R Z6846 u68 68),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z218,Z3880,Z7025,Z218⟩,⟨Z1287,(R (R Z4876 u72 72) u106 106),Z1287,Z1287⟩,⟨Z2154,(R (R (R Z5735 u96 96) u106 106) u120 120),Z2154,Z2154⟩,⟨(R u63 Z3037 63),Z6403,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4147 u96 96),(R Z7217 u82 82),(R u15 Z518 15)⟩,⟨Z1494,(R Z5006 u96 96),Z1494,Z1494⟩,⟨Z2316,(R (R Z5840 u106 106) u120 120),Z2316,Z2316⟩,⟨(R u122 Z3214 122),Z6572,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z693,(R Z4534 u96 96),Z7450,Z693⟩,⟨Z1799,(R Z5150 u106 106),Z1799,Z1799⟩,⟨(R Z2504 u104 104),(R Z6008 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3375,(R Z6737 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4740 u72 72) u96 96),Z7739,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1933 38),(R (R Z5605 u96 96) u120 120),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u84 Z2688 84),Z6155,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3620,(R Z6881 u68 68),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,Z6893,(R u1 Z8 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4746 u72 72),Z7746,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5613,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u49 Z2706 49),Z6162,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,Z7032,(R u65 Z232 65)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z4882 u72 72),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2197,(R (R Z5740 u96 96) u120 120),Z2197,Z2197⟩,⟨(R u127 Z3056 127),Z6412,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4164 u106 106),(R Z7228 u82 82),(R u79 Z539 79)⟩,⟨Z1500,(R Z5011 u96 96),Z1500,Z1500⟩,⟨Z2326,(R Z5845 u106 106),Z2326,Z2326⟩,⟨(R u122 Z3221 122),Z6586,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z702,(R Z4550 u96 96),Z7585,Z702⟩,⟨Z1812,Z5155,Z1812,Z1812⟩,⟨(R u49 Z2514 49),(R Z6016 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,(R Z6746 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,(R Z6915 u82 82),(R u65 Z31 65)⟩,⟨Z1023,(R Z4767 u72 72),Z7792,Z1023⟩,⟨(R Z2028 u104 104),(R Z5653 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u38 Z2767 38),(R Z6202 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4004 u72 72),Z7096,(R u15 Z308 15)⟩,⟨Z1366,(R Z4900 u72 72),Z1366,Z1366⟩,⟨Z2241,Z5767,Z2241,Z2241⟩,⟨(R u122 Z3099 122),Z6474,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z581,(R (R Z4344 u87 87) u106 106),(R Z7251 u82 82),Z581⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5036 u106 106),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2354,Z5862,Z2354,Z2354⟩,⟨(R u127 Z3250 127),Z6624,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4634,Z7647,(R u15 Z730 15)⟩,⟨(R u40 Z1829 40),Z5182,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2536 113),Z6054,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,(R Z6790 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,Z6976,(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4834 u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5692 u106 106),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R Z2881 u24 24),Z6248,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4042 u72 72),Z7133,(R u65 Z437 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4953 u87 87),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2257,(R Z5783 u120 120),Z2257,Z2257⟩,⟨(R u63 Z3137 63),Z6519,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z616 u68 68),Z4454,(R Z7287 u82 82),(R Z616 u68 68)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5052,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2378,Z5911,Z2378,Z2378⟩,⟨(R u63 Z3267 63),Z6679,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4678,Z7683,(R u79 Z749 79)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5452 u87 87),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6087,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3539,(R Z6833 u68 68),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3862,Z6999,(R Z162 u20 20)⟩,⟨(R Z1259 u26 26),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2134 u106 106),(R Z5716 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6288,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R Z484 u26 26),Z4100,Z7168,(R Z484 u26 26)⟩,⟨Z1453,(R Z4988 u120 120),Z1453,Z1453⟩,⟨Z2288,Z5827,Z2288,Z2288⟩,⟨Z3197,Z6552,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),Z4496,Z7357,(R u79 Z659 79)⟩,⟨(R Z1762 u106 106),Z5134,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5980 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R Z6715 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),Z4714,Z7710,(R u15 Z766 15)⟩,⟨(R Z1920 u102 102),(R (R Z5506 u87 87) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2636 113),Z6130,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3594,(R Z6858 u68 68),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z6899,(R u65 Z19 65)⟩,⟨Z917,(R Z4750 u72 72),Z7757,Z917⟩,⟨(R u38 Z1942 38),Z5626,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2727 113),(R Z6172 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3959,(R Z7042 u82 82),(R u65 Z239 65)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2214,(R Z5745 u96 96),Z2214,Z2214⟩,⟨(R u127 Z3063 127),Z6420,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4172,(R Z7234 u82 82),(R u79 Z550 79)⟩,⟨Z1516,Z5016,Z1516,Z1516⟩,⟨Z2340,(R Z5849 u106 106),Z2340,Z2340⟩,⟨(R u63 Z3232 63),Z6594,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z710,Z4570,Z7595,Z710⟩,⟨Z1817,Z5167,Z1817,Z1817⟩,⟨(R u49 Z2524 49),(R Z6023 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,(R (R Z6754 u68 68) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,Z6930,(R u1 Z36 1)⟩,⟨(R Z1044 u22 22),(R (R Z4803 u72 72) u87 87),Z7809,(R Z1044 u22 22)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5659 u96 96),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6214 u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4012 u72 72),Z7112,(R u15 Z320 15)⟩,⟨Z1383,(R Z4906 u87 87),Z1383,Z1383⟩,⟨Z2245,(R (R Z5771 u106 106) u120 120),Z2245,Z2245⟩,⟨(R u122 Z3108 122),Z6482,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z587,Z4422,(R Z7255 u82 82),Z587⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5040 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2358,(R Z5866 u120 120),Z2358,Z2358⟩,⟨(R u127 Z3254 127),Z6658,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4646,Z7655,(R u15 Z734 15)⟩,⟨Z1833,Z5189,Z1833,Z1833⟩,⟨Z2541,Z6063,Z2541,Z2541⟩,⟨Z3495,(R Z6816 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,Z6980,(R u1 Z90 1)⟩,⟨Z1142,(R Z4839 u72 72),Z1142,Z1142⟩,⟨(R u40 Z2050 40),Z5700,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u49 Z2930 49),Z6258,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4050,Z7141,(R u65 Z447 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z4960 u87 87),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2261,(R Z5787 u120 120),Z2261,Z2261⟩,⟨(R u127 Z3152 127),Z6527,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4462,Z7321,(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5089 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5939,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),Z6684,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4686,Z7691,(R u79 Z753 79)⟩,⟨Z1871,(R (R Z5462 u87 87) u96 96),Z1871,Z1871⟩,⟨(R u49 Z2597 49),Z6093,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3553,(R Z6837 u68 68),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3868,Z7010,(R Z166 u20 20)⟩,⟨(R u90 Z1264 90),(R (R Z4861 u72 72) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2140,(R Z5728 u96 96),Z2140,Z2140⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6314,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4112 u120 120),(R Z7179 u82 82),(R u90 Z491 90)⟩,⟨Z1464,Z4997,Z1464,Z1464⟩,⟨(R Z2292 u106 106),(R Z5832 u120 120),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3201,Z6558,Z3201,Z3201⟩⟩,⟨⟨Z677,(R Z4504 u120 120),Z7375,Z677⟩,⟨Z1786,(R Z5140 u96 96),Z1786,Z1786⟩,⟨Z2477,(R Z5991 u68 68),Z2477,Z2477⟩,⟨Z3351,(R Z6721 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z788 79),(R Z4724 u120 120),Z7725,(R u79 Z788 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5591 u106 106),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R Z2669 u20 20),Z6136,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3613,(R Z6870 u68 68),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R Z6906 u82 82),(R u65 Z23 65)⟩,⟨(R u84 Z951 84),(R Z4758 u72 72),Z7763,(R u84 Z951 84)⟩,⟨(R u40 Z1978 40),(R Z5636 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2738 113),(R Z6188 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z251 38),(R Z3976 u72 72),(R Z7049 u82 82),(R u38 Z251 38)⟩,⟨Z1344,(R Z4890 u72 72),Z1344,Z1344⟩,⟨Z2219,(R (R Z5750 u96 96) u120 120),Z2219,Z2219⟩,⟨Z3089,Z6442,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z557 79),(R Z4180 u120 120),(R Z7239 u82 82),(R u79 Z557 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5020,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2345,(R Z5854 u120 120),Z2345,Z2345⟩,⟨(R u63 Z3238 63),Z6610,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z718,(R Z4580 u120 120),Z7634,Z718⟩,⟨Z1821,(R Z5173 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2528 113),Z6032,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R (R Z6759 u68 68) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,Z6960,(R u1 Z40 1)⟩,⟨(R u86 Z1058 86),(R (R Z4809 u72 72) u87 87),Z7835,(R u86 Z1058 86)⟩,⟨(R u40 Z2038 40),Z5668,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z2820 63),(R Z6222 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4024 u72 72) u106 106),Z7118,(R u40 Z366 40)⟩,⟨Z1390,Z4911,Z1390,Z1390⟩,⟨Z2249,Z5775,Z2249,Z2249⟩,⟨(R u122 Z3112 122),Z6494,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨Z591,Z4430,(R Z7268 u82 82),Z591⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5044 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u38 Z2362 38),(R Z5872 u120 120),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3258 127),Z6663,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4656 u106 106),Z7663,(R u15 Z741 15)⟩,⟨(R u40 Z1837 40),(R (R Z5432 u87 87) u96 96),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2547 49),Z6070,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3501,(R Z6821 u68 68),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,Z6988,(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R Z4847 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2107,Z5707,Z2107,Z2107⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6270,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z455,Z4076,Z7150,Z455⟩,⟨(R u84 Z1429 84),(R Z4964 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2274,(R Z5819 u106 106),Z2274,Z2274⟩,⟨(R u127 Z3163 127),Z6538,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z643,Z4474,Z7338,Z643⟩,⟨(R u38 Z1723 38),(R Z5100 u87 87),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5956 u68 68),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3291 127),Z6694,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z758,Z4694,Z7695,Z758⟩,⟨Z1891,(R Z5472 u87 87),Z1891,Z1891⟩,⟨(R u113 Z2621 113),(R Z6102 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3561,(R Z6843 u68 68),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3876,Z7014,(R u1 Z201 1)⟩,⟨(R u90 Z1271 90),(R (R Z4865 u72 72) u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2147,(R (R Z5732 u96 96) u106 106),Z2147,Z2147⟩,⟨(R u63 Z3025 63),Z6334,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4138,(R Z7197 u82 82),(R u90 Z502 90)⟩,⟨Z1479,(R Z5002 u96 96),Z1479,Z1479⟩,⟨Z2300,Z5837,Z2300,Z2300⟩,⟨(R u122 Z3209 122),Z6563,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z690,(R (R Z4527 u96 96) u106 106),Z7412,Z690⟩,⟨Z1796,(R Z5146 u96 96),Z1796,Z1796⟩,⟨(R Z2501 u104 104),(R Z5998 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3359,(R Z6728 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4736 u72 72) u87 87),Z7736,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1930 38),(R Z5602 u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2673 u20 20),Z6150,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3617,(R Z6876 u68 68),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R Z6911 u82 82),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4763 u72 72),Z7771,(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2022,Z5645,Z2022,Z2022⟩,⟨(R u113 Z2745 113),(R Z6195 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z3992 u72 72) u87 87),Z7058,(R u86 Z290 86)⟩,⟨Z1357,(R (R Z4895 u72 72) u120 120),Z1357,Z1357⟩,⟨Z2236,Z5762,Z2236,Z2236⟩,⟨(R Z3094 u58 58),Z6456,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z573,(R Z4320 u87 87),(R Z7245 u82 82),Z573⟩,⟨(R u86 Z1534 86),Z5032,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u38 Z2350 38),Z5858,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3244 63),Z6619,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z722,(R Z4622 u106 106),Z7641,Z722⟩,⟨(R u40 Z1825 40),Z5178,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2532 113),Z6040,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,(R Z6773 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z6971,(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4827 u72 72) u96 96),Z7844,(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z5688 u106 106),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6234,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4034 u72 72),Z7128,(R u1 Z415 1)⟩,⟨Z1400,Z4917,Z1400,Z1400⟩,⟨Z2253,Z5779,Z2253,Z2253⟩,⟨Z3122,Z6502,Z3122,Z3122⟩⟩,⟨⟨(R Z612 u68 68),(R Z4444 u106 106),(R Z7281 u82 82),(R Z612 u68 68)⟩,⟨Z1629,(R Z5048 u120 120),Z1629,Z1629⟩,⟨(R u38 Z2366 38),Z5891,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3263 127),Z6668,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4670 u106 106),Z7676,(R u79 Z745 79)⟩,⟨Z1852,(R Z5442 u87 87),Z1852,Z1852⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6082,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3521,(R Z6827 u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,Z6995,(R u65 Z130 65)⟩,⟨Z1247,(R (R (R Z4852 u72 72) u96 96) u106 106),Z1247,Z1247⟩,⟨Z2125,(R Z5712 u96 96),Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z6278,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z480 u26 26),Z4090,Z7161,(R Z480 u26 26)⟩,⟨(R u90 Z1436 90),Z4983,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2278,Z5823,Z2278,Z2278⟩,⟨Z3175,Z6547,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z648 79),(R Z4486 u106 106),Z7348,(R u79 Z648 79)⟩,⟨Z1736,Z5125,Z1736,Z1736⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5964 u68 68) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,Z6703,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z762 15),Z4704,Z7702,(R u15 Z762 15)⟩,⟨Z1913,(R Z5498 u87 87),Z1913,Z1913⟩,⟨(R u113 Z2632 113),Z6110,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3585,(R Z6850 u68 68),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3881,Z7027,(R u65 Z221 65)⟩,⟨(R u90 Z1317 90),(R Z4877 u72 72),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2159 u58 58),(R (R Z5736 u96 96) u106 106),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u127 Z3045 127),Z6406,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4152,(R Z7219 u82 82),(R u15 Z519 15)⟩,⟨Z1495,(R Z5007 u96 96),Z1495,Z1495⟩,⟨Z2317,(R Z5841 u106 106),Z2317,Z2317⟩,⟨(R u122 Z3215 122),Z6578,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z694,(R Z4538 u96 96),Z7567,Z694⟩,⟨Z1800,Z5151,Z1800,Z1800⟩,⟨(R Z2505 u104 104),(R Z6010 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3397,(R Z6738 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4741 u72 72),Z7742,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1934 38),(R Z5607 u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u84 Z2689 84),Z6156,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3632,(R Z6884 u82 82),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33387 ok33387)
