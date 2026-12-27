import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s31661 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342691) (lf 1062942977795899412) (lf 90117)) (node (lf 303139) (lf 1134986279256260624) (lf 108859436351556) (lf 303139)) (node (lf 15638077577) (lf 9298023806540972556346) (lf 15638077577) (lf 15638077577)) (node (lf 17248952553) (lf 14965948476) (lf 17248952553) (lf 17248952553))) (node (node (lf 1138699) (lf 107212048171024) (lf 801730899128762404) (lf 1138699)) (node (lf 61026049777679) (lf 918820090991050776) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948557) (lf 119854821277786) (lf 16174948557) (lf 16174948557)) (node (lf 2072701) (lf 127558315049064) (lf 2072701) (lf 2072701))) (node (node (lf 10035172900632860393480) (lf 878300895061114926) (lf 1062940778772856870) (lf 10035172900632860393480)) (node (lf 101167217918116) (lf 7527055294175667142684) (lf 101167217918116) (lf 101167217918116)) (node (lf 1876131) (lf 1044940126306500620) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 8560117987306438590472) (lf 3211529) (lf 3211529))) (node (node (lf 3959644171) (lf 918839882200670272) (lf 1062947375842623538) (lf 3959644171)) (node (lf 1126004372998078618) (lf 918829987938271278) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906726059) (lf 105014501015590) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 801717704049704972) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1204363) (lf 3309941) (lf 101162854842388) (lf 1204363)) (node (lf 6912598055) (lf 8855220860888101011472) (lf 1062958371496099910) (lf 6912598055)) (node (lf 129206375243915) (lf 1135009369001230394) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727597867109) (lf 13959422020) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624500363) (lf 107214597963800) (lf 1062939679261163556) (lf 13624500363)) (node (lf 1433745) (lf 864790088797028376) (lf 1433745) (lf 1433745)) (node (lf 12618104422856248573974) (lf 1004379691844468744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007735) (lf 630578722407284744) (lf 1007735) (lf 1007735))) (node (node (lf 1812111379) (lf 95665565057059) (lf 8560090984400371990570) (lf 1812111379)) (node (lf 135802102669463) (lf 7084387479601361141788) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852630117) (lf 4228349972) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 8707773004689676255240) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 927853686511222860) (lf 1062950674377441336) (lf 18143888187405)) (node (lf 1564735) (lf 819754096281436212) (lf 1564735) (lf 1564735)) (node (lf 13429788193594314408012) (lf 122606955495466) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3522881) (lf 909804095509331980) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 114362765885460) (lf 9463472261)) (node (lf 7046897703) (lf 8043618164838932889616) (lf 1062977063193772136) (lf 7046897703)) (node (lf 14027432139) (lf 981890278326222912) (lf 14027432139) (lf 14027432139)) (node (lf 16577880247) (lf 108858027163718) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940491) (lf 131948911812632) (lf 90167738777636) (lf 9731940491)) (node (lf 100617462112403) (lf 102262634922008) (lf 100617462112403) (lf 100617462112403)) (node (lf 14698520733) (lf 74773166587912) (lf 14698520733) (lf 14698520733)) (node (lf 2023663) (lf 738665111182671880) (lf 2023663) (lf 2023663))) (node (node (lf 10182728842672787832836) (lf 1080962874132160564) (lf 114360618352682) (lf 10182728842672787832836)) (node (lf 3825655833) (lf 918820093944234012) (lf 3825655833) (lf 3825655833)) (node (lf 6912794663) (lf 12818743316) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 76970377510924) (lf 3490079) (lf 3490079))) (node (node (lf 516123) (lf 131954482479190) (lf 1044936275599704120) (lf 516123)) (node (lf 12953526433) (lf 8855355988668131672116) (lf 12953526433) (lf 12953526433)) (node (lf 7584211023) (lf 97862910771250) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 909804098328018956) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208351879) (lf 107212047581200) (lf 747687702660694052) (lf 11208351879)) (node (lf 11745452171) (lf 981863889644470288) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967755) (lf 112158239883340) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389615707) (lf 129756331606111) (lf 8389615707) (lf 8389615707))) (node (node (lf 3154239495) (lf 878307490923020316) (lf 801732000922091558) (lf 3154239495)) (node (lf 33538661834773) (lf 1135019264605519896) (lf 33538661834773) (lf 33538661834773)) (node (lf 1585337444088922144) (lf 105012755857420) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657838145) (lf 7453250292487068925960) (lf 8657838145) (lf 8657838145))) (node (node (lf 13745439023113) (lf 918836589504331834) (lf 828760192534904882) (lf 13745439023113)) (node (lf 12416630964) (lf 6862999539014284247086) (lf 12416630964) (lf 12416630964)) (node (lf 8121032805) (lf 114360215920676) (lf 8121032805) (lf 8121032805)) (node (lf 3309867) (lf 6567788564747913576460) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627507527822) (lf 131954482544752) (lf 1062958370958917692) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 864791190456238134) (lf 47834057990151) (lf 47834057990151)) (node (lf 8855513644349823500462) (lf 122607895199800) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391835) (lf 114360215437332) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3309933) (lf 97861098684436) (lf 548875)) (node (lf 1351843) (lf 7084252365015470014480) (lf 111058459639876) (lf 1351843)) (node (lf 50033081294923) (lf 918836586618650682) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990771) (lf 129755190755388) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 1080971122617221136) (lf 7305739405685070168100) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 1134992876326060056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026216531) (lf 138546787582048) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926889558077) (lf 630578715964833800) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1224996691971768328) (lf 864786796906020910) (lf 8707773021182350671910) (lf 1224996691971768328)) (node (lf 12349513892) (lf 7084360458003596869660) (lf 12349513892) (lf 12349513892)) (node (lf 1892515) (lf 105012756643852) (lf 1892515) (lf 1892515)) (node (lf 3260685) (lf 114358336585736) (lf 3260685) (lf 3260685))) (node (node (lf 10537361547) (lf 105564055715904) (lf 1044949474705473586) (lf 10537361547)) (node (lf 35738222026781) (lf 927837188803641390) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846250155) (lf 1004411579695415334) (lf 16846250155) (lf 16846250155)) (node (lf 3440955) (lf 8707664920497642422284) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 13959135252) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 7084360451406527102992) (lf 1044946171204354122) (lf 100617059360903)) (node (lf 8634058124478226456770) (lf 918839883542921280) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13724936103172250681396) (lf 14965948484) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 42332338626571) (lf 105564055535640) (lf 90165456961572) (lf 42332338626571)) (node (lf 1974465) (lf 98964099989528) (lf 1974465) (lf 1974465)) (node (lf 67626072694811) (lf 860277697908342792) (lf 67626072694811) (lf 67626072694811)) (node (lf 909407) (lf 74770817384456) (lf 909407) (lf 909407))) (node (node (lf 3422773267) (lf 1135002774548742190) (lf 7453313361573549899818) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 837755300651417628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564517) (lf 12818350100) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 114358337044488) (lf 3424537) (lf 3424537))) (node (node (lf 10477894764999764770828) (lf 112161125564492) (lf 101160573239352) (lf 10477894764999764770828)) (node (lf 516143) (lf 837768493180338228) (lf 516143) (lf 516143)) (node (lf 16980484331) (lf 909820589593149482) (lf 16980484331) (lf 16980484331)) (node (lf 3227973) (lf 76973599064076) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3539327) (lf 13959315476) (lf 1105927)) (node (lf 7046733833) (lf 7527136352371890192400) (lf 7046733833) (lf 7046733833)) (node (lf 15906513101) (lf 1080969471202164800) (lf 15906513101) (lf 15906513101)) (node (lf 66528440393785) (lf 1062972120894373958) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13758505101) (lf 13087211544) (lf 6789167522324991524902) (lf 13758505101)) (node (lf 133603213631667) (lf 105558888153112) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980222109) (lf 114358336872456) (lf 16980222109) (lf 16980222109)) (node (lf 1958079) (lf 6272640657369000624136) (lf 1958079) (lf 1958079))) (node (node (lf 10182836931263069331460) (lf 878307492667850806) (lf 7453376411968333201450) (lf 10182836931263069331460)) (node (lf 35737953542169) (lf 9298086840443081441308) (lf 35737953542169) (lf 35737953542169)) (node (lf 15638257831) (lf 860280998322323492) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 1062926485121302540) (lf 3260709) (lf 3260709))) (node (node (lf 1319067) (lf 119859854442586) (lf 1044936276405190712) (lf 1319067)) (node (lf 565315) (lf 1080962874132316212) (lf 565315) (lf 565315)) (node (lf 7449927759) (lf 1044940128856637490) (lf 7449927759) (lf 7449927759)) (node (lf 3457359) (lf 114358605479948) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 878297594512916496) (lf 8707610890496253411364) (lf 7305658333200028598407)) (node (lf 1400997) (lf 981863890047156240) (lf 1400997) (lf 1400997)) (node (lf 131405532717199) (lf 1135019264605880396) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255266907) (lf 14966980724) (lf 8255266907) (lf 8255266907))) (node (node (lf 9731956871) (lf 89620667351068) (lf 8560118003799113007142) (lf 9731956871)) (node (lf 64324987412501) (lf 6443155480) (lf 64324987412501) (lf 64324987412501)) (node (lf 942181) (lf 860278797688422412) (lf 942181) (lf 942181)) (node (lf 141304157569216) (lf 765686711228645384) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 84626873552489231146975240) (lf 981886984287633466) (lf 891810587452342322) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 810743598491795502) (lf 33539064487979) (lf 33539064487979)) (node (lf 16175145189) (lf 1044940127917113380) (lf 16175145189) (lf 16175145189)) (node (lf 3440943) (lf 7453232280287582666764) (lf 3440943) (lf 3440943))) (node (node (lf 4362346525) (lf 702640708586242064) (lf 111058459639868) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 918834385313693750) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132323242088) (lf 1062954527768805432) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3318163) (lf 801731996492808212) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1062947375842476052) (lf 1138821)) (node (lf 1351717) (lf 702640714760290320) (lf 13959594052) (lf 1351717)) (node (lf 58829174300683) (lf 981886979791339578) (lf 58829174300683) (lf 58829174300683)) (node (lf 7986896947) (lf 12818743356) (lf 7986896947) (lf 7986896947))) (node (node (lf 9597722763) (lf 1135014318145765392) (lf 8707691955289546227748) (lf 9597722763)) (node (lf 16040452267) (lf 927837185984806936) (lf 16040452267) (lf 16040452267)) (node (lf 12470404365078690807826) (lf 122606687084582) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 14020102025499227553852) (lf 6567671468958578475016) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 9731940489) (lf 927848737299611694) (lf 114360350310438) (lf 9731940489)) (node (lf 93696104730989123407855654) (lf 8855247889082935050268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990851) (lf 122606552645652) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 74774575808520) (lf 3408145) (lf 3408145))) (node (node (lf 14698111123) (lf 105564055797824) (lf 1062947375842738226) (lf 14698111123)) (node (lf 68723570860061) (lf 1080959575597514798) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129722712141) (lf 122606687240230) (lf 62129722712141) (lf 62129722712141)) (node (lf 3309885) (lf 7305739392490930634764) (lf 3309885) (lf 3309885)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 108856349327380) (lf 2483101701)) (node (lf 1035927981531652258) (lf 8855247882485865283600) (lf 127557308317778) (lf 1035927981531652258)) (node (lf 8634058124478159274122) (lf 927847082797678656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 129755190755396) (lf 2023543) (lf 2023543))) (node (node (lf 42333143965709) (lf 112161125400600) (lf 7453376408669798318116) (lf 42333143965709)) (node (lf 1466419) (lf 100062001020952) (lf 1466419) (lf 1466419)) (node (lf 16846119115) (lf 1004396184519131144) (lf 16846119115) (lf 16846119115)) (node (lf 2105591) (lf 74774575480840) (lf 2105591) (lf 2105591))) (node (node (lf 97866870866067) (lf 927848737702264884) (lf 828755797709619242) (lf 97866870866067)) (node (lf 1515577) (lf 864776896133988380) (lf 1515577) (lf 1515577)) (node (lf 15906676901) (lf 111063492804628) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 1044909888126124040) (lf 3391773) (lf 3391773))) (node (node (lf 10805813389) (lf 113262784593998) (lf 8707755016679445807160) (lf 10805813389)) (node (lf 1564847) (lf 7600923348458071916596) (lf 1564847) (lf 1564847)) (node (lf 16175177933) (lf 1062954526829281322) (lf 16175177933) (lf 16175177933)) (node (lf 3162439) (lf 76971317428236) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 107214061027363) (lf 129749620506644) (lf 4764803079)) (node (lf 1333122668064718856) (lf 864770299735310352) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1062963875027697804) (lf 9298239982621621616704) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13872528070710259515496) (lf 1044946177043005514) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7526974222789667537028) (lf 878297595318222876) (lf 936842192121839654) (lf 7526974222789667537028)) (node (lf 8929061900174174208146) (lf 105561169854488) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 778331) (lf 1044940126038065160) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 936839991085285384) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691192343) (lf 981891933365026870) (lf 909820591002435626) (lf 3691192343)) (node (lf 66524279119897) (lf 981870487116922908) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577781927) (lf 105014366797860) (lf 16577781927) (lf 16577781927)) (node (lf 3375401) (lf 738667308729532428) (lf 3375401) (lf 3375401))) (node (node (lf 1826977) (lf 131948912312355) (lf 13959200828) (lf 1826977)) (node (lf 1630403) (lf 1135006070466150452) (lf 1630403) (lf 1630403)) (node (lf 16175194347) (lf 105015709040696) (lf 16175194347) (lf 16175194347)) (node (lf 3277139) (lf 1062926485658894348) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1677795335) (lf 837759150552727568) (lf 765702101170208804) (lf 1677795335)) (node (lf 1351821) (lf 79172891050000) (lf 1351821) (lf 1351821)) (node (lf 8781650092566125265038) (lf 1135020364117311566) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980599003) (lf 129749620613202) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222791) (lf 107212853477404) (lf 909818389160493094) (lf 11745222791)) (node (lf 31339638464533) (lf 1080983764853276696) (lf 31339638464533) (lf 31339638464533)) (node (lf 843811) (lf 105012756185100) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 936846588155150344) (lf 3219847) (lf 3219847))) (node (node (lf 10330428900450345598984) (lf 1080966176089964602) (lf 1044932977064640562) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 837765194645454894) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742795) (lf 90167738884132) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 6789167508031340363788) (lf 3162419) (lf 3162419))) (node (node (lf 6509830169) (lf 837748699420622864) (lf 13959594044) (lf 6509830169)) (node (lf 1035941177349128326) (lf 100063611977782) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1657395039200723048) (lf 14965833788) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3473761) (lf 1062940778772611092) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 909828284765110292) (lf 1138823)) (node (lf 1026919682161262724) (lf 7600842263873569800208) (lf 127551134302276) (lf 1026919682161262724)) (node (lf 99740291233316286277107722) (lf 102262635233338) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846315699) (lf 122608834625604) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 95668450738200) (lf 909817289648865316) (lf 11476787339)) (node (lf 131403384971431) (lf 1080959575597105176) (lf 131403384971431) (lf 131403384971431)) (node (lf 47834326425623) (lf 14966980671) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754468946156) (lf 7453115184498247565320) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 14027071633) (lf 95668451147822) (lf 801734196187250730) (lf 14027071633)) (node (lf 101717107957911) (lf 819740900531290140) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315726437) (lf 122606955347988) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 1044909887320522760) (lf 3522833) (lf 3522833))) (node (node (lf 8043618171440365453450) (lf 105564055994432) (lf 1062947376379822130) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 1135002771931463726) (lf 68723570810909) (lf 68723570810909)) (node (lf 68727060930637) (lf 105014501474342) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408193) (lf 8560117989505461846028) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 127550328700948) (lf 4630618117)) (node (lf 3825524773) (lf 819734303461523472) (lf 129756331671660) (lf 3825524773)) (node (lf 59928551710733) (lf 981890277923536960) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147447) (lf 7785406532) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797105876965343236) (lf 13086933016) (lf 114360215814180) (lf 9887797105876965343236)) (node (lf 92487031319406406334308386) (lf 864793387331960856) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1794253) (lf 105012487749640) (lf 1794253) (lf 1794253)) (node (lf 2056439) (lf 738665109706276872) (lf 2056439) (lf 2056439))) (node (node (lf 15944596496389) (lf 98966986031156) (lf 1044928579018129450) (lf 15944596496389)) (node (lf 66524279136309) (lf 9298023790048298139676) (lf 66524279136309) (lf 66524279136309)) (node (lf 7986815079) (lf 14965948436) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 765688905285664780) (lf 3359007) (lf 3359007))) (node (node (lf 270351) (lf 1135020368882270286) (lf 114361557991480) (lf 270351)) (node (lf 11806492703664705601592) (lf 864790092555223092) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9298240007368016167116) (lf 97860763222066) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342663) (lf 936857583540027404) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597689991) (lf 13086933027) (lf 6272640672762163413028) (lf 9597689991)) (node (lf 10994520702000933650442) (lf 918813495263854608) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 61028197556239) (lf 112156629188684) (lf 61028197556239) (lf 61028197556239)) (node (lf 13872528070710259417144) (lf 13959422034) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3154255887) (lf 878301993364799516) (lf 801731997163995174) (lf 3154255887)) (node (lf 31339638579237) (lf 981896874993221656) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827023) (lf 74774575833096) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 6567806576947399835656) (lf 8658034785) (lf 8658034785))) (node (node (lf 5838921751) (lf 1135007172595253302) (lf 8707908131370195288106) (lf 5838921751)) (node (lf 8120639513) (lf 1134992876326617116) (lf 8120639513) (lf 8120639513)) (node (lf 66528037642343) (lf 122606552907812) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522857) (lf 936838891842076684) (lf 3522857) (lf 3522857))) (node (node (lf 1826971) (lf 13087211616) (lf 7785185340) (lf 1826971)) (node (lf 11953940561512599404548) (lf 7527109351664846848054) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943791) (lf 1004413779926663224) (lf 16040943791) (lf 16040943791)) (node (lf 3424599) (lf 90163980304404) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9739988966106397196292) (lf 927848735286345744) (lf 6789203550022498926628) (lf 9739988966106397196292)) (node (lf 129753781928076) (lf 783712100156669976) (lf 129753781928076) (lf 129753781928076)) (node (lf 114912858316945) (lf 138546787385430) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846250203) (lf 1062977068226936936) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187857) (lf 1134992876326117404) (lf 91267250225190) (lf 1187857)) (node (lf 64325524299813) (lf 131949449314328) (lf 64325524299813) (lf 64325524299813)) (node (lf 1892581) (lf 909832137485139980) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 801715508247674888) (lf 3318163) (lf 3318163))) (node (node (lf 3959660571) (lf 1135009371618508858) (lf 909824986230325298) (lf 3959660571)) (node (lf 138001260109979) (lf 864786792409727022) (lf 138001260109979) (lf 138001260109979)) (node (lf 7181262891) (lf 801731999512805414) (lf 7181262891) (lf 7181262891)) (node (lf 3326259) (lf 8560054939110678544396) (lf 3326259) (lf 3326259))) (node (node (lf 10805813393) (lf 981863889643962384) (lf 127551134302268) (lf 10805813393)) (node (lf 1908935) (lf 7600923351756606799930) (lf 1908935) (lf 1908935)) (node (lf 16175194321) (lf 13959159868) (lf 16175194321) (lf 16175194321)) (node (lf 3162467) (lf 93463052107796) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 93466273333268) (lf 155653)) (node (lf 319523) (lf 6420169578360718196752) (lf 114362765885508) (lf 319523)) (node (lf 1908873) (lf 918836584336949306) (lf 1908873) (lf 1908873)) (node (lf 16175145169) (lf 127556167467068) (lf 16175145169) (lf 16175145169))) (node (node (lf 1006739467) (lf 1080943082922598416) (lf 801730901410463780) (lf 1006739467)) (node (lf 11142112669538808283150) (lf 85768349646872) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027432081) (lf 1135026961187078234) (lf 14027432081) (lf 14027432081)) (node (lf 68727732084845) (lf 129755190820972) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1224988445433233416) (lf 878301994572759086) (lf 91267250290726) (lf 1224988445433233416)) (node (lf 101167217918116) (lf 783712105122873372) (lf 101167217918116) (lf 101167217918116)) (node (lf 1925351) (lf 1044957718492545036) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 8707691939896383438856) (lf 3326217) (lf 3326217))) (node (node (lf 6107127819) (lf 918841539252813888) (lf 97864320057394) (lf 6107127819)) (node (lf 1126004372998013082) (lf 8855355985369596788782) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040943819) (lf 122606687060006) (lf 16040943819) (lf 16040943819)) (node (lf 3522871) (lf 936846588423585804) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3252619) (lf 4563894292) (lf 1335435)) (node (lf 30239724199943) (lf 783705508053106704) (lf 1044949476316086346) (lf 30239724199943)) (node (lf 129207314800843) (lf 7600977398250670227520) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867061) (lf 14966980676) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7453250302387237781643) (lf 102265520603160) (lf 90167738597412) (lf 7453250302387237781643)) (node (lf 1974447) (lf 918833285130780696) (lf 1974447) (lf 1974447)) (node (lf 1794139) (lf 105012487421960) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 738665108095533064) (lf 1007727) (lf 1007727))) (node (node (lf 3422724115) (lf 95668451344430) (lf 801734199945347114) (lf 3422724115)) (node (lf 100617327796375) (lf 7527109337371195686940) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693637) (lf 12818284564) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 114358336765960) (lf 3293461) (lf 3293461))) (node (node (lf 33537319477269) (lf 112163272966220) (lf 101162854875192) (lf 33537319477269)) (node (lf 532543) (lf 9297978767246163886132) (lf 532543) (lf 532543)) (node (lf 13429788191944845590604) (lf 105014769516586) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3547567) (lf 114358605021196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 1044946171204288532) (lf 11074084997)) (node (lf 7046750217) (lf 8855274904083629555728) (lf 7046750217) (lf 7046750217)) (node (lf 114912724082829) (lf 8855419045659984740416) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781943) (lf 122608834723910) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246859) (lf 131952334995480) (lf 8707908128071660404772) (lf 10537246859)) (node (lf 133602945179827) (lf 1135009369000722456) (lf 133602945179827) (lf 133602945179827)) (node (lf 2072781) (lf 122604673859592) (lf 2072781) (lf 2072781)) (node (lf 2023647) (lf 8560027915313891016712) (lf 2023647) (lf 2023647))) (node (node (lf 10182836931263069331474) (lf 1135006073083625524) (lf 1044928579018194986) (lf 10182836931263069331474)) (node (lf 8120639543) (lf 9298077833243826683932) (lf 8120639543) (lf 8120639543)) (node (lf 16040927463) (lf 14966226964) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 909804095509004300) (lf 3522847) (lf 3522847))) (node (node (lf 188431) (lf 13087211606) (lf 1062950674377621560) (lf 188431)) (node (lf 17248559289) (lf 9298077846437966217268) (lf 17248559289) (lf 17248559289)) (node (lf 7584210991) (lf 1004411580500721714) (lf 7584210991) (lf 7584210991)) (node (lf 3391821) (lf 114358605201420) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 7453232293481722200100) (lf 13355835527)) (node (lf 12550758539) (lf 79171280355344) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300559) (lf 1135019264605683788) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389615675) (lf 129757339058284) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301723143) (lf 918823944650850332) (lf 828753594928267302) (lf 5301723143)) (node (lf 64325524299827) (lf 113255469662232) (lf 64325524299827) (lf 64325524299827)) (node (lf 1585337444088922144) (lf 122604941901836) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050865) (lf 936842190108573704) (lf 17249050865) (lf 17249050865))) (node (node (lf 31337759301653) (lf 918841538850160698) (lf 8707691962986127622194) (lf 31337759301653)) (node (lf 12886417590) (lf 7084360467899201519662) (lf 12886417590) (lf 12886417590)) (node (lf 8121098345) (lf 122609506484260) (lf 8121098345) (lf 8121098345)) (node (lf 3326251) (lf 6789149493632830849036) (lf 3326251) (lf 3326251))) (node (node (lf 1318945) (lf 1135039058432458864) (lf 108859436351548) (lf 1318945)) (node (lf 56630687883271) (lf 8855301946572114755638) (lf 56630687883271) (lf 56630687883271)) (node (lf 1974385) (lf 1044940129259290680) (lf 1974385) (lf 1974385)) (node (lf 3440987) (lf 90165456699412) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3342701) (lf 114361155076116) (lf 286739)) (node (lf 1368227) (lf 7526974222785304559632) (lf 13959315524) (lf 1368227)) (node (lf 58829174317131) (lf 9298077849736501100602) (lf 58829174317131) (lf 58829174317131)) (node (lf 7852679251) (lf 129749620613180) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885804043) (lf 89619862323216) (lf 7453313358275015016484) (lf 2885804043)) (node (lf 91277957943849737030778894) (lf 810743593928343576) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 50033618214931) (lf 1135039055815180400) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329366077) (lf 6051162634893771505672) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 79724190736521) (lf 878307492130979886) (lf 114360350031910) (lf 79724190736521)) (node (lf 1499191) (lf 7527082315773431414812) (lf 1499191) (lf 1499191)) (node (lf 1990891) (lf 76973599350796) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 74772294107144) (lf 3293453) (lf 3293453))) (node (node (lf 12550643867) (lf 107215269314624) (lf 1062963873214988338) (lf 12550643867)) (node (lf 68723839311931) (lf 95663954772014) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772246187) (lf 1004413778718703654) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 801717707270930444) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3473785) (lf 127550328635412) (lf 1089541)) (node (lf 127005875364007) (lf 7527082309176361648144) (lf 8707908148962381332554) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 8855355995265201438784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13724918087124272316468) (lf 127556167467076) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 42333143932939) (lf 105557613084696) (lf 1044925280483311652) (lf 42333143932939)) (node (lf 1974417) (lf 864791188308672536) (lf 1974417) (lf 1974417)) (node (lf 12765696389844703002698) (lf 1004392885984198664) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 909375) (lf 74771354255368) (lf 909375) (lf 909375))) (node (node (lf 5570453523) (lf 1135014320159031342) (lf 936849888971784234) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 9297996768450533867548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778560549) (lf 6375899156) (lf 6778560549) (lf 6778560549)) (node (lf 3473689) (lf 1062924286098554888) (lf 3473689) (lf 3473689))) (node (node (lf 10478020867438799962132) (lf 112163273048140) (lf 1044936275599589432) (lf 10478020867438799962132)) (node (lf 1581247) (lf 8855274923874838855732) (lf 1581247) (lf 1581247)) (node (lf 15906726093) (lf 122606955675690) (lf 15906726093) (lf 15906726093)) (node (lf 3260741) (lf 891789696731480076) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006706695) (lf 107212047671312) (lf 127557308317716) (lf 1006706695)) (node (lf 7046897673) (lf 7600923328666862616592) (lf 7046897673) (lf 7046897673)) (node (lf 14027432077) (lf 105561170116672) (lf 14027432077) (lf 14027432077)) (node (lf 70926621122665) (lf 108859436556358) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537246853) (lf 138549404860440) (lf 765703200144965670) (lf 10537246853)) (node (lf 6863008549520194945170) (lf 981890277923356696) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138553096503452) (lf 122609506254856) (lf 138553096503452) (lf 138553096503452)) (node (lf 9445859000902036996286) (lf 6789149491433807593480) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237015) (lf 918841538581725238) (lf 936859784576581674) (lf 1237015)) (node (lf 66524816023605) (lf 85768350122012) (lf 66524816023605) (lf 66524816023605)) (node (lf 16040911047) (lf 1004396186398179364) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 76973598736396) (lf 3309861) (lf 3309861))) (node (node (lf 1319063) (lf 119859854639194) (lf 1062950674914705464) (lf 1319063)) (node (lf 581699) (lf 8855419039062914973748) (lf 581699) (lf 581699)) (node (lf 7449927727) (lf 105015306780722) (lf 7449927727) (lf 7449927727)) (node (lf 3490127) (lf 76973599244300) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 810737552788455440) (lf 747687705881919524) (lf 1122313)) (node (lf 1400973) (lf 8855419019271705673744) (lf 1400973) (lf 1400973)) (node (lf 8781650092566125297862) (lf 113256140816462) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255135803) (lf 127556167467090) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892722831) (lf 107212853395484) (lf 8707691956389057855526) (lf 13892722831)) (node (lf 33538930286629) (lf 131948912230424) (lf 33538930286629) (lf 33538930286629)) (node (lf 876647) (lf 860280996711710732) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 801715504489578504) (lf 3162371) (lf 3162371))) (node (node (lf 10330320810210796666888) (lf 981891933633462330) (lf 909824986230259762) (lf 10330320810210796666888)) (node (lf 33539064422427) (lf 9297969756748374245422) (lf 33539064422427) (lf 33539064422427)) (node (lf 131957033582820) (lf 1044957720103157796) (lf 131957033582820) (lf 131957033582820)) (node (lf 3457327) (lf 936839991353720844) (lf 3457327) (lf 3457327))) (node (node (lf 6509830173) (lf 783705503086870544) (lf 13959315516) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 8855355989767643299894) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13577380161132323242088) (lf 122607895478328) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3375457) (lf 91263491948564) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 97864319909908) (lf 1204357)) (node (lf 10773348927598900822020) (lf 9297861653864642740240) (lf 127550328815684) (lf 10773348927598900822020)) (node (lf 58829979607051) (lf 8855419042361449857082) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255332403) (lf 7785406524) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403029131) (lf 89620666875928) (lf 828752499174735908) (lf 10403029131)) (node (lf 11745419407) (lf 95663283355672) (lf 11745419407) (lf 11745419407)) (node (lf 12470512451469747699730) (lf 122607895044152) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 14020102025498824900668) (lf 6789032397843495747592) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 14026940557) (lf 107214061355054) (lf 91267250405414) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 9297969746852769595420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990819) (lf 105014500835348) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 909801896486141960) (lf 3440913) (lf 3440913))) (node (node (lf 12550627467) (lf 107215269396544) (lf 97864320172082) (lf 12550627467)) (node (lf 35738221977629) (lf 95665565466670) (lf 35738221977629) (lf 35738221977629)) (node (lf 68726792478797) (lf 1044940128051331110) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326269) (lf 7453313345080875483148) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 111055641018388) (lf 4630585349)) (node (lf 1035923583015338118) (lf 810727105817378832) (lf 129756331606098) (lf 1035923583015338118)) (node (lf 1679437) (lf 8855365002464456196160) (lf 1679437) (lf 1679437)) (node (lf 8121147507) (lf 129749620613188) (lf 8121147507) (lf 8121147507))) (node (node (lf 42333143932933) (lf 112163272884248) (lf 936859784173928484) (lf 42333143932933)) (node (lf 63225878470707) (lf 1080963973643681816) (lf 63225878470707) (lf 63225878470707)) (node (lf 14698504347) (lf 860285394489851912) (lf 14698504347) (lf 14698504347)) (node (lf 2105583) (lf 6125057697579801018376) (lf 2105583) (lf 2105583))) (node (node (lf 15944596496403) (lf 107214464008244) (lf 93463052255274) (lf 15944596496403)) (node (lf 35737953558581) (lf 864776896805077020) (lf 35737953558581) (lf 35737953558581)) (node (lf 129757943210148) (lf 122609103093780) (lf 129757943210148) (lf 129757943210148)) (node (lf 3473693) (lf 1062924286635638792) (lf 3473693) (lf 3473693))) (node (node (lf 87971467575436) (lf 113260637192270) (lf 936859785516105784) (lf 87971467575436)) (node (lf 1581121) (lf 8043645206227906461748) (lf 1581121) (lf 1581121)) (node (lf 16980484325) (lf 1062972119015325738) (lf 16980484325) (lf 16980484325)) (node (lf 3211591) (lf 1044912086343778316) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764852231) (lf 107214463729699) (lf 1062977062656868372) (lf 4764852231)) (node (lf 1333122668064702472) (lf 8855301925681393827856) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 1695823) (lf 1135012667536113728) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445950943288) (lf 1044957722653294666) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1171471) (lf 810737553593761820) (lf 8560054953404329705510) (lf 1171471)) (node (lf 8929061901273685835922) (lf 1135012667535654936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778327) (lf 1044957718224109576) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 8560036922513145774088) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838675991) (lf 100066497658934) (lf 1044949474168602666) (lf 5838675991)) (node (lf 4362543129) (lf 981870488727535644) (lf 4362543129) (lf 4362543129)) (node (lf 15503777959) (lf 122606552842276) (lf 15503777959) (lf 15503777959)) (node (lf 3424553) (lf 738667309266403340) (lf 3424553) (lf 3424553))) (node (node (lf 1269911) (lf 131952334995552) (lf 5503483964) (lf 1269911)) (node (lf 1663171) (lf 1080962874669400116) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 101161445654584) (lf 16175194343) (lf 16175194343)) (node (lf 3293523) (lf 747687700647411732) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1140924421) (lf 864780748316999696) (lf 7453250307880231714852) (lf 1140924421)) (node (lf 1941669) (lf 1134986279256850448) (lf 1941669) (lf 1941669)) (node (lf 8781650092016033906830) (lf 119853210615894) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980598971) (lf 129757338239058) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706439) (lf 1080953531236483100) (lf 114360349851686) (lf 13892706439)) (node (lf 64325255864357) (lf 131948912312344) (lf 64325255864357) (lf 64325255864357)) (node (lf 942187) (lf 122604942229516) (lf 942187) (lf 942187)) (node (lf 3260675) (lf 801715505965973512) (lf 3260675) (lf 3260675))) (node (node (lf 10330428900450345582600) (lf 1080971125435793466) (lf 1062947375842558002) (lf 10330428900450345582600)) (node (lf 94905178124558541550600218) (lf 9297996778346138517550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315742763) (lf 122606553301028) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 765688907030675468) (lf 3227955) (lf 3227955))) (node (node (lf 4362346513) (lf 864770297587499024) (lf 127550328815676) (lf 4362346513)) (node (lf 1712327) (lf 1080963974181027894) (lf 1712327) (lf 1712327)) (node (lf 1657395039200706664) (lf 122608834625596) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3490145) (lf 801734195516096532) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 114361557778452) (lf 1204359)) (node (lf 1368103) (lf 783705505771405328) (lf 129750157590596) (lf 1368103)) (node (lf 120410416455883) (lf 1135009369001033786) (lf 120410416455883) (lf 120410416455883)) (node (lf 137455464243378) (lf 111055641018431) (lf 137455464243378) (lf 137455464243378))) (node (node (lf 13624270987) (lf 95662008287256) (lf 114360215633956) (lf 13624270987)) (node (lf 131403384938639) (lf 95665565057048) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003799) (lf 127558314950719) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056891) (lf 936825697433911304) (lf 1056891) (lf 1056891))) (node (node (lf 7674566190327676371080) (lf 107214061436974) (lf 801734196724121642) (lf 7674566190327676371080)) (node (lf 135802102669491) (lf 8855256896282189807644) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852597349) (lf 105015306240020) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 1062924286098440200) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 107215269593152) (lf 101159633649720) (lf 1286173)) (node (lf 11658630518499585720348) (lf 6863008549512073887796) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 110016824881924623630630988) (lf 122606687518758) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3440961) (lf 8707691942095406694412) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 129749620391956) (lf 2483200005)) (node (lf 2617548809) (lf 819734305072136208) (lf 1062977062656868434) (lf 2617548809)) (node (lf 59928551661581) (lf 105559559422016) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896983) (lf 14966227012) (lf 7986896983) (lf 7986896983))) (node (node (lf 9887797112474236461066) (lf 119859854393368) (lf 1044949473765949476) (lf 9887797112474236461066)) (node (lf 92487031301390908245950482) (lf 918836583665713176) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2072795) (lf 74773166522376) (lf 2072795) (lf 2072795)) (node (lf 2056431) (lf 738665110243147784) (lf 2056431) (lf 2056431))) (node (node (lf 29139004497941) (lf 107214464090164) (lf 1062942977796046890) (lf 29139004497941)) (node (lf 4362543159) (lf 918820091662532636) (lf 4362543159) (lf 4362543159)) (node (lf 7047274567) (lf 127558314950676) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 801717702841499660) (lf 3408159) (lf 3408159))) (node (node (lf 778273) (lf 119859854393430) (lf 1044949475108126776) (lf 778273)) (node (lf 96718788228421268288241696) (lf 9298023803242437673012) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1957999) (lf 105015306321970) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 891789699818504204) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10134560903) (lf 119859854393379) (lf 6567788577942053109796) (lf 10134560903)) (node (lf 10994736874783047434250) (lf 8855355968876922372112) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12322920488879339945998) (lf 1080976068271849548) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13872528070710125199416) (lf 14966980690) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5301739535) (lf 837759151358033948) (lf 801731997700866086) (lf 5301739535)) (node (lf 31339638579221) (lf 112156629106712) (lf 31339638579221) (lf 31339638579221)) (node (lf 193522637217886) (lf 105012488208392) (lf 193522637217886) (lf 193522637217886)) (node (lf 8658034753) (lf 6789167505832317108232) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 1044928579823796266) (lf 12282159251)) (node (lf 106115288719541) (lf 1080949680529866780) (lf 106115288719541) (lf 106115288719541)) (node (lf 7584161895) (lf 1004411579561197604) (lf 7584161895) (lf 7584161895)) (node (lf 3162411) (lf 8560027917512914272268) (lf 3162411) (lf 3162411))) (node (node (lf 1237135) (lf 138549404860512) (lf 909835981346619452) (lf 1237135)) (node (lf 1459221259480481796) (lf 9297996782744185028662) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911055) (lf 114362028589112) (lf 16040911055) (lf 16040911055)) (node (lf 3490135) (lf 90164517175316) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9731907719) (lf 107212048089104) (lf 801730897652367396) (lf 9731907719)) (node (lf 1433647) (lf 810733698323546136) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 131949449314390) (lf 16174948559) (lf 16174948559)) (node (lf 16846250171) (lf 1062977070374420584) (lf 16846250171) (lf 16846250171))) (node (node (lf 9346855575561) (lf 1134996726765027356) (lf 909818389160558630) (lf 9346855575561)) (node (lf 64325524299797) (lf 1135039055815114776) (lf 64325524299797) (lf 64325524299797)) (node (lf 1925349) (lf 114358605307916) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 828737102253850632) (lf 3326211) (lf 3326211))) (node (node (lf 6107144219) (lf 1135014320964337722) (lf 114361155223602) (lf 6107144219)) (node (lf 138001260044443) (lf 8855301942174068244526) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040960235) (lf 1004400584578973734) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 765688910251900940) (lf 3359031) (lf 3359031))) (node (node (lf 12953329821) (lf 79171279847440) (lf 129750157590588) (lf 12953329821)) (node (lf 1630345) (lf 864793389479493690) (lf 1630345) (lf 1630345)) (node (lf 16175177961) (lf 13960208444) (lf 16175177961) (lf 16175177961)) (node (lf 3195235) (lf 909820588183601172) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 828760191729549332) (lf 286725)) (node (lf 352291) (lf 6641530507245635469328) (lf 1044946171204288580) (lf 352291)) (node (lf 127557309087880) (lf 918836585008037946) (lf 127557309087880) (lf 127557309087880)) (node (lf 17248952529) (lf 127558314950716) (lf 17248952529) (lf 17248952529))) (node (node (lf 1812045835) (lf 1080953530431176720) (lf 828752495416639524) (lf 1812045835)) (node (lf 11142328850567594852390) (lf 1080949679992307736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16174948497) (lf 131949449314400) (lf 16174948497) (lf 16174948497)) (node (lf 68727732019261) (lf 129750157590623) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1224996691971784716) (lf 837765199141748782) (lf 936857585284857894) (lf 1224996691971784716)) (node (lf 12349513906) (lf 6715425576528734748700) (lf 12349513906) (lf 12349513906)) (node (lf 1990887) (lf 1062954524816015372) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 828737106011947016) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 927847087293972544) (lf 891810588257730610) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 918829989548884014) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943787) (lf 105014501081126) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 801717704989229068) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3375481) (lf 108856349261844) (lf 1597579)) (node (lf 56628540203047) (lf 9297942718657935556624) (lf 1062963874825601098) (lf 56628540203047)) (node (lf 120410416439435) (lf 918839882871832640) (lf 120410416439435) (lf 120410416439435)) (node (lf 13724936103172250681444) (lf 12818464836) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1155085) (lf 107214866432024) (lf 909817289648930852) (lf 1155085)) (node (lf 16174669969) (lf 98962489376792) (lf 16174669969) (lf 16174669969)) (node (lf 67626072694859) (lf 74773166194696) (lf 67626072694859) (lf 67626072694859)) (node (lf 974959) (lf 801715503818244104) (lf 974959) (lf 974959))) (node (node (lf 5570207763) (lf 95665565229102) (lf 828755793951522858) (lf 5570207763)) (node (lf 135801968418983) (lf 837755299040804892) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315693605) (lf 6375833620) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 1044949471886901256) (lf 3326229) (lf 3326229))) (node (node (lf 33537319477261) (lf 981896882039767116) (lf 909828284765208632) (lf 33537319477261)) (node (lf 516155) (lf 7084387492795500675124) (lf 516155) (lf 516155)) (node (lf 13429788193594314358860) (lf 93464864260138) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3178821) (lf 1044912086343712780) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 1062960569982205972) (lf 11074117765)) (node (lf 3825508361) (lf 837748703581650960) (lf 3825508361) (lf 3825508361)) (node (lf 15906480331) (lf 981890279936835648) (lf 15906480331) (lf 15906480331)) (node (lf 135805928259766) (lf 1044943978019749958) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13758472331) (lf 131948912074776) (lf 1044925281288912932) (lf 13758472331)) (node (lf 102816485367955) (lf 918839882200645656) (lf 102816485367955) (lf 102816485367955)) (node (lf 1679517) (lf 1004411577682149384) (lf 1679517) (lf 1679517)) (node (lf 2023615) (lf 8707601867903835865096) (lf 2023615) (lf 2023615))) (node (node (lf 10182836929063844724740) (lf 1135014320561684532) (lf 1062942977796112426) (lf 10182836929063844724740)) (node (lf 66524279136281) (lf 927827291588378652) (lf 66524279136281) (lf 66524279136281)) (node (lf 16577798375) (lf 860278799299035172) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 114358604693516) (lf 3178789) (lf 3178789))) (node (node (lf 516119) (lf 138549404860502) (lf 101162855055416) (lf 516119)) (node (lf 1153027620231119008) (lf 927840485727911988) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449960527) (lf 105015306502194) (lf 7449960527) (lf 7449960527)) (node (lf 3359055) (lf 1044949472155336716) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 878287698908119056) (lf 936839992964333604) (lf 11208417415)) (node (lf 15772115115) (lf 1080943082923016208) (lf 15772115115) (lf 15772115115)) (node (lf 131405532717255) (lf 1080976068808933452) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332443) (lf 13960208500) (lf 8255332443) (lf 8255332443))) (node (node (lf 5301985295) (lf 927831143905607708) (lf 828753595465138214) (lf 5301985295)) (node (lf 29140480991253) (lf 113256140750872) (lf 29140480991253) (lf 29140480991253)) (node (lf 843877) (lf 860277698176778252) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 8560054936911655288840) (lf 17249050817) (lf 17249050817))) (node (node (lf 18143619751945) (lf 102265520832570) (lf 828760195756130354) (lf 18143619751945)) (node (lf 12886417588) (lf 810743596881182766) (lf 12886417588) (lf 12886417588)) (node (lf 13282196226605860044900) (lf 105014366978084) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 747674507984289804) (lf 3359023) (lf 3359023))) (node (node (lf 2214830105) (lf 1135039060579942512) (lf 1044946171204288572) (lf 2214830105)) (node (lf 12027736550504854511682) (lf 864791192066850870) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856946281) (lf 1044936275599810616) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490139) (lf 1044925280483049492) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211631) (lf 97862038208532) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 702640713149677584) (lf 127557308317764) (lf 1400995)) (node (lf 58829979623499) (lf 927843784262795322) (lf 58829979623499) (lf 58829979623499)) (node (lf 7852679219) (lf 129757338239036) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033287691) (lf 107212048367632) (lf 936849888569131044) (lf 5033287691)) (node (lf 11745452199) (lf 864786790262095896) (lf 11745452199) (lf 11745452199)) (node (lf 63228026183699) (lf 14965792788) (lf 63228026183699) (lf 63228026183699)) (node (lf 14020102025499227619436) (lf 6124949611188743929864) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 9731956873) (lf 918829992434565166) (lf 1044949473900167206) (lf 9731956873)) (node (lf 31339772796967) (lf 8043591149838238384156) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925315) (lf 122604942688268) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 1044909887320457224) (lf 3326221) (lf 3326221))) (node (node (lf 14698127515) (lf 981890282822516800) (lf 114361155616818) (lf 14698127515)) (node (lf 33539064504349) (lf 95665565384750) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224444023324234301610) (lf 122609506500646) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178813) (lf 828739301277106188) (lf 3178813) (lf 3178813)))) (node (node (node (lf 872488965) (lf 3506553) (lf 129749620326420) (lf 872488965)) (node (lf 127005875298439) (lf 810727103535677456) (lf 1044946172009840714) (lf 127005875298439)) (node (lf 8634004080183119200394) (lf 918839885153534016) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724936101522781798452) (lf 127550328922180) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15944059559941) (lf 107215269134360) (lf 1062939679261229092) (lf 15944059559941)) (node (lf 16174817425) (lf 918834384642424856) (lf 16174817425) (lf 16174817425)) (node (lf 12765696389844703002650) (lf 1004393985495842824) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 115457138689183988937637950) (lf 114358336258056) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013723795) (lf 837768497676632116) (lf 8560118005998136262698) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 7527136358968959959068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906709733) (lf 14965833748) (lf 15906709733) (lf 15906709733)) (node (lf 3490073) (lf 74774575988744) (lf 3490073) (lf 3490073))) (node (node (lf 10478020867438799962124) (lf 112163273244748) (lf 1062950674377506872) (lf 10478020867438799962124)) (node (lf 1564859) (lf 9297996781644673400884) (lf 1564859) (lf 1564859)) (node (lf 16175177957) (lf 1044940128319766570) (lf 16175177957) (lf 16175177957)) (node (lf 3293509) (lf 909804095509397516) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 13086515224) (lf 129756331606036) (lf 1543577607)) (node (lf 1333096278577676296) (lf 864770299064221712) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 130306155323533) (lf 1135012667535917120) (lf 130306155323533) (lf 130306155323533)) (node (lf 70926621122617) (lf 122608835002438) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13758472325) (lf 138551552344088) (lf 765703200681836582) (lf 13758472325)) (node (lf 8929061901273753084066) (lf 105559559241752) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1826911) (lf 74773166702600) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 747672308961034248) (lf 2105473) (lf 2105473))) (node (node (lf 1677910035) (lf 107214598225974) (lf 8560199070791429079082) (lf 1677910035)) (node (lf 3825639449) (lf 1080949679992782876) (lf 3825639449) (lf 3825639449)) (node (lf 16040911015) (lf 860285396368900132) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 6125057699778824273932) (lf 3326245) (lf 3326245))) (node (node (lf 1319055) (lf 1135026963804553306) (lf 108856349327420) (lf 1319055)) (node (lf 614467) (lf 1080962874132398132) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 122607492825138) (lf 7449731119) (lf 7449731119)) (node (lf 3539279) (lf 8707908114877520871436) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13745036271623) (lf 878300893047848976) (lf 6789167521225479897124) (lf 13745036271623)) (node (lf 1941675) (lf 981863891657768976) (lf 1941675) (lf 1941675)) (node (lf 8191291231262545068174) (lf 1080977167783559246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980599027) (lf 127550328922194) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222795) (lf 981891931620196380) (lf 91264028999718) (lf 11745222795)) (node (lf 33538930286613) (lf 8053768216) (lf 33538930286613) (lf 33538930286613)) (node (lf 942183) (lf 860285394758287372) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 801715505026449416) (lf 3187075) (lf 3187075))) (node (node (lf 10330428900450345598996) (lf 102265520914490) (lf 114361155158066) (lf 10330428900450345598996)) (node (lf 32439015923739) (lf 819750797746552878) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925227) (lf 1062954526426628132) (lf 1925227) (lf 1925227)) (node (lf 3506479) (lf 8560036924712169029644) (lf 3506479) (lf 3506479))) (node (node (lf 2214797329) (lf 810727101253746704) (lf 127557308317756) (lf 2214797329)) (node (lf 15503843527) (lf 918834387595395126) (lf 15503843527) (lf 15503843527)) (node (lf 1657386792662171752) (lf 12818350140) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3408225) (lf 91264028819476) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 101159096746004) (lf 1335429)) (node (lf 12148056197) (lf 6641611572038928285712) (lf 129749620506692) (lf 12148056197)) (node (lf 99740291233317385855918146) (lf 981886981401952314) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7718199347) (lf 14966227004) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 107212852920344) (lf 90164517371940) (lf 11476770955)) (node (lf 16040452263) (lf 981880382318559256) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668770955282) (lf 14965792828) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599021) (lf 630578718649188360) (lf 16980599021) (lf 16980599021))) (node (node (lf 10805715081) (lf 981880387217866798) (lf 8707908129171172032550) (lf 10805715081)) (node (lf 93696104730989123407757334) (lf 6863008536317934354460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929278100447367282850) (lf 122606686879764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 114358336651272) (lf 3457297) (lf 3457297))) (node (node (lf 14698111115) (lf 1080969474624847936) (lf 8707908135768241799218) (lf 14698111115)) (node (lf 68723839311925) (lf 1135002771931267118) (lf 68723839311925) (lf 68723839311925)) (node (lf 68727060930661) (lf 1062954526560845862) (lf 68727060930661) (lf 68727060930661)) (node (lf 3350935) (lf 936849886958518284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 13959200788) (lf 1409392645)) (node (lf 1035927981061849222) (lf 9297969740255699828752) (lf 1062977069367787624) (lf 1035927981061849222)) (node (lf 59928551710789) (lf 927847084408291392) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147495) (lf 129757338239044) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887580933094851559428) (lf 113262784528408) (lf 8560199067492894195748) (lf 9887580933094851559428)) (node (lf 63225878437907) (lf 100063611633688) (lf 63225878437907) (lf 63225878437907)) (node (lf 16846119067) (lf 860288693024784392) (lf 16846119067) (lf 16846119067)) (node (lf 2105567) (lf 6272631650169745866760) (lf 2105567) (lf 2105567))) (node (node (lf 29138736029715) (lf 981891933230809140) (lf 909820588183748650) (lf 29138736029715)) (node (lf 3825655861) (lf 8855301932278463594524) (lf 3825655861) (lf 3825655861)) (node (lf 1892455) (lf 14966980628) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 738667307118788620) (lf 3490077) (lf 3490077))) (node (node (lf 270363) (lf 113262784675918) (lf 8560199078488010473528) (lf 270363)) (node (lf 70922862567481) (lf 864790090944610356) (lf 70922862567481) (lf 70922862567481)) (node (lf 15906676941) (lf 105014769909802) (lf 15906676941) (lf 15906676941)) (node (lf 3260743) (lf 1062926485121695756) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764917767) (lf 107214597963811) (lf 127551134302228) (lf 4764917767)) (node (lf 1400875) (lf 864770301345923088) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 927853679867445324) (lf 61028197556295) (lf 61028197556295)) (node (lf 13872528070710259515448) (lf 1062960575552520266) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140973579) (lf 878300893853155356) (lf 8707628905994274553894) (lf 1140973579)) (node (lf 1482805) (lf 927853678659469336) (lf 1482805) (lf 1482805)) (node (lf 778319) (lf 1062954524547579912) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 8707610875103090622472) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838659603) (lf 1080963977066709046) (lf 1062963872678117418) (lf 5838659603)) (node (lf 8120705081) (lf 1080949679992864796) (lf 8120705081) (lf 8120705081)) (node (lf 9076870068535266164902) (lf 105014366863396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457321) (lf 7305649320498383061004) (lf 3457321) (lf 3457321))) (node (node (lf 1269903) (lf 131954482479200) (lf 127550328700988) (lf 1269903)) (node (lf 1459221259950268482) (lf 9298239976024551850036) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16175194319) (lf 122607895085112) (lf 16175194319) (lf 16175194319)) (node (lf 3342675) (lf 801730896981164052) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1677795333) (lf 878307490117713936) (lf 936842191987621924) (lf 1677795333)) (node (lf 1941645) (lf 1080943083460100112) (lf 1941645) (lf 1941645)) (node (lf 14027448525) (lf 131948912312406) (lf 14027448525) (lf 14027448525)) (node (lf 16846315739) (lf 7785406546) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892968591) (lf 89620667629596) (lf 1044926379994873894) (lf 13892968591)) (node (lf 64325255864341) (lf 8053850136) (lf 64325255864341) (lf 64325255864341)) (node (lf 876579) (lf 105012756250636) (lf 876579) (lf 876579)) (node (lf 3285391) (lf 8560090965708674318344) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 102265521111098) (lf 97864319991858) (lf 1269787)) (node (lf 102816351084699) (lf 7527136368864564609070) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449960523) (lf 860280998456541222) (lf 7449960523) (lf 7449960523)) (node (lf 3277107) (lf 7453250294686092181516) (lf 3277107) (lf 3277107))) (node (node (lf 6509830161) (lf 918813493921251344) (lf 129749620506684) (lf 6509830161)) (node (lf 15638077639) (lf 1135007169977974838) (lf 15638077639) (lf 15638077639)) (node (lf 16175194349) (lf 111057050353724) (lf 16175194349) (lf 16175194349)) (node (lf 3514795) (lf 828755793682972692) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 1044936275599491092) (lf 1335431)) (node (lf 3691372583) (lf 8043564121643404345360) (lf 936859786455629894) (lf 3691372583)) (node (lf 129206509478091) (lf 1080966173204283450) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727597867123) (lf 111063492804676) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476885643) (lf 107214061027352) (lf 90165456896036) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 1135002771930857496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672326) (lf 127556167467103) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1056887) (lf 8559919828922833928200) (lf 1056887) (lf 1056887))) (node (node (lf 1204243) (lf 1080959579020197934) (lf 7453286339975785627690) (lf 1204243)) (node (lf 101717107859607) (lf 819740902141902876) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258181) (lf 105015708942356) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 74774575874056) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 1135012670153392192) (lf 114361557811256) (lf 15944730714125)) (node (lf 11658900736126696767540) (lf 7084369478396991160372) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 13429788193594314408036) (lf 860288695306485802) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 828739305035202572) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 7785185300) (lf 4630683653)) (node (lf 7046750245) (lf 7084387473004291375120) (lf 127551134302290) (lf 7046750245)) (node (lf 1495254455082893380) (lf 105561170034752) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7986798647) (lf 1004413780866187334) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887797112474035109892) (lf 10939531288) (lf 1062963872275464228) (lf 9887797112474035109892)) (node (lf 92487031319405306755432466) (lf 102261024309272) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794205) (lf 122604673794056) (lf 1794205) (lf 1794205)) (node (lf 2056415) (lf 7453223270889304653832) (lf 2056415) (lf 2056415))) (node (node (lf 29138736029701) (lf 1080962874132037667) (lf 93466273480746) (lf 29138736029701)) (node (lf 35737953558553) (lf 918820092333621276) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047274535) (lf 129755190755348) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 828739301008375820) (lf 3440927) (lf 3440927))) (node (node (lf 221207) (lf 10939531350) (lf 1062963873617641528) (lf 221207)) (node (lf 11806492703664705601568) (lf 918833285802065972) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211051) (lf 97862910705714) (lf 7584211051) (lf 7584211051)) (node (lf 3195211) (lf 936859782563315724) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208302727) (lf 13087014947) (lf 6789149506826970382372) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 918813496874467344) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12322920488879339913230) (lf 981896875395989580) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2056315) (lf 127558315802728) (lf 2056315) (lf 2056315))) (node (node (lf 3154239499) (lf 878304192388087836) (lf 936846590168416294) (lf 3154239499)) (node (lf 64325255864371) (lf 1080976068271767576) (lf 64325255864371) (lf 64325255864371)) (node (lf 193520556818464) (lf 74774576095240) (lf 193520556818464) (lf 193520556818464)) (node (lf 8657969249) (lf 765686707470549000) (lf 8657969249) (lf 8657969249))) (node (node (lf 12282159239) (lf 864793393975787578) (lf 1062942978333311018) (lf 12282159239)) (node (lf 105565532897460) (lf 9298239962830412316700) (lf 105565532897460) (lf 105565532897460)) (node (lf 8121032807) (lf 909832139095752740) (lf 8121032807) (lf 8121032807)) (node (lf 3244331) (lf 8707601870102859120652) (lf 3244331) (lf 3244331))) (node (node (lf 1826967) (lf 138551552344160) (lf 114362497417276) (lf 1826967)) (node (lf 11953940561512599404548) (lf 7527136373262611120182) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911023) (lf 114361558097976) (lf 16040911023) (lf 16040911023)) (node (lf 3539287) (lf 891802890870751252) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9731907717) (lf 981891930814890000) (lf 801730898189238308) (lf 9731907717)) (node (lf 25841409253391) (lf 837755296490422296) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448465) (lf 1135039055815114838) (lf 14027448465) (lf 14027448465)) (node (lf 16846119099) (lf 127556167565416) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143082815497) (lf 1135014318951071772) (lf 114360349917222) (lf 18143082815497)) (node (lf 64324987297813) (lf 138546787581976) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990885) (lf 105012756365324) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 828737102790721544) (lf 3482023) (lf 3482023))) (node (node (lf 3959644179) (lf 918839882200645667) (lf 97862038356018) (lf 3959644179)) (node (lf 855786745484361882) (lf 864786794020339758) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16846266603) (lf 860288695038050342) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 6789203536828359393292) (lf 3424567) (lf 3424567))) (node (node (lf 12953329809) (lf 1080943082922508304) (lf 909835981346619460) (lf 12953329809)) (node (lf 1908945) (lf 8855301948771138011194) (lf 1908945) (lf 1908945)) (node (lf 17248952557) (lf 13959422012) (lf 17248952557) (lf 17248952557)) (node (lf 3260771) (lf 114360618139668) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 155659) (lf 3244397) (lf 97860561813524) (lf 155659)) (node (lf 417827) (lf 6862891436130552741904) (lf 1062960569982206020) (lf 417827)) (node (lf 1663051) (lf 8855355991966666555450) (lf 1663051) (lf 1663051)) (node (lf 9445818464107210014928) (lf 129749620351036) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2885787659) (lf 1080943082922860560) (lf 828752495953510436) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 85769960259608) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1080978823360118928) (lf 1135039055815114848) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 70926889558125) (lf 129757338304620) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1224996691971784712) (lf 878304193596047406) (lf 8707755006783841157158) (lf 1224996691971784712)) (node (lf 12148162724) (lf 6862999529118679597084) (lf 12148162724) (lf 12148162724)) (node (lf 1892547) (lf 1062972117002059788) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 74771354583048) (lf 3244301) (lf 3244301))) (node (node (lf 10537361555) (lf 927848738507571264) (lf 114361155338290) (lf 10537361555)) (node (lf 35738222026805) (lf 927837187193028654) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846250187) (lf 122606687125542) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 8560090967907697573900) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3424633) (lf 111055640952852) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 6862999522521609830416) (lf 114362766229578) (lf 88859811120685952352403462)) (node (lf 129206509461643) (lf 8043699256020504772672) (lf 129206509461643) (lf 129206509461643)) (node (lf 112434676557187077582389300) (lf 6376013892) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15944059559947) (lf 105557411520536) (lf 114360215699492) (lf 15944059559947)) (node (lf 1581201) (lf 1080962874132037656) (lf 1581201) (lf 1581201)) (node (lf 50033349713947) (lf 122604673466376) (lf 50033349713947) (lf 50033349713947)) (node (lf 974911) (lf 828737101985120264) (lf 974911) (lf 974911))) (node (node (lf 3422740499) (lf 107214061633582) (lf 828755794488393770) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 8855274910680699322396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852564549) (lf 14965768212) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 1062963870396416008) (lf 3375385) (lf 3375385))) (node (node (lf 33537050976269) (lf 112156629106723) (lf 114361557876792) (lf 33537050976269)) (node (lf 516151) (lf 7527109350565335220276) (lf 516151) (lf 516151)) (node (lf 16175177963) (lf 909820588183773226) (lf 16175177963) (lf 16175177963)) (node (lf 3195205) (lf 1062926485121630220) (lf 3195205) (lf 3195205)))) (node (node (node (lf 90169349832837) (lf 3506559) (lf 111058459639828) (lf 90169349832837)) (node (lf 7046897701) (lf 9297996761853464100880) (lf 7046897701) (lf 7046897701)) (node (lf 13758980237) (lf 9298140903429819285568) (lf 13758980237) (lf 13758980237)) (node (lf 66528440393833) (lf 1044957722384859206) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537279629) (lf 131954482479128) (lf 1062939679798427684) (lf 10537279629)) (node (lf 133603213615283) (lf 927847081589604376) (lf 133603213615283) (lf 133603213615283)) (node (lf 2072733) (lf 1004413776705437704) (lf 2072733) (lf 2072733)) (node (lf 1958111) (lf 738665113464373256) (lf 1958111) (lf 1958111))) (node (node (lf 10182836931262867980292) (lf 864791194952532022) (lf 93466273546282) (lf 10182836931262867980292)) (node (lf 4362543157) (lf 927827293198991388) (lf 4362543157) (lf 4362543157)) (node (lf 15638257863) (lf 1004393987374891044) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 1044912086343385100) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614215221262) (lf 138551552344150) (lf 8707908139066776682552) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 98962489655348) (lf 1597507) (lf 1597507)) (node (lf 7449960495) (lf 122607492546610) (lf 7449960495) (lf 7449960495)) (node (lf 3408207) (lf 1062963870664851468) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13356032135) (lf 783715955024183312) (lf 8560036937906308562980) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 79172890968080) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 9298239989218691383372) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332411) (lf 13959594079) (lf 8255332411) (lf 8255332411))) (node (node (lf 9731956875) (lf 927848736091652124) (lf 936849888703348774) (lf 9731956875)) (node (lf 64324987412517) (lf 113257751363608) (lf 64324987412517) (lf 64324987412517)) (node (lf 876645) (lf 1004392886252634124) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 8707628889501600137224) (lf 17248952513) (lf 17248952513))) (node (node (lf 31337759285257) (lf 107214866661434) (lf 97861098766386) (lf 31337759285257)) (node (lf 1531963) (lf 8855247898978539700270) (lf 1531963) (lf 1531963)) (node (lf 16175145191) (lf 122606553022500) (lf 16175145191) (lf 16175145191)) (node (lf 3408175) (lf 747674508521160716) (lf 3408175) (lf 3408175))) (node (node (lf 2214830097) (lf 138551552344184) (lf 1062960569982206012) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 9298023804341949300790) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 70926084186217) (lf 1044957721445335096) (lf 70926084186217) (lf 70926084186217)) (node (lf 3539291) (lf 90167738400788) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1044932977064558612) (lf 1106053)) (node (lf 1466531) (lf 8855139796094808195088) (lf 129756331606084) (lf 1466531)) (node (lf 50033081278475) (lf 102261024538682) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986896979) (lf 7785144380) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033517067) (lf 1134996725959720976) (lf 8560118002699601379364) (lf 5033517067)) (node (lf 11745452175) (lf 918829986595848216) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668972421186) (lf 122606552866852) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 14020102025499227619388) (lf 6272523563778688778248) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14026940559) (lf 918841538044854318) (lf 1062963872409681958) (lf 14026940559)) (node (lf 93694038668630720082395158) (lf 810733701276532764) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1925283) (lf 105014366601236) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 1062924286098374664) (lf 3375377) (lf 3375377))) (node (node (lf 12550627475) (lf 981891934036115520) (lf 1044932977064820786) (lf 12550627475)) (node (lf 68723570860085) (lf 981880384332185646) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941613) (lf 105014501195814) (lf 1941613) (lf 1941613)) (node (lf 3277117) (lf 828739301813977100) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 7785119764) (lf 1409359877)) (node (lf 819750800901554310) (lf 810727104206766096) (lf 1062960570519355466) (lf 819750800901554310)) (node (lf 8634058123378647646346) (lf 9298077853035035983936) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13724936103172250566708) (lf 127558314950724) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 42332338626565) (lf 112155286593560) (lf 90167738662948) (lf 42332338626565)) (node (lf 131954281660560) (lf 100061329932312) (lf 131954281660560) (lf 131954281660560)) (node (lf 12765696389844702937114) (lf 860280996443275272) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105595) (lf 1062924286098046984) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 878304193998700596) (lf 8707691958588081111082) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 7600923335263932383260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638241445) (lf 122608834625556) (lf 15638241445) (lf 15638241445)) (node (lf 3375389) (lf 8707908112678497615880) (lf 3375389) (lf 3375389))) (node (node (lf 10537361549) (lf 1135019267223158860) (lf 101162854940728) (lf 10537361549)) (node (lf 1564855) (lf 7527136372163099492404) (lf 1564855) (lf 1564855)) (node (lf 16980517101) (lf 1044957720505810986) (lf 16980517101) (lf 16980517101)) (node (lf 3342661) (lf 114358605086732) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 107212852977692) (lf 13959594004) (lf 2617319431)) (node (lf 1333122668064718884) (lf 8043645186436697161744) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 15906480269) (lf 1080969471739166784) (lf 15906480269) (lf 15906480269)) (node (lf 66528306077753) (lf 122609506795594) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13758603405) (lf 783715955829489692) (lf 7453250308979743342630) (lf 13758603405)) (node (lf 8929043885775664726162) (lf 1080969471201902616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 794719) (lf 122604673974280) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 747672309497905160) (lf 8658067577) (lf 8658067577))) (node (node (lf 1677910023) (lf 981884785264377910) (lf 8707773023381373927466) (lf 1677910023)) (node (lf 8120639541) (lf 85769960734748) (lf 8120639541) (lf 8120639541)) (node (lf 16577781959) (lf 860288694903832612) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 6789140486433576091660) (lf 3162407) (lf 3162407))) (node (node (lf 1564833) (lf 1135026965952036954) (lf 111055641018428) (lf 1564833)) (node (lf 680003) (lf 98964100350004) (lf 680003) (lf 680003)) (node (lf 110620845065368920025317422) (lf 105015708975160) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3162451) (lf 1044912087149379596) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1140924423) (lf 819744752043212816) (lf 765702100633337892) (lf 1140924423)) (node (lf 11476967565) (lf 1080943082923098128) (lf 11476967565) (lf 11476967565)) (node (lf 8781650092566125297806) (lf 113257751511118) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980599019) (lf 127558314950738) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706443) (lf 89620667432988) (lf 891803990382575654) (lf 13892706443)) (node (lf 64325524332597) (lf 119853210615832) (lf 64325524332597) (lf 64325524332597)) (node (lf 843843) (lf 860288693293219852) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 7453286321284087955464) (lf 3195139) (lf 3195139))) (node (node (lf 10330428896601853558792) (lf 107214866743354) (lf 97862038290482) (lf 10330428896601853558792)) (node (lf 94905178124558541550665770) (lf 7527109347266800336942) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7449976939) (lf 105014367256612) (lf 7449976939) (lf 7449976939)) (node (lf 3522863) (lf 8707610877302113878028) (lf 3522863) (lf 3522863))) (node (node (lf 4362346521) (lf 819734300642705424) (lf 129756331606076) (lf 4362346521)) (node (lf 13893165191) (lf 9298077847537477845046) (lf 13893165191) (lf 13893165191)) (node (lf 1657395039200723052) (lf 6375899196) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440993) (lf 114360349671444) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 101159633616916) (lf 1597573)) (node (lf 15369412773) (lf 7527055287578597376016) (lf 1062977062656868420) (lf 15369412773)) (node (lf 99740291179273090748661770) (lf 1080966172667281466) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880243) (lf 108858027065412) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 95660598911000) (lf 891802890870947876) (lf 13624254603)) (node (lf 96218744414351) (lf 95663954444312) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426781003847) (lf 122608834625599) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249050861) (lf 630578719186059272) (lf 17249050861) (lf 17249050861))) (node (node (lf 14026940553) (lf 981891932828155950) (lf 1044926380800540710) (lf 14026940553)) (node (lf 101717107957927) (lf 7527091322972686172188) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876069) (lf 105014769303572) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 74772294172680) (lf 3490065) (lf 3490065))) (node (node (lf 14698373275) (lf 1080971125838446656) (lf 1044932977870307378) (lf 14698373275)) (node (lf 68723839311901) (lf 1080959576134516782) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129722662989) (lf 1062972118746890278) (lf 62129722662989) (lf 62129722662989)) (node (lf 3375425) (lf 828739302753501196) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 5503483924) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 7527091316375616405520) (lf 127557308416104) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 9298086860234290741312) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 12818743364) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000833945388945089052676) (lf 10939449368) (lf 8707773020082839044132) (lf 81000833945388945089052676)) (node (lf 92484965266054652776169490) (lf 1135007169977434136) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1126021967331803290) (lf 1004403881100640264) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105535) (lf 6789140484234552836104) (lf 2105535) (lf 2105535))) (node (node (lf 29139004465171) (lf 98962489376803) (lf 114360618287146) (lf 29139004465171)) (node (lf 31339772813337) (lf 864776898415689756) (lf 31339772813337) (lf 31339772813337)) (node (lf 7449944167) (lf 6376013844) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 747674506507747340) (lf 3522845) (lf 3522845))) (node (node (lf 270359) (lf 113262784872526) (lf 8707773031077955321912) (lf 270359)) (node (lf 11806208975238779568160) (lf 8855301945472603127860) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16980484301) (lf 122606955954218) (lf 16980484301) (lf 16980484301)) (node (lf 3293511) (lf 76973599129612) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 112163272884259) (lf 129750157590548) (lf 4765048839)) (node (lf 32438747488267) (lf 9298023783451228373008) (lf 32438747488267) (lf 32438747488267)) (node (lf 43435743043599) (lf 8855365009061525962828) (lf 43435743043599) (lf 43435743043599)) (node (lf 13872496543863466164280) (lf 122609103437898) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1140973575) (lf 819744752848519196) (lf 765703203903062054) (lf 1140973575)) (node (lf 33538930286643) (lf 112155958018072) (lf 33538930286643) (lf 33538930286643)) (node (lf 1827035) (lf 1062972116733624328) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 747672312719130632) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838659591) (lf 107214598504502) (lf 114360618745898) (lf 5838659591)) (node (lf 66524816023577) (lf 85769960816668) (lf 66524816023577) (lf 66524816023577)) (node (lf 1908841) (lf 90166329376804) (lf 1908841) (lf 1908841)) (node (lf 3506473) (lf 7453223273088327909388) (lf 3506473) (lf 3506473))) (node (node (lf 1564827) (lf 10939727968) (lf 129749620391996) (lf 1564827)) (node (lf 1459208065340948484) (lf 7084387493895012302902) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040943823) (lf 1004411580903374904) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 828752495148040212) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1677860873) (lf 918841536031588368) (lf 8560054952304818077732) (lf 1677860873)) (node (lf 15906152589) (lf 1134986279257047056) (lf 15906152589) (lf 15906152589)) (node (lf 132505178595533) (lf 8053850198) (lf 132505178595533) (lf 132505178595533)) (node (lf 16846315707) (lf 14966227026) (lf 16846315707) (lf 16846315707))) (node (node (lf 7600842263877932630150) (lf 107212853674012) (lf 1062940778772791334) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 138546787385368) (lf 33538661720085) (lf 33538661720085)) (node (lf 106994141370981130044981282) (lf 122604942295052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 8707664918298619166728) (lf 3293443) (lf 3293443))) (node (node (lf 1946378259) (lf 107214866939962) (lf 891810587452407858) (lf 1946378259)) (node (lf 138001260109995) (lf 7600923345159537033262) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449960491) (lf 860285396503117862) (lf 7449960491) (lf 7449960491)) (node (lf 3309875) (lf 936842190377009164) (lf 3309875) (lf 3309875))) (node (node (lf 6510092321) (lf 79170608758800) (lf 1062977062656868412) (lf 6510092321)) (node (lf 14027382921) (lf 7527136375461634375738) (lf 14027382921) (lf 14027382921)) (node (lf 16175194345) (lf 122609103093820) (lf 16175194345) (lf 16175194345)) (node (lf 3539297) (lf 93462515236884) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 1062950674377408532) (lf 1597575)) (node (lf 3154436103) (lf 783705506442493968) (lf 8707908146763358076998) (lf 3154436103)) (node (lf 113813212455051) (lf 9298239979323086733370) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727329415221) (lf 122609103093828) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13624369291) (lf 107214463729688) (lf 1044925280483246116) (lf 13624369291)) (node (lf 1581231) (lf 819754091852234776) (lf 1581231) (lf 1581231)) (node (lf 12618104422856248672278) (lf 860264503768612872) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1056879) (lf 8707493781512778776584) (lf 1056879) (lf 1056879))) (node (node (lf 1543675923) (lf 1080971124630487086) (lf 936846590436851754) (lf 1543675923)) (node (lf 135802102669479) (lf 9297978754052024352796) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047258149) (lf 122607894986772) (lf 7047258149) (lf 7047258149)) (node (lf 3227925) (lf 8560199052099731406856) (lf 3227925) (lf 3227925))) (node (node (lf 33537051025429) (lf 1135014321366990912) (lf 1044936275599523896) (lf 33537051025429)) (node (lf 11658900736126696718364) (lf 819754094670823476) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 13429734148749317144652) (lf 105014769451050) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3506497) (lf 76970377838604) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 108859436351508) (lf 4630814725)) (node (lf 3825524745) (lf 7527109330774125920272) (lf 129750157590610) (lf 3825524745)) (node (lf 1495254455082893324) (lf 1135012667535835200) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7986667575) (lf 122609506762822) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887797112474236461060) (lf 13087014936) (lf 114360216092708) (lf 9887797112474236461060)) (node (lf 102816619602099) (lf 1080966172666970136) (lf 102816619602099) (lf 102816619602099)) (node (lf 16980336845) (lf 105012487815176) (lf 16980336845) (lf 16980336845)) (node (lf 2056383) (lf 936838891573641224) (lf 2056383) (lf 2056383))) (node (node (lf 83417800140907063963435012) (lf 1080962877555081268) (lf 909820588183814186) (lf 83417800140907063963435012)) (node (lf 66524816023607) (lf 8855355975473992138780) (lf 66524816023607) (lf 66524816023607)) (node (lf 7986798663) (lf 129757338238996) (lf 7986798663) (lf 7986798663)) (node (lf 3473695) (lf 76969840640012) (lf 3473695) (lf 3473695))) (node (node (lf 221199) (lf 13087014998) (lf 114361558270008) (lf 221199)) (node (lf 11806492703664705568800) (lf 918833286473154612) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211047) (lf 105015306387506) (lf 7584211047) (lf 7584211047)) (node (lf 3293515) (lf 8560199054298754662412) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 89619861536784) (lf 747687702123823140) (lf 13355786375)) (node (lf 12550791339) (lf 9298077826646756917264) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300615) (lf 1080976068271931468) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389615731) (lf 129756331606079) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301723147) (lf 864780749122306076) (lf 8707664934791293583398) (lf 5301723147)) (node (lf 33538661834789) (lf 112158239719448) (lf 33538661834789) (lf 33538661834789)) (node (lf 1585337444088922144) (lf 122604674252808) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657969217) (lf 765686708007419912) (lf 8657969217) (lf 8657969217))) (node (node (lf 100065692762246) (lf 878307492936286266) (lf 828760191998033970) (lf 100065692762246)) (node (lf 105565532897460) (lf 1134992876326813724) (lf 105565532897460) (lf 105565532897460)) (node (lf 7584161893) (lf 1004413778584485924) (lf 7584161893) (lf 7584161893)) (node (lf 3260715) (lf 6272640659568023879692) (lf 3260715) (lf 3260715))) (node (node (lf 1564815) (lf 131952335061104) (lf 1044943972181000252) (lf 1564815)) (node (lf 1630279) (lf 864791189785149494) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 122609506648120) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 909817289648668692) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79174032212100) (lf 89619862126608) (lf 936846590034198564) (lf 79174032212100)) (node (lf 61026049810471) (lf 864776894657298456) (lf 61026049810471) (lf 61026049810471)) (node (lf 132505178595473) (lf 1080983764853325914) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298289549712696230074) (lf 127551134302303) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10035172900632860393480) (lf 810743601377476654) (lf 1044926379994939430) (lf 10035172900632860393480)) (node (lf 101716973740197) (lf 6641611578635998052380) (lf 101716973740197) (lf 101716973740197)) (node (lf 1876163) (lf 122604942409740) (lf 1876163) (lf 1876163)) (node (lf 3383707) (lf 936849886690082824) (lf 3383707) (lf 3383707))) (node (node (lf 6107127827) (lf 918839888039215168) (lf 1044932977064706098) (lf 6107127827)) (node (lf 1126004372998078634) (lf 9298023799943902789678) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906726091) (lf 1004403883113906214) (lf 15906726091) (lf 15906726091)) (node (lf 3473719) (lf 801717703512834060) (lf 3473719) (lf 3473719))) (node (node (lf 105563922071696) (lf 79172890460176) (lf 1062958370958917700) (lf 105563922071696)) (node (lf 1712265) (lf 864793391090106426) (lf 1712265) (lf 1712265)) (node (lf 16175177937) (lf 6376013884) (lf 16175177937) (lf 16175177937)) (node (lf 3309923) (lf 1044928579017981972) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p31661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4c215442987a610a2236c4d908d911ae26c846a88e313642384329875e0ca2196c3af06590cbe1d7832e870b0eb41c2437f875a0dfa1bec3ad06f908d610582348463082c1184237841608da165c20f05950b3e10782ce845f082c1174327875e0c9a195c3af06550b4e10782d2859b083c16642d1841e0b42133c20d04cd0fc61e883f0885b0f4c216442f87a610ba25bc4d7096d492e1e9924aa68b0f449a2536382460aec9748146a6c31fbc394c8290e5108ce2a982328e771cec0e3535f807a0f6a9aec03d024a4d6e0a39359a5f20f6a9abc125263d1d4e41487528fb71e043fa87da8efb20a43be535584be0df29a9c18b03654d461178231001e13e410c534f8c564d361ed934b8f5a20829a4c123263d1d469688750a68f1c8c410429b8d960a6c0f0534580ce154c1f85343841e19cc33682d281db03c4076802887b70f241ed44df899e1b8426f534183d20e2499fc1790355039e0ca80e703c11cde3d18736a67b07dc99445d38ce60dfa271c4cf09c517462e985d10a294cee3f788279052209a555c35906860d54555533986b20d5445653378a9215aa99ac43508763f02999c7710f494c7e1e4803d028a4be41ed4be597ca4c7a998c189018606ca997c6e30b5e1a62996c8c900ee2232995c99b06a62322994c4cf0dc2137c9598338a64f0f4c2c58514a64b2bd403b8a7087030eb41c053238086017403f53218ae6021c27b825b10021d8e3ca876297cb0d4c1a08be4a63f2ad419d8ad0a63b005c00f807ea637006c03f53198aa2153436542bb840e0aea98bc67307014c566168b41071230221e2c6e507891eee105854904611d963dd8764a62703641444383875a0e0a988c3ad0ce60e0a987c6cf0c461a3a986cba126114c2e2ee85d90a294c26102808704b94c1e28e83da9743496c382433386664c1c9848b9d06ae2e82984c33d068a2ee2983c33315522a7c19f8aa0a60b1b443475259879a15e492c9300a60700e41ee5301840a023c12e43dd8a460f723d6c7e90f594bfe092803b05fa49dc93681448e471fa439152fd8c0217dc36552fb86b218aa97cc7af0e4b1e5439252f78a06141433f46fd8aa61bf297ac5c30752036414352f38bde4bc641b883910254bbe36a83ba89c3133c36e84e0a5db09c47cf529b8a424a6a975d25b0e894ba63b8871aa5cf0f4426c83f0a5cb023c12d477190621dc2971d2e3048a08fc83052e3a1ca08ec84352e1a5c214a4292921aa5c342b429090aea5bf4b7c907852724714b7e290852324210c4e1d3831287b300cc1ec80790e021e9a96ec033005a3eba957c3a3255d4b6e01983d8a23f0814103911e8467082c033829504654b6618b86fca5af025c21552d5831a062421552d38f2e4b46420876483bf073c0ef811aa59f133c27081a9259b1fb4398c8390e614b2e337866d0a294b262c185e0a57f082c1195225812e10b237ec20b0df93ef67de920f257e480a7decfbd086e10d47e34fbda44a10ec7de52c78b0e10b421480230cea1452962c23b21794b0e1d583c4a58305ec25752bf887210d47d752bd8b8617c295dc5c3043a0a22237c4d901ea11ba95cc097085d4ade78a8f2708763a6a95ac4cf03ee4abc27092b38f3e1fce3fa87f2a5630e9c19d92af83ee0efa956c66b030a0dc2955d0fd0476429a954c3ad0cf61744365529989ee4a642d152a785d2048c0a352a586a60d045ee52a38a82015c1f552a1813a1424283850304ce063c014470190661c0294fc8070e8d4a763eb88410e4d0f561e483d4a5371a2c2d15299900a20c43fc5297840200dc10952958ae2167a949c20125230be4109528f87920f72946c5730b3d4a2e34584e6a5130f64943c5a3250b1ea4403c823100d4a0e17c927f8d1618b23add27f0eb54a06402859e8deb1bd440f862ca4ff20c43d2527d8a4e00f41ee527b8c3219f41685279824a051a93bc52905fa084a93ac1eb24e7071c26f873910821faa938c3cf0c16049424a526f828e49b63a48721901e1c82935c1530c6e49a60b8865924cf1cb43fa882c8ef70e9c0a88639062a169632c877b108220922d0c3d324cd139e2d284e70b41499e2c580a1085949561389254a4cb19ec1bf446f8bbe11ba931c4d90bbe11ca930c4d908dd1ede3f487b6a4bf1ab42f8883f0f77210440847b190621eea376c6ed0f6149762b9857120e5496e418875a8f7b1ecc3de47d18dea1f42401c53b07d11bc637888028eeb1bd43ba47b38de21eca92cc4170df31be43b052578f7620c4402525584e63ed23dfc6d10be11be637c87be8e9f20c43a752538ee61d76411875ca4a30424927c7f10e2b205c38a524d82ba056c01446ff81b2041a37ec06704690ef63c2884110690ce61d183bc866f170c36e84d101b207d427087eb0fe21bfc37e87df0e2a20542578105087217ba199c333066e0d4419c8aaa866f0ccc5f2833715a10cce1a5833306922ad2925c189031a10ba8dbd24b236e10ec8d2524b887210dc8d642d987a60b648f390798876473a16cc439086e475a16bc2d72496493485182d922e90b5e83c82ef05ae0bac841524d85ba0bcc83d524ba49241e692582e305f241e2925d09305be4592924d08522be0b9c8d1524786920d2c46443d787920f5a922d245248e00b40188f34a48f491475180371d114916017803500763a2a921c1f70775) (ReplayFast.packedGroup 6 0x1c343d741778dee1d8209bc13702ed50de37887a6a7ff0eb49ff5435a60e01faa19d36b09c550c6072825527f950be3cd83bea85b0fbc236542ba1ee08ec8504aa9a5a20a12519ca33054e2aa2a14c7d90fdd509e1f78470979f3c9475f823d1da12ee6271924f27dd28ce5198aa997722f3c3708aa8a84b1f843f64a3385520a7c519542383da508603b8106a83f0ce4a0ec1ad0e6a1e7aa0dc0db0209506636e9404a7ab4f541ed54178fae1fac271541584be4c42a09c14f029a0aec3ba86f2a7cb05e49f25411830e062401453e587224f92a07c7150e7d50363f087c6a817062c9884337830a19ac19b4bd38b462da6386880a94672da45e78bd30dba501c51954098dba501e0fa9405a7d64d9a9e0c6d507164f02a01c4092803173422d53ff8cee0e0430bc6170d954ff62e68286a7f7492c23953f9807202f29fbc67b07054fd6375874504254b9606c85c325c94fce0bc838903594ec61cb93b0a7e31c549f7463d872218f29f7c0d902092aa65f2835315514fb6360829ca7d71fc440a87150fd64b4406c85c327d34af44208243020d4f9e1cb9328a7cb198c1b953e38daa4f8619c93df8d224f7640f8798a7b74dfc2f7536189c64d840b853bf8dbe4efa9ecc7290e254f5e1588370a7ab1d343d753d3a5a21c3a9e8c66b081212ba9e7c3bb270a05c29e6d24d06594f2e072845ca7930ac4194532983d24ca29e3c67d096d05de0bb81aaa78b16b428a53c382b2128231ec66302f20e9436981eb099e1fac3f687850e62207c1b98371035606b4348868f2512021c2b9860d024602c42cf880524b61dc43fc825b057618f42e587fca7830ce49ce8104a77f4e849c685ee8e771cc439d53bd8d224eee39b883ca773061425753b780ba4afa9dac549257d4ece0a98170a7631b5419c53af8b82116a9d6c1d502354eae33084aea753092479353a781b6170408382490be14e969b2929f0b4517ce20f80a28bdb17cc34f85eca74707ac27153a183d24e7e36f8338a73b1c5c3cf539b8dc20ce29ccc04304314e5e9c38106a72b1c540835393902a17c29c8c1ad271f4b34271538d8f42206a9c5c6eb0f494e260219320a70f1c543f884e2a70b1cb43cf538381a6041a9c0c5c10be14dfe271937d8fe620629bdc5cd05114de63928742a6ef041c38c85f0a6eb1f443d553738cc212b29b8c437214d4dbe0a3800701794db6271869126d7207c3f65369a6ce4d569278106a6731eb43a0532b8ec61d0a990c52f04314c4e37d87eaa60f016402d81e0a6071bdc3a052ff8a5a15aa928d25126cd4bbe0e38800a5cb04142f787198e32206a96dc5d508e14b3e00c807ea58f149c9a752c18a5a4cda95ac5d50c0d4ac63308828a54f036c08352938da6138a944c68f0a421a4214dc3b105354a0e1029320a4eb133c93a527787924a2292cc1eb259d0f661e483d8a48714a49414be587464ad23bdc3450ef52aae1d6935481cf135c073484988764c0a423c033260d2116047925890874ce4995484187524c4a41fcaab17c920e61d192ee906f080497f43dd87920f72419c3c925b520c62bc92e49053134496048038796200a411c03b24ed205e29492928feb1b8495847e987a64b1a3f2c03d254d0ade10382b6877f0e8c1df428787520a1a12ec20504b9096e102825a8dff07cc37f43e587960f921f5c3cb07d50c561d38314844f080c113428987520a22141c3a90505105e1e6841686230e9c188430f874e0c3a1b7c3a506dd0a2e1d4828a850b0ea41424259840a0962109c20104250af610382bc8573081c15c47a38746490a1ddc3a307750ee61d183b8876f0e8c1db4493879e124a1f3c3cb07cd0fa61e583e8891f0f3c2474491879e1242257c4d1095d116e26a845a89571344255473d8f461cf23d0c7a30f411e0e3d187828edf1e8c3b747598f461d6238cc7a30e31071e3fa81c68e6b1fd439a47cb8fea1f2a3cac7f50fc91c5e3fa87168e5b1fd4396400d8f2a00323c9c7950f251d363ca874c8e1b1e5438647038f2a1c0a3bcc7950ef11bde3f486f68e171fa438547d38fd21f4a40ac81710291f2640b87c88ed7205c3b54755902e1d523ecc8290fb1207e41c88368fc320e43f047c390721f0a3c3c8390f0d1ff642087fc8df7210437d47df90821f7a3ebc8410fad1f1642087c48f0b21043c2480f901e207a3c7c80f0f1d1c1e41187068b9f20cc2e747f990621fe2375c8310dd51f3e41887ce8d5b2124356480d90861ab2400c8470d591ffe42286ac8ffb20fc35645cf901a173a27bc7fd09ed1fee3fd84f68ff31fe427b4743900213da3a0c7ff09ed071e3a081c68e7f1cfc0e3473d8e86071a39cc73d038d1bee39c81c6801b1bec00646f78dee0032379c6f300191bbe377800c8dd71bac0065291840214849484371874a0dc21b9c3a506e512b626884ac893b134c24e449f89a6127a250c4d30941117626a845c88330f3420c4415879a105224ac3cf0929136e26784da89bb133c26e44df83ee137a2e9c3ad0ba50f161d583c4a64f08349935317875a4c5a96cc55325b14d9e0fa84e0a55f1b8495753018af24c0296ac3d325a94b5e1e992d6a5730f4c95c527d879249f29b2c525252d49ee107927aa55b0e94956522587a64892951c3cb254549961d69264853b0ec414e421984120862239c4d908e510c61e984308857)) (q (ReplayFast.packedGroup 6 0x99ca6882711b62178c15780f929c2533c64f824b29d5538628e928f0f5e1c346758d9f017e069c68b4db1906e0ec41d7822f04e60eb411885030032099c28e8d1308664a3c3d4880729c236c46cf84e70d1636d2a70c3b1106e0ebc1188535293e14746898433251e1e9c378856504e209cca6987a524b653ac12594e119aa327ca5c8cb8a9d720dc138827329a6344c219928f0f4a496ca758ce11a7a348ca5c8d1aa9d7081441b83b1075e08bc02494d31a2610cc94787af0e1a0f24a758123001a021c67794ed875e0eac1b154eb99da36ec0d394ba9b270da46d14d13906e344c6c94ca9807e00cc65454e78a16099a6c9c8371b260ec41d794d30416539c9a854e98f6e1d02a73c3af07560d8c18254e58dea1ed2a71c57926564c02a70c64f1b95537e3ad928ea9ab535471585271cf9535628e851b1c6d364e6c98e459c8a147c28e8d549c8b38ac2958d689b2720dc65994d129aa527c6c947398efa1ce26c9cd931c8a38ac6688051007e0ebc1d8822f0462534c00c85030a6a37241d683b104ce36b41098e030e8a0da492d86ed26020fa472884530859537628185b8a9ab20dca688cb329aa351601f8d44a9ab535441b54dba93e20da3b2d49b0eca2102a68c3af075620fc1b18d4e86670ccc1af8dd099670b54a688cb31a9a35bc1748d0ea9b300e49479439297532ce16a8cb305be527ca6bce03049232e2659d4d11b920924a4f8cb2a9ab527c1248cbe8b27164c3fc54d3875a0ebc1d8822f00360b4c2828230a9a30eb41d783b1046f0b341658505003608da04ac09504cd533e04380b8a99b527c65f54cb875a0ec4a64c58b0142099aa63c5730ff1530e6898836a95b1c8c0a354a795be2fb419e834518595286092860b092536663708be49b2b135407281c68ddf1ecc37747d38fa61d2a6c9c3af0762154c03382369a270ebc1d887ba906f20dc6894d8f803203426c2d28f294e1eba6c0c45f0b4135169ea821287cb14ec1f24bd7811e15e420c4b15811202f241bcbd71b0a1d2440794a105aa2c546a2803b0e961c8c0a394ad1b3220dca5082d5298618b41cb8d809b0b2c546a282011046366241bcd81106e3662674c44701a120de58a8d45106e364c28f94a105aa344c01d82130e92203c3a587232986363c93c81a7248633a413a8d94906f2c546a288370a56361241bc8371b312f5e0928d8e906f2c546a294a105aa344c01d82130e92203c3a587230aae0eb41d783ab298636046c79279106e18b4315868907221dec5eb54c58afe16e2a61c60b1b1d5306403859ca97f52d405c52fb8002000c12e9253057935f640885f09aef1dbc356473f8ed61cfa58ac27116292c7e3068123163e0aec3bb87710e4620740a283570c552c7e19f833d163d35d630681231aea0aec3bb87710e46207497d81449aeb0d041a18b1f828a4d1c3154b159a2633a4a5086bf075a1adc0e781d704e609a46ca8d81036635d40d38b1f162a35f417f8d990d3235dc345836916552c7e6c08d950d7e1adc1d58d990d321a2c59c4b158676360435f83ad0d6e0ebc58a838b0d322c7aa5ec389175952ee04380bca9730da4a5bc573261152d6383874696132c24583838b162552ce29d94af80a20faaa54c6150256124aa51c0dd051152861d783ab294652bc6a294a91aee52846c78d13173a366441b8353296552bea588d7729533614a5694a3075e0eac6cc8d13295200f4a578b9d0c1a0aec3bb87710e4620740a2862b06ae52ce1ae8d7ca9630eb41d782cd059613f40098218a95f52841748d76a95b36642938d84a957183431554a9875a0ebc08e8123059635daa53c74d0425528e1d783ab06ba528a3edc7db094152961d883ab022e180c15754a3a9460eac6be833b06822a82a51d4a11aee36641748d12a9430eb41d782cd059613f40098d130432366417e8d44a93f0ebc1d8949d80ba08baa4dc5c30bdd4b6e23f92daa9330e9433187fc8c2f186430b54978cc61a42a4ad01b237e0bf4846540181ca5002a49c7d109ed52463f9879509c606d4257544f83ea036ca2784e2a91f054ca46c6d9291707c4a44c16d0e52521e3f784e2a6d71b4c9b55485a73a0efaa41c1790cc60dc2a40c643065d506e0fa941aa8ff07d427141598c7e056418a547d82a618dc24f547b85620c1a9dec391277951e63f787f1104e205432c86a50bd11e0e3c187f6a8ef493401482c1065551d61628380a8e707ac0bd9390a8cf0d14a335471868a054431c8314a8df158c8e353818ac64e02a36c66126d951ae0f88170a8d318dc32a546782a251920c3c18703652fa60a8815317d1519636c936183e24d82609c6630cc2304a1a4c1ef072a1b541a483baa84f03cc2ea9426a8c7062c1c154618bbe03d423845f381de17caa24c15928914e6e0fb939aa8bf19ac9dc53e98b860364397873325a21c5440a93e8a8bb493c0825415831650523c0c1590c7e071c3c08312a72f07d49cb5273899e054c939545b8e721ca40b45459837a05a2a2bc13b03ca06aaa2ac1eb2525514e3308690a8a31704a27c45b0f931f243f8544d837e0dc29b5c4e326d61a3aa25c0db01b22e229b6c6d326d9512631f8312a88f51040b854458e7a1f32a21c19103c14ef60bc8663277a06b2a20c7290e711cee39d81aaa87f013c29e930282fb05f41b8543d80724a3ca1dc0b92873) (ReplayFast.packedGroup 6 0x391a22ac499092e115c22a92eea9ab34ec7178e6f1d0200f493e812529a953ae26b93470d02132c0cd8d3b1c5e39bc740803d0a4e04949ac814081c72ba421a8e5281bf037c07186eaa68f34ec7408e0505f63a047178e6f007a149c092860b028a379e9a3862c9ad72bdc552862315e92dae13b8d6a9037206c6f38e2f1a7600f47378e810c16049417a8b6b09254a1e26b84d925ae10a421594ad1a0615b428180191cf64b9c72383cb0a462ba49438848a9c303949fe54db865a0b32a6bc1eb13ef27dc27154d5a5f20502380c70100f15336092860b26052ba626b84d925ae52b4681843b1cf52b8e36e936713ef4df42f843b98dbe0ee240dcae90662206c57582a91b322b2240dcae90dba136457185c1066217c440c881b0fe61e849578ac9054e4d9c4fb5393a7261e7293fc60d02460f6c3d287af0f561dc4392927ea99714c49cc54c3854e0d92a56c4d709b252962bf84288d271b4c349541f8cfa065c1c153e1872e0e4455c53c18daa19849f053ad8ae24bee2918e50a5d31954937d33b09c539ae23d84709c234ba415e4dcf83924eb26e5c2bd24a652da384c1470e421c226e2d26f26c936ee36086069acb0bec0d392789a9315fc2164d418b1610ba691c089087202e25cec0890ae22e7268dc53b00a20fa268bc2fb1b5a069c410872324f1338618b8234974719cc34c4b9d8872105a5cdc317059d2dae3ea8b618e4a0512582c43b251d1d7e35c86b10d31160600c842c86bb098c0c9837c861b04ac16f82bd1a92084a15bc03b06d2048c12e875f24b61dd43a282bd09d2084a111cb6b07420adc295803f075a0ebc1d5830706ba33841118dbb1b96084c3a587490e46203c1868b0517362e74263838b17450c366dd8d1b061a371493c860b1ba10c3641b83ad1cd5088e295803f079220dc1d683b1061a3504708812304261d143a5874d0e46051c0cd8b051aca066c5828369044636d2186c837075a0ebc1d8830d1a4616045b08d16861b1834295803f106e0ebc1d5812325f6084c3a2877105760c341af8dcea5f7048c306852b007e4bec1094ce186ba14ac01f8ced19c233c468481230426183497dc7450e961d243b8872324ff203c722c2bd0fca37461c8862c9a9b14ac01f82129a27339432a435d9a26346c17e8dca856f2dac1d08cf51b7e20dc69482b7061a37441d783ab060e0d7215bc12305ca00ec13a8e3104d614946f68da304260da43a28771056d35263b887449a7b10d46824d3183d2507a689c2e705ca3502159cd951001089621a85710b45088e41b8203075a0ec41d582b307122d8c11282230e861bac2b6808104cd343e00382bc8b0314ac01f94cb0b0234c469e8213086a3912672c7a1105d2dae1d08d4d19ca0c1c6878d5105c2355441b83ad075e0ec45b58d4916c30da45b0821d17352dae6a882e10792532c2c08d131aba35b42b68d6f086a148c3068b6a9cd70ec46b2c21d16c12dae41b82030d7e1adc1d783b10d161a645b59299044a2e8a68ec2bd0ef21d0a64ec6db077d2c161d683af07562e6c5ce838916092f7658b8bdd07122f625d6c0d903e64f021d0c3a1193a2eb46b74cbf822603425d6c3a1193a339468e83a1193a359465f8ce5175a0b546aa8d0f1cd636b46a84e6b807a4d3267ec6eb0e352eb61d683af059604746b78d651aaa343c6a88cfd175a347613a8d6c99fb1afc35b8cd184ea1a6264ecc9d29612eb601e83ad07560bec3458dad175a2eec41083892959327664e8d1d197e334467e827119c133f635b858f0d7e1a6416a8cfd04e2049430581cf03ae33c40d98dad103a20843e787ad092a49f42518433099533f61388cfc9c57059c98f4d1d84e609c46824cbf874232fc2938d5519a309c467a4cbf874235bc64ec2711a110e861d0852b0a5238da1d0ce2b197e00fc41b82031a3a334464e8e6b1cfa0bf411c83a09bc708e46f14cd1a9da33426edc01300420342668c83704723344a528dda9ca34a3c942859e9a3b3944a768d1c9c8b1d2c3d6928e87430e844114e2b99ea34a47228e2a8743182c09283cf106e080c1d087450e961d243e78723101e124c24a9279028a18ac316863702a619840bd81e50d9e1964935882d009e1e540e386eb011a12ba728c239106d391617e8e369c5709d47188ded007638941098749101e38dc6d6c60b24fd344e1d683b10129334641b8239047632d265fc23d106d32ce327862a8b030eb41d885810129327e94f859e906f327c6688249197e32cc65f8c9f19a2147c68984330e961eb494794cd106d32ce64f8cd10a3e0844a6188371966084a65fc837293e327c018803f197d334641b949f19a1340606482ae99a33344a618c9f04223912668d4c3193e334401888371a02084ca698dc905be535a680d4c30e961eb47158c9f0062344c219928e995315cc2b88dad2996394264fc837293e34046548c9e9b630da497d4ca984e2536c6808ca91aa9327e64f8033005a33d264fccbf0072327a680cd011b6235523dec7bd082d5346a5c87610e1652ea6d8d4c31a261b2435b827104e636c424086069b6320dca4f8d1307620eac157848303bd3406a618d13086620dca4f8db11ad23344a6a883304d2534c13982710f4a36b46e48e791c06340492d94b89b6320dca4f8d1308660eb41d783b10756147494787af0e1a08bc11880190a06))) (q (q (ReplayFast.packedGroup 6 0x36126cdc4d7288536460fd92c29b1717045714d8982f6360a6c3c1eb0355360e0f581ac9aff07a49f94d7b8db251a2205c3cb0dda1fe42058d1a998b183415d4cad8db207c4a0b947c992304940918dc6915f1f5c41244a78082129a3eec62d0fb7066c312c681099513c6100882325d620c2277c4ef0a3222bc3ee8273092d13be26c84ef268a0fcc6c644ef992213c465685570fba125c98984ef1b3633143ed8d7b1afe189498f4d7f9b1213c465685570fba125c98981671a66351e17f831706c1189617d86248fb70f2442387a50f9e1dc41748e2b263e05843ed449789b2125a457c4d9115d324626c8d868fbb13c41248cac8fb7185415d849302b218fc3ed462589b235fa29cd26d1b0513c61fd83ff1c7d13be0928cc4894f0174088807e8307155c29a853d0a76060c656805f00aa14f429d8183195a370c16a85351b1213c4253939909fa366c17a82e91a6613bc6bd44f185ca0bc46bd8d911a6513be6c484e5862e0b3c00d8ce08307155c0c193130492129a0c1c53b0a7a366c71e8e2f0066370c16a84e509da14d427584d705fa0ba41ed84a70f5e1eac3d48725101e201c6bd8cc5030604940a0819b0ab615743128681099610cc277800f043214c42cf8d4689df4b9c6708d88830714f429d8dc3198a38bc01984e507b61e943e784ed026a12540b2853b0a7a38bc6cd8dc305f604d46c58c9102c2133429c84ed006613941ed87a50f9e331424984a10fba1cf427784f1030601c43754d7b89b235ea6c5c03309ca0f6c3d284ef09e2012c375808b011a362c6b58da09c7b14ec29e824b1a65370e717853b0a7a366c71e803d1b85325e01e83db0f4a1dc409182bb28e24c7a648c4d9192e4d146484dc389ca13b46e14e3d8aae01526e1c55d269d364602e8ce09b0700ec0a24d7f9be64d146c14d7b9b864d146bd4cc589b236449a28e42995b13646629345195934ce26c8dd7268a35fa5b5c62d007e4d32253c4d9094d113622684d90bfe50da02ac05519c62dac13a8d3e96d701546718b6b262634441008d331a86503c0718e3d0a3e0f343a087ad1a5a00fc21a928e9a6715c42b98d199a6635ac68c4b6b9a662dac69a54378226121aa07c60b1a714c4e138805519c549460fa9250a52f081428c94c69d0305b49c283ba9ba304ac30a8d1c80ab015468180551ad6038c69f85191c7a346410285731a72350c69683cf1ba13926a1b928e9ba3182c6cbd3391091269e30a812b134d18ae305862a9ab70b5410c4d4789b214f429d88ae9a771ebc697c70d299d345609582bc991b0e346e84ad99a764a3a4d3c3691b9522be72493451b2d1bc62bc87f8894f14f429d84979a8e4d146ad43e1a566137a02acd331a2a34d46968497089234e401c80e30a3a10dc94787a50f62022469f85710832129c71e87af0e1a2e741e68c8d017201541f08201040a34441348d1880ab00e4071851d086e4a3c3d287b1173a115c3d7870d0dda022426683eb00a2015405e81e7281e041a24bcd2d0072038c28e8437251e1e9c37887ab101e1ebc38680891c7a135c26c8d431a72182c24b85650c4a178c3408487099603e40cd80b6892f34b401c851d086e4a3c3d7870d0f4a1bb404483cd1c7a3234266864f0c960ffc65380511a360fac22b849915b20f8425384a5134e22bc93a8496891b1bac24687f89a2b038c26c8d2f268a0fec68a8243194d38f626c853d0a7634549a28d2e9b17136429e853b1b164d1471e4e7b8e4e05c2737d44508b50f8624583e10dd52b6626b8c5d291e2b62729c0db272d38be26c853d0a76361e6c393451c31366e26c8d9b268a3932702d37d0bdd36be28f92969a771ebc38680bc9a071114a564cd3a976326ea1c83dc96d7135c26c844325ad1ffe41387fe95d3111c96b457580ae15041f444598c16379c93c40e39c5e11642198ae91ca610dc68180e31cf63a0429384d70aea334c0198d3b16d639bc3058125193618b434084cb03364d6a64dce2f0aea334c74080330a4e4d3222cc4591c5d23e63e886f288b353ac7408527251e1eac4078e6f0c1634ec22c8e050c55125e0f884e30fde1fac39487df0df605c4257808d01f602da22cc4971d0239bc3058527251e1e943e78d3b024a124c0a994f50f5e1c341e48c9b0c6e116417a8623027636bc72984a711f22d24943c1f10db23976271933b0cb12d2663184c7167923e626684d9098613145ac8b4911f207c436c84e301be4c4a6d7cd6b250e111c6d794bb1a05116624b860b0a4e4a3c3d287cf024a124c31b81530f56203c3d787250f62326c26692790c5a079433086cf08b219640b38cd30aeb0ffc72e445982f620b44128795038e1ff4414808d08b215d420b54f59cde3a04293928f0f4a1f3c3058495024a34eaa79c15303e21b4ca4454f186b249aaa77c6d924e9017e02f92e6a9d700f469d54d5809e1baa37ac6f50f552dae17e8b6aa68f10dc9474e0585f638125b0cb610f5d391e05282789ad7135c26c881b8142162c2184497a68e1a04a75843329aa34ec7178e6f1d02049401e860b24fa1e943d787cf0e4a12540a2866105aa125c7298829088a111c3ef8e7b1a061fac34381a109c635aa24bd4eb086653547378e810c1634ec0928e2f24fa1e943e7849502f64d1c33087b11036326c2668e5d089611246818e7b03421a1c5ce845507e6) (ReplayFast.packedGroup 6 0x560cac49573280555f6ac3957cabc707dcad3c1ef1179228645095a6abc305ec6c349498dbe0efa19fc33f06ae2ab2450c8a106ae2522aefc6df0bdd5776a9b937da6fa17b29edc6dd27b5576e20d846ca8934e349cf4b4f8396076c08d449d8c6e127258ecb1d28922d3aaecd58703de07a454155d7abae0e2c1cb8b24abaf306c1c48b58aa93198c0bc95490d2157560f781e9150d569ead388c8aba7574c1c583971651574e5af83891841574621b91b2ab9f1b649378d7aab9b281c52b559d8b06118421445858d921b1c2c282672b3a02640f0526782f649ca51ec15324ce51a2504c6cf09c5281e5038a09072228f2ae5c599292d0ef61de93e4ab930e341c78b38ab531b6cad4477f81b603645c3476b8ed61dfaae3c04101a14eee1cc93baab8b0e6460d4a0787160e5c50355c385ee413aae0c57b0b7156fe0fb84e2ab7b15ecaddc5b30a2956e640f868cab6f54c401455b58b5e05ca72ec6d90c6e3972ad9c01500460342ad8c3ef00d1363e0078d8ea607021c2b99302ab5f00e4ad6c57324ed56ae0e5832c9a2b183468a4781874e1e02145c0e5051522864a4833f114156a63678c4cab4f266c19e8956ab4b0afc1ae55a385860c0aa98c6c90d8e04b4a9855a184c6028aacfd1c71f3210ec8d5559d813a5612acdc5090a1e1782accc6db077556361e8958cab2f2ccc5fd83911899564eac98b432b2b0e2c5915593aa820e246055591aa822beaac7c437207551b62cc946cab1b0f4caae958b81d611b2ac4c6d90db63122074c0e900d1339636d8ce4ab0f07dc0f581f114fd56162c28266ab0731240f88aceab0303a40ae8068aaf713e4abd516585c24592abfcc51166a0e445fe515fa3464054174915eaa5b2a8453f839915a539be26a81531cdd541631b950496570e1c1c98395165520e6a968838aafb2b340f28b329d03054c740557b89f6178260ac17b02f23052aaec5072ab955e62c1842c8f0305e43c05577812602440f05575801e004407b55738f92138aab8c3572a1d0ef61de9496a77719840bd93baaadf05ec93a556d83960caaab5c05b02bd55a625d8198929322b41a28948aacf083c197552d8f961e7a1a5c34b2a595596282850b0bc1541626a93d10cd654129ddc1ab27764c3aab1c1791b295586195832902ba4afaa88c6d302765442689c3570692188c689555f8c4635eaaaec50d0bc1556e1038dd0aab30e2ca8755578a961012aaac2bf0701554e105820f0651548e99d8656aa23079427187ef0fda1ca4398952302d954163f0880c8a87150c2b54e2f8bb638ba8f3d1e72a0a475a740c1ef02760e4c740469d85860caa32dd5110f49195e32d869d0cad554631b8658aa9f1b4c26d554d81ca39be2048e6eaa971f24a01540da7a25034a015549a77606aa85bc153216d50cea199496a7b34f640b755478e2e1e2aaa2c6d909c5519e03b9466aa870afc183529da53a05c2aa0c3972a1d54fe3279464aa1307c4a84553d857e4c5aa9dc1d3065d50de0a89436aa7318dc25055378dba136a18ac77d062954d636486c70d820cbc1ba81e0aa6718e41a28658aa131b74a8484e2a88351040b65531825e0782934c63902a249a2933d26702e154be8db8f9b1f1e10d47c94f1f9e5e3c7c21c8e9caa5b0e4ca87552b824a124a927c6d9249d5306a608746a49f07d4080c4e3249e04022d2c5a502b154a69158fcd086e485aa93c7f309b554960f48397107106de3f0879882e71aec359869882df05cc0db816eaa4706f40d555218db642da9e7c359159d42de0f793ce9ebb42b47ae8437216d019e03392beaa2f0194a8b4ce583de0eec6728658aa3f1b3c3118654a5df18e40a892eeaa3b1b640f884e2aa3710d441955198cc21ff2a8bc31d046954560178ebaaa27037c40e5511a4b620c2a87c4df25661e8aa86c4c5090d02fe31c8658817702fc00080baaa171ffc32c55098fe220542f4550786d246527d0cfa1086a3e7a7abcf57214a10e47a94f57887610d47ab5505886e3e9a67eccfd028d48be90d922f086e3f42a81c1f90365540601e860d258d53fe0a99360a9fb183409182bc998b048c66254fb80360b4a6e8c3cf1ba10c3630a830c9b8b00dc6e242b785c20adaa71c3cd29c535d617a8d74963f0bd458f478189a61e02939c1f124e549de29192769967146c65952e783e64b9a9a3c03d268d53e617d8dac9a2f148468b53ad886a4eb23b2c5c30ec9503e291940ea69f150c9a74e2b83ea38aaa7bc039268d53d628e935e9acb00d46b242258a4608926cac3a91b29500e0729402a7a306149e854eb83e64fba9a8c20926a14aee1d492ba8ef71b643bd54c78a56531a735c5d51cd5520e1c89482a76307a49d8484987922122423c3c9108d20c610288309047080441147a38dc21e8a96dc0eb25b5509e23d9426a98f00fc94751058a7614f48824979a98e53ac4bc838911f553ae1c5839711b5531e4ae899d0722237aa56c51d106536162958d8484b7021c2b9825aa88b107c077846ca887150c2a286caa86f18e4189541784be507aa07c43507a94fce2c18430a69f15ec2968514a5cf0edc96988409bc720dc11e8de2a4db185c16848b983de05b245bc8b711721452721cb9301b229c271ec38707122c3a717c5d70a2938ae06c945d26cd117606d85c108b9371e2208dc3813e12cc2174d85807e)) (q (ReplayFast.packedGroup 6 0x58be1388d0a8577185415d562d8ae21062a14c4e128521282b15c68b0a4216720a4c0e502911d669cc84f9276d150e1028542817f087405f824f0eb220ba9e2c5a7278953c60f6807729e135060508d40ac5307940f389f4a6f703949bd55e1872e5782b13c6e1077d56ee2d495baac4b17042f7548583e65212b11c1f300ee5216a428106aa73054ca9c5621884a11caa3fc6d728fe1fbc3f88827102a1944b0fc6a50be158761ab92aeac3717341d484d10f361e7c3cb87d91b2a1ff4254849eac33008c2175617875e0d8c41f8de31a9d58561cb8d30ac27149c3f2860d1bcd334e21d8cd2ac23153c365560584160a729f6d3ed065d57d62b1919e9aef07cc19c41498b9a50040a4828894db13541d485cd1aee0a22534c5c30ff929860ea80c72a05293e2c38428943b19c453686712bea293c1548a1c9483159c2b492ca943b19c453589f90dae28742e1867314820e9432e960514c218dc3fe87eb14d207c42705605899e29a25f2c6db17c957d63388a6d06aa366453455f3a9c250040a4c7cb0ed9050e0a480030285535e36e94d6abaf10242e086d10b3219842f488190f2a1f2c25795bd837e116aadbc125024645f2a3ac0a1299251d40144bf986a60cec5584b2f965e2fe41c88c3696bb0e2c5ae5597abae565a14cc29900b956a636e86d318a153e629094f89a2f00d468b555d84c65572ad1c52b2be9560e2c79582ab131b64ad454378dae562234ec6410d394f2e1a294368aa717349e540678aa6019a246c3cf0919115626a8454881714ec2054d1d840e3472974c6cf25d1504e0a8941284671aec35982330d3154c67de91bba37654c461651bb86aa0d6456250e7a376439c11e908cab1b46f47ca843b234d561694283d4846708cc6074d3b9a764a3aaa6d10d047242eaa98c35315bd08ce1558232a70b561413c4233846605ca84ecc2b180e0e2459f4e05847a3f126a2c09d06ea04bc0cc4b458eaa1caa378d0f3213608f48f646c982e24e141db405d80ba57ca119c2a704651b1e7a981a7269908ce119827307fe16cc150958d060e083c3638e2f05860d8a363c6bb04da08cc1ff82a12b1a01f408a807b021a09ccaf983072b6e557499895310b6e100c702857b0b1e0cc434082d50d921b1c2dd85e12aca14d41698319222a07840738175013e2d14aa685270de23514b028f508de3149c1e48d8507aa427483790990f4a182c10286f0aabb064c1c1554da3f243e411e90a2aa0b43b484a823d23a94d3e90c823d22054d367ed8fed047a40e2113c03d007e3f8202bc057044d445685390fd047a48327a9cf671ea608f47d94e6f8a4e00f49a6862e9c0b0444119c2ab046533461aa8af498871b74702953698230e246024c0f84e60c22119c23302e5303607292ba8a9b15341184be387122afa5b8cbe106822b325a8cbe306822b3a119c2730465150e2bc932b106108ce2d98543054255741198eb304161534ade95a3046108ce153836319a215ec2d9854304da583419882a12aba16dc2c786810d921aec36386b30b7608cc23e83f30232043c2f093192ae6560426384bb008e567418395b7014605d45a2d57d18862d145bc8c2918822b346188c3b075203947374b4587462d1426a8b510712303c6028abd16e230440a9954c96a30e8c5a48b5716962c945a886db2a092d165a283891819310e6cc93db1886313a119c2a719a215ec2d982a12aba08cc88a934eac1f069ca685607ac0e2522b06c2bf0ba544565a786c10bb60d8c19782c3041e1452119c5b304653a762b8857322513a3674e82411d193b5688a8f2f04823b5288ac24b047e4452b05c52f0a853b16b0690912c163b12b06d60d2c1608e476a560d9e0608ec875560b848a08fc83452c5a21e4b1479350c38af20ada833d067222a430c11d8f2ea0cf419c762823d1da9419e1249066a1c7438c121919eac134e7cb03d38d2bbd581684a84372131580e7ad823b1ed907f60fe83c4ac033a3411e8e9cabff3d6c1218f4ca7ab3534295803f27a957f611483629d973b2c1b155fb824a57e6293931eabef149c86242338a9a15ac11950e9a16a090c8315067a0d2090c8614cd18d761acc6684ed386123b2e18b83069d6741747658ec31d66090475b4ecb9d96091c11c8ed29d973b2c780505da0ba092c11f824520cd08ce1198404a0bb43a482e8243211d43a6124823b21d157d6291851d2185147e28f85250a56485aaf9c54d257d566e85e84352165555e2a68295257d3b2e11e8ecaa69f15ecab285e12b364d3caab55f18c16183477955ef8c1a18b275dd0ab20c2090c75d55ed9dca08f476455eb8c1618b2ab9d5731e1a3ae411e8eccaae755cc84f824320bd55ce11d824921e9434e1c4957293ef1b744fb4effa1a63bfaaf4d5e9049608fc88655e9a376090c87350d3abd2434c75f55e9847e09148324effa1ce423411d8efeabcf46ec87382431dfd2f3e9648bcea1a708e47685077a0ee090c1249058a0ef41dc11d90d2a5934b24121824920c94b2685d823b2219119623292c8ab6f083cadb510780a2013c88355e5807a4b1aaecc03b1d55561e8ff857522012f4e2b9808717a602e2ac1c52325c1428678791f7049242826e8c20506d23742abed5d92af95576aae847d2b194e4e36f939327411f263e49400aae705e46984c4396f630ac6198c431892) (ReplayFast.packedGroup 6 0x4b6cb47899b0d9e262c456890b07520f4c26781eb09c61fac3f9880129325a6ab47c8ad12160f441e985bb0b8617344cb968f130d11e623c958aa5b70f44b5c96bb2d6e4b6c4cb56bb932607ac3698983115a242c1e9898709c61fac3f687c50e62207ca019401131e4f1c4af967708725a7ab5cc99303d61b4c4c1819b0d020f4c43a84e309961fb49e387312d46257ab5bc99303d61b4c4c1819b0d020f4c2cc84e10fda207cb4f895f2d6b4f1c26548ad854222b2b59c2e505bd4dde36b80db0b82158c9bb5603863e08d2affd5ff0492580ab58c153137d5abe2c785eead5b200431b887aad575aac4ec86dd13c15aae36b86d913a95aa60fd83c4915b0a7c45656a78dae5a962b194f0ad4702c4b3b498b8c6e262a456c2a311595a8626288e0ad3f0e44a4b48ad90ea22b44cb9697130e036c9b48992ad3b02c492856978bbe5a5ab4dc95f0cc24f1c4c7569981b64da60fa9368ad2f0f441e980f508e55a562408404915b21d403b88acad270f441e985d508e55a462ea846aad1f11dc235541ba8364f4ca70526381ea498ab46c5272c8d5a2e0bc81eb0db24e8c3f787eb0fda209c3c28731255a06ac16d82e928d13d762cc93da8f0707c4504878327953d5e7ab8f5cad1310cc6c254bd872e2c22595cb09165652f2b43c35906aa2b4ab42cd85234d3f567ea82f905bd3f56b428fe705c63f52b42c2e105f6420aaaccbab176e55645ea56818d2e1a5436543bd87220ef2ad7c2bf06c956860c995a0ab5b0e2ca4b4e55887610dc72a55a38af615f4365557f82a20d14a3551b3a83e132a60fc5b50b5614525aec6d307792c9eabf8b5d164e0e5c60f4b5d87122d72856c4352365109e07784268a3f147cad190ad0a3242aaa1dc39918012e8e3728ba2a41b48347e253c3909200e4a1d5359834e02ea978c03d251d4a7630682bca50709ec033419f833e04840a34d0f86d2343c12e4427884e49828bbc153253a54e2590c68b2b591fee34595ae88ff03ac2ea847f24c11296203863f2786127c1ef84a508e616ec3fe47d182f62c823dbc1f52a8917ae34692f10bd51ed69ac81428f6710ec8bd9685087645f421d9183087645ec8bb860b08765a1c8bf87b500a214ec1e7802d0a3210e421d91790866128c6a0911b040a021c2b987fb0e821ecc37b848b29651ed621d968722fe14ec30583cf0a3210e48bc84330f6a346c22985a122364a0c12181488f6b182c1e785190f6a1edc3e8849500161d042b982492d02446ab43c43b07fa45eab42c3ff1dd95a0e134829ca2ef0fcc8bb568184d241f2b3fc587096210bab3ec09b08c610aab3dc4b1149d164e290860b0b2657aab3cc6ed1a350b9617382f905fa401a16fc2df05ca0bdc8ba42dfa05e0b7c809539da73a040a39cc1510e724f2a972c1e701624b929d0c38927410cf619e9606acef05e41c881ac964307ac270942509592c265848b2b2b922c82b3ac0f9055d356e2978d5aace7185c16941b989fa16e2081c10303720422b38c6d70f361e7441388152c3e1962b37c3a702a21cf2b36c6210b2a1a32b35c1d3070159a636a817b1a61599e2049662accb1904196832f05860d92b31c4e3284a12bab30c3f308e5597e11f82430cb1572e36895caa6fb4df49b3565d86aa4abab2dc21d01b2170c42093d3020d59662e18ae2aca7594c7e45657869a0d6451948b3930625fc01448b1916622c401442518ac6094215dc12b05754dc69b890b2aaf755ecae05653a42210ec91c520da41a10ec91a56058d82017419655f78afe10baae8cf952ba2469a9e7c20d041209e29d2d439017538de291851d0a4e4902718c51d2bed389621d90bc9c3b14b46c985b89bdb0d549e74dcb95f20d4c6274dbf86a6581a6d1c35315f9364e28184fb0ad5355628384ff0ad534a628485010ad533d628684ff0b710cce106960485730b041934259a82206ca0e7cded06660b540e78d55075a0ec412c8da3299209b41358e1d1c6233d42b884390a4a4e943458e3684b338dc0e7825906d236fc1d08d55006e389440b874b0e4635946944259839e355412c8dbf0742389401b82b91a5238dc3a587231ac9096612c81cf1aaa0ae401b82228573073c6aa88171c6d096619982d5106e1d1492d87711b2613cc15e82b9000e087412c4d93a4b6073c984822286670ebc1d58332839f594c6df8d290246073c16a8e370c1a594c6df827304d209c46c98e311b46372c67a41cf9a52594c6df83ad039e075c1388d931bda06cc67a82e1034e2c1a6c9c2691b2637b2b29c3a104e638c4b298decacab00d40d380bcaca7389471b8d171a5159461c88bf6ac9f07bc0f989faac9b15cc2d14cb387aa4d2c659564b840a021c3755649a87620cab23d4f7269657aab19c60b092956660f5936aa5674d9c95989488bbb0ec42ee86ca832306540c853dd808258ca347c68f27ba5662b22c1970cfa0e02b21c4452c3106460c88028ac834f7c1dd5619ac321452b1fc1d5096d58f633884b6a78f065c9e346758cea19e428a47d38fa6084ab1dc0eb08e14dd62939374ac730a84033563785ea32cab1ac4d109a6133c639537587b64dd424752818ae24a02247c60b09a2134c2475633812e00a21eec4d109a6182c1ee9375091d58c61388d70882b1354268857108290f9626a84d307c93a161398e848923134426981250921)))) (q (q (q (ReplayFast.packedGroup 6 0x7ac27187ed0e62066c1e9843302422184b5196b51149048609087c71169048636981eb09c61fb440f87310fd61f7c3e283d32a3622ec9e388a5072259dcb4f95cb0872231ca0082a5113900161a286d3004e007c0128017000a232444a84c5097a22c445d8661024222d420484db29221fac3cf87c528062274b2e88ac82432324267851109fe143428383d107a65a5c44e83a90f8e22dc430863703ea138c3f587fd0b76170c235847b118d00161a2800511ee131425e89ad1396270c0f886d309c61fac3e287ef0e5219840a981210d4a1a9c31f8957029a26dcb3384092b7905360f884cf2d2e1f1c493888d01b21bec0c28977057e0c14198932d28d5048636984e30cc21fac26783d107a604844db9697124e0ea43fe85bb121611ac23d89e082431b4c27187eb0fbe1f143f7877d0cc2599ca0193d102ea249c4bb88ad07662aac15882bf12ae22841894005800a002e39487ef2a3900160f883450da60b541e383d107a606041ac840b098a12f427187ef0fd6209c3ef80050c6618d431b8859134626ec00586570c420534a35816d005e048438d87210dda1fe43d5840d07b652bc8fe4121828e49e40bf9372801718dc4d186a103e21b4c27187f70f421fb440f86470d1a16644e082a92b3100160f886d309c61fbc41387d907a6196409080050016080c103885b10b2215c0a994f32a7251ac0a3871b0e421bb43d58d1b108e10248bc90fb062e4692090c6d303e2138c3f788270caa188430e86590fd61f7c3ec83c703821a8c29b814d28d605b401781c528fa268c4dd9373095604842069379028d07160178537024a49e438d86ed0f9e1fe424985c51a3654e20a6c3c7037a054c0a689a313764dcc9d58493081a524a0e0c6d303e2138c3f788270cb219543f587df0fb21fcc26781c1087a103c0b881c502a6104a21ec1f10da6138c3f584cf02da53cc0e28413aa3226ea0e0d47d137619849b981c11001103e017861d0fde1f643f983c707a6049493c871b0e421bb43e787ab2c66124c42386612a7220040288d1b1c36103c375440b83e21b4c1e3884f2d8e23ac0a9946b02da00bc27187ef0fd61f6441387c52a7251f430786550cb214ec02881250c4249e438d86ed0f9e1fe437588032c66104c06f85c508b506061ac81f10da6138c3f78827030255fc0b8815312990606369877d0302256ca9941818da6060430787d903e20b541e388d910aa1314271894b0fda1f0c4bd8125005e051c38d87210e461f3c3d58821092654e46bd95510a7653d43108593081610f2307c60f0c3a19524bdd4f3129906063be87d903e20b54a3e818102da05444a6418183e21b4c01784e30fd625ec09081470e361dc40c089bb030a253431c93cb253a19520c0c3c707a64f1c25e88dd109e23640c094d528e125ee3ef9373137612f4b6388d90cb2256e1219470868b23344f381f10db2138c3f787eb0fee1ca43ec88270f425b3447e84bd139e587416a818512f6271ca3e834512b60afc182835b2b310d16b6586d903e20d14abf95332d9205b4017851b08b15b361e996cd02f605e44e793c712f55b3646681f113ce1b6427187f70f421facb0ec8cd2d96279c0f884cf112224acb0e88ac91230ea437d80d901ca2242b65c153138d5b266bd89c6a7e31b4c44a889d274607ac0d382a70fe24fc443056c78c6e23aaadcc6af25850ace2e682b2ab33587421f536bab721fb24dcd59926d607c444a489191221f1c4dc56c5854e10fab61c3972cd104ae30a812aad8303ac23956bf8ac6497ab5ec6630cc225aab5dc3a3075222b448d56b784aa09e2b4dc6df0be15a4e2e085c32d1f26d4b4b891a92bf036c06c895eacd701dcb2d563d8f663e12af9c0b11c55552e1508912aa37102495854f783d205ec0d554bd87460ea44568900a4a70764365412b82560da415e92532601502e0c5837ca63b045c98e53f5915a247a64dc52b29ed2cae100803701124fd24d0c0db132624c4b4b8900933f0aa421f4997a97a2caa4c9c0d901ca21b43e38930931f00e464d94ce931715c421a859e930f0afc19483270d7259aa4c1c5232a35257e48796971341242e2e185c1136e2386b4b89269167148c2cf9285106521d64c189c88d370e9c1d48902887f21d421f899f004e007c01280170f8e1a6c45947c787a20f4c23e958a8d3710fc4cf869b0976263a34dc987132610fc4cf88ad12161024a01940d0f8e1f144af87e10fd61a6c470940b04aa57ca34dc8290d364e8a43ac43f133e007c00b8027004a21d4459c4c3116521d621f899f115a242c43a80d9132607d426e87f10e2a131c47080b10209260e1e9963c88ff07d4082443f887e262c47088ad12160f4c26284bd1306263c2cc89972d1e21d423f89872a965aeab47c9931316238425e898f098a260c456890b0da607d427187eb0f8a500c4c3843f0b32265ca93c5d507a60f4423d846aa5b7549c41d443fad1e260c96d8997115a242cb4d96b72d260294b488987280610243e387c3087d5a461e883d32d215adeb4d89832d6e5a4eb4996bbaa9e264ab49d2db132e262c47088ad12161fac3e29403130e5a4cb5cc1d5039a06cab5bc0a52d6e044c43a56b793261b4c456890b2d430364a2ec1f528ba138ab4dc98b11c212f44c7568f93165a8296dc993115a242c2e18c429337170c9ed498b9326) (ReplayFast.packedGroup 6 0x551415380b311e25aec44080ad288205d40bd8874816707940f68864800b02cc4ee80050166279c0ab8945119a271c2698181076622b449583a906a25b2c36c81f109c61fbc3f587290fb222440b6947d027623f425e89cf055212a453489e4830318dc4e34157816600144a289e7119a10fc0f783512d962774a8795450fde1ca4413816d05f65b22059c1c5000a023405988c9117e095ca8f882d0fe61b3c26d40b3800a071404682ad05b20c4c21f818101660aa40f886230d9e09ec27187ef104e35ec153815710f502ce16c88f1038a0ab416c8313087e060405982a913a902ce25e86cf098a02cc0e089c8830323dc0fd82a9030227844ec81f109c60d141c7897703164fac0d980c711190d1625e89cb28da13144d64313800a0714046839506260d1216cc005038a02341cc951113b204ec1cc8623205d0ab60e282ad248e22b444e8351124d0ab60e282d91192249c15688ac868b543c4ec42d9838a1b3c31182d9072a0d1431b94691a2620bc3d087a3117d0d1628884ff0a1a141c45b8313872a188c3678d1303de1a8434742d98c4622b444e891b122607c431b92e8838b001444f82d9115a2404046889f062628cc3678853297a24ec0f8893302a6264c1a289352ade138c3f787f30e521f6441381c4868b52f41e993c7097a24bc46a817924e90c4e1e986630cc224bc9e3893485b3001451983571b3224ea0e2c4cf0d9e0f1c31b81531af653cca3e9551100251ac310861d03890ab61a4879f0fe6137c4ec42578a2213fc28685070c6e22da046d65711920d3c44f4005800a02344788257097a272212bc08d000a276412b89d5133e22fc15588f1055a27743678881015a588a156c33106ae10fc152c6e71b21095e00289d90166023447889dd0d9e13140e0c9ab0cc213442cc96932d761ff44008811038226d4b4b949b123507063e58795081256f49d541818da21b3c4f0417f911a26dc06c88e0824322d40a989b0811b00144ee8005011a22fc4ec89ab038222040bf891b030226d407285cd024106061e883d308f105fe0e088810d9e0794b58885d078e5a5c45689b5072e0d5c0c0879b0f3e1e6439487350f2a207c45c813302720a944ea9693024206fc06f870502fe4ac4a298d2303590706b5883d1015a0484352969313aa07044da85cd123622b41cb835719ca54842ab806b2d29070623b969083030d5ca924121824205fe25c89c882431b3c0f296b12d761344330817b038e2004059c637137d02b606d80d92d1d0236002808d087e0e5c36a81e9033622fc4ec835707761e7c3cc8735103e02b44b796a32b96220415589d4815b10cc1e996b4811b276436788bf03ca066c1e9843309964f1c4b78391011a0aa421989d519ea166416c8fa6811b10cc0cd8025002e029406893bd055a16644ea400587a600140cd808d08665ad40468121068a001436981eb09c61fb440f87310fd61e140cd80ad087e0e5caa0957112ee198cb3b9483268226e494480b3163d02b636981eb09c61fb440f87310fde209c056897712ce0aa41ac8973029f158caa840ad872259dcb4f858f05b102360908345000a1b4c0f584e30fda1cc43f587850336133c16a83c707a6023405688ad087e053c42b890f134a0ea49e389630722198cb3b948327ca05e40a689b9006a183412b94130df6257c1538876829f1b4c0f584e30fd61e140cd84cf05aa0f1c25c89cb10b6245c1d4814f027205fcb5e896b0722520c9f281791372183412b94130df60a9c06c887c82ff1b4c0f584e30fde209c3be872902c62544a38957f048654ca0b1c35b057e0c120a7c35929e626ea0a6c391267d02b6aa08357135a12e44e5408d8da607ac27187f70f42066c25184cb011a4ec421f408d876622b405681390266198436981eb09c61fac3ef817b095a4ac43f787d9099e0f1c0a6817f02c61a6c0a780d30386023406c80db01ae21444818911001a1e0c25287d52951058e1d988ad0da607ac27187eb0f0a0aa41ad830505620afca41897327d6241a0a7c1eb0da6138c3fb84cf2cde04e409987ef104e0f1c34d885524ea054c0a7816302c2183c24987d5249e0224006417f876622b40bf82a710d105fe36983a902fe49d40a982a710f505fe07280d307a20f4c153887908ea11b20a6c3b3115a249c1d4814d01b20a9c446414da4ea054c4e140ad8da607ac27187ed0e625784456843f015a249c153888d27d60aa44f040ad8da605ec0f584e30fda1cc4af088ad0cc210fc0a681a9015a1fac3ef92b1011212b440f87ef0fb21ca41e382a902ae054ca9c8489091605ac03680fb24ea0ea43558851123e2b8c9ed86f72cda14ec2b8874082af27049f58912829b053415382a91111053636984e30fe6133c15388690752170cb564121868a001436981eb09c61fb439887eb0fbe0b54013801f004a005c4648121116212e445d866102f64ac40a684ad10c2055caf096c482af23240ab83972d89055e36981eb272200d40448156829b1b4c0f584e30fda1cc43f587df05aa19840bd92b1095a053405680a702ae5784456843f113a4fac15488c682af213436981eb09c61fb440f819b078e04940d3814513721a44944871b0e3e18742b887cf0ff21bac40384930c6a055c1f194292529053636981eb09c61fb4398817b033651cc0d48397115a4fc421f41218da6)) (q (ReplayFast.packedGroup 6 0x233c0f4820f041a0e5c1a4890502ae0dfc48a865d2cd24f8c052858f279d0d261a889090212233c0f48349081b0294869440b827601dc0b743d3819e16c49e7410987a62414193835112120aac43381f312320d240528351121207cc37084e30fe21c54193820904163664084833100d641741dcc6031dfd0d26193835112124f3c2c785af12520e2c33193e2864f083c104832706962414205834906a224241c3950f12310d26107820907710c9e1a8890912520c9c467839707a223fc1a4879f0f2e1cd43c28413122a055c4829483081a0b7e17482de88270d4448483490f32207c1cb8661261e248a206c35126822422193c20f04120c9c1dcc331081a0d441a38908864f24a448e835112120f4c482838b07720c9c1e989050cc60d44484838b0dbe4f7a1a4c35112120d2444c43d3841e0834a054351854e0d441e94327841208342c7859904f2033c48640b386520c9c35880b286a322644918351120a083c00e820d002a0a9c154886700fe247469480770ac6103e77283691de9103618188fe88170c1c47f440983da01dc0b443e3854e0f4e00e82090a02082c284801500fe55cc154856a87a3083c1e3c209060d0d461078209060e083c106940b119e23fc2e9892907320d4416fc20f04120b7c8514385a1f2428c11d8f1086a323fc311892282af065c0ab434b841e08342e943458bb20a72189c1eb14110b660f294830f161fcc94942ad8efa51ec9e54257aaa222bca9c41c5872a2d0a0e0c5af0c0d0616af88ef90c2a3cb20bfc03324ed05b61c88bba82af083c106867d070904ce0f481e710e504060f580b10201048629383da8167072c96140ada7a62102046c6d301b255ba012c6d909b5007e9179335241210e47db400b83de2522002c00b13b20014b558025133d001600588c9003e22340f684e30016007c44680050fe21c5405989ad011a02c426388f6811b002c00f888d004a22b449380d9119207b408240258016276400f800b011a05fc012408d8016007c44680db13b200961d1800b1192001425d89cb0dc2131c4e1926711ed007e00589d9054e10fc37095bf0fee1e8442192ae8017007c00580050a2213fc286850707a222dc012808d015a355420240ad938212ec4dd951d0fd61f1426189a3098e23ac05696970f8e244caf9887a815b268c4d884872806552a046c3ff0016001426189a3080601ac00580251382007c286850709fe144445b81f1000a12ec4dd83d107a654743f88715011a26c4ac5846d270621ea046d51d0fd61f1420493af2446070ca9f9226804b007c2868507001613fc28888b703e2001425d89bb10b21b641e383d107a6009498e84c32d22268c4d8840909c6131c90e92030fd623ac20187df1052488c82086690cca009e28e94f50a764ce2012c01f0a1a141c00584ff0a2222dc0f88005097626ec36c84c70986138c47589a30fde1fac0bd88270f8a0094242847b10f626c406d84092cce1a8c22d402583e21b641e89691080a26c42ab96670d420d6432c401f801626fa00bc38d2d15002e00284bb004e007c012801707a20f4c09081570016227c45d8895015a1f1445f808d046602cc45881332d8222d2099d40305422272059c4c30009023644a8861011a009c00f8025002e02c426188b0811b218444a808d0fee1e843f8871503d6597445693ef113902b63f588bf011b1b649d1400b82ae001425d800b11da079404687eb097655144e4408d800a12ec0ab800b11da04843eb947d0976272434083590db207940a994892b9e397409996330a361f3c40e95ea801700140ab800b02da023405981850e1e130c4788881135602b405880fe830b02cc0a984d311e25aec440817b015a1bea0b6c00b011a01dc440408d801600140a9863703825b1436d81ef0f8e26d4150891b2c360efa005c00502a6048431b868107a21b640f8808d001606140e081712a8a1fbc3f587f70fb2209c96887a128fa54e432a8659091201442ab816d080a12142b1965f255e4dec9fa41c186620d5c0fe843e830b01aca35833103fa210a046c08d02ae048400281f102a6134caa281c10fde1df43f58865038a061437d80db01b2239cb4b88d0830b05d40c288dd262e54f415893cb11b107161d183a9115a23420e0c1f12a8a1fbc3ec947d091612243fb86d902a6134c0bd81c12ade59bc1d183a5075222b421f890702c6240a0e0c1f12a8a1fbc3ec953909861a040e0884b06b2014c0f88153078e5234ae78e5d0272146c0b695130c5907060f895450fde1f64a9c80530fe21c5436c868112be036c05892590382573c0b68e5c8383059c081416d8a365394401408d82a6055c0908005097652f446a808d126a21b449d86d9134255ba046c12102ae23540a981e5127632b436c8853297a001434083c70f8e24c4046948d2b9e397409c81330976182c28d89350c5a544cab74157898e0012090c15709a60014013801f004a005c26384c30976225445f88b1117607acaa2834b02f61fac456843f0f8a22741d482a710c2036405886fb280638ac0909527118d055e0a983510c6e00140ab843f0db607bc74081c1285e0d44394882702da0bec32a41c183de1b6c1a883bb0f3e1fcc26384df11e1055e00284c7000a0a9c0ab813b10ca23c436c815306a2060603b936082af0a9c059815306a2134c0b687290fde) (ReplayFast.packedGroup 6 0xc344ed838b12d90c362528209041a0c3415584ff04f217ec2ff8d99066212a227fc6e103ee042405284ff07162ee443844ff82122ee4447430d855a042413d82af055a25e410485010a1e0834063830d04f11296156897904121404287820d133a264436982e504f20b7c155830d898a16e216fc10904f608241058873055e03640fa85fb0bfe138c964935483530b7c0ab82ad0352237c4ae8991055a267436986630412083417282790b1e525c41d8795277212f44c642e58212029406396a110e506a60d486d5061a1e6440f82e4878f04241e3896c87a30824105942a861b0ce49cd95a685cb1b5416f81570212082410682e50d22163c13c80a5267a25b447780c7078d0b96331933d12d90b7e0ab82ad033625e416f817912ba4ca44b642df855a055c0cd8979061a0b7c3cf883b2762264417286d303d64e3a172c209041a25744c886630da6360c264869085bf1fcc1568157033625e418682df28aa264216fc735041e082410693b10f32207c193896d1b06361c05282790b1e1a4c183892d05ca0b7c83d43c7975a21fa1d1c10904f608241068d0104f10c9e9d88799103e1b540bc8209041a56b42648d30861b0ab40ab82e7833625e4156899d03534cf44ed4157855a0424107820d02ae0dfc1be83270cba05d40d4899d12b2273419d821d05ce12bc3f1877d02b22712173c1a9064e2564156899d0676083c106837d031623ec0ba820905ce09e4052830d07260f444a1430d83d250741db41ad8e6a06b2173c36703520c9c4ac820f041a0df40c588fb080e042410e82ad0412082c13a82e72196417c7b2930117421404287803709fe16e44d782ab0162223a173c1a9055a2674107820d06fa062c47d8393078e250a0d4c20f041a0df40c58327055a0b9c1d181a911be0cec107820d06fa062c15688df1b3223ba15bc437007252ea0d4c109055a083c106837d03160b9c19383a3043a0dfc32e815706ce0824105839703520c3413c84a5056e41648318f4d2602141c3b0870b20c200e427f42b7841e082c106850d1ec23d7c7b48579011e0adc79b450d872e0e6408480370a0e16c427f89950e16170c368874b1b5e205c2f545078a02143c4bf85b901620aac43944ff821209ec105820d086616c415780f9299e02e404490ce894b001428985010a1e1424b21430d84ea055c10782090416083483490df21aa0c348848579011e0adc7f841a9855a0e5c1cc8327041e08341be818b074608242c7868b04f212940d48133055603244ca859912fd1296105820d21ad06a6104820b035241aa186c0050a2614042878509061906a62b98209041a163c13c80a5041e082c29281a921c10c3622396188353055c156898d09a2083c106837d02ea0dfc32e836702120c3425687e70e6e06a415b803b02460374109966f0a710c3630a8db106190e8e4a3839711ad0b9e15681090746087417343a3841e08341be818b06fe197419381570412251c4a784a511ad0b9e105820920be083c86c83a305ce43e2252c1e92cd213249f143a3841e08341be818b04120e8c18388d28747082c104905f041a432c107837d0316055c1b383a321ee132c22290f121da4c049758d4c874708241568157041e08341be858f04f202940ba83a3131a1b54b0a43a384120ab4106858f04f20294b3483a3014a36244c843a3841a082c865836702121cbc96887df26f64ac4422843521d90ab615382ac864f083c105820d06fe0df435c953a855b042419382a9055a223ca0489e2855b12941548327074622140fa85010a1215ac369820f0412082c10685431d660ab449f838f073225c4a0588f2855b08241ad89df1186255415694868747129419381090412082c27f85070a863acc1d1835b10de222c42f821d0ac61dea283c2a91a5113fe08486d3280d13262c78e46894b007400a807e881f0824105820d219608ec83743a3841e0834435838f073221c4a0588628667083c106840e864f21fc45e80770552276c4eb887f003a00544e986d100fe22f40f68d290412082c75983310ac649ac4de410982121434193829f13210c9e1d1833302120c9c28689b309aa0a8443f80db03e60a8c4e986df273e1e7c3cb879d0e2e1f2c27f43338a1a12940848327066625b4283899107160e244ed88ef05421324288450d82120a8428644ff902a13fa286c109064e141c28685c5094a082410581f70dc2138c3fb87a1255e0cc41ff8eb28b8b129428085090c0615aa286c873130a266436c87b70fe220549c0850c8b27158c2f845438412082cab945118546121a286c2a31329141e14f810889ff041c1078209041608342e0845d2c4a4ebc9d385f10796155c28c855b048641dc82d85430c22184c3fe44a582120a8c25244df9ed638147ac44a582120a8425244ab8412082c96244a98952082410590e70412082caa644a98412082c2ab90e70482091c83244a59a5200741058209002a01fc5e7448b841e082410590dd20fe08f48c4448981b6521223cc8ef071225b222dc87310e20e24431443f83ee4f6a21ec1f312910cce107820d06fa0dfc0ea86bb0665104e2fd8450881b57fcb008e8a86a33d8c7a7823b1d250d2e0ed829c86930d4cb11432781ea177c199410992320424467832706a22424104820d0dc20d24494834b0b5e2414206827886930d4448486e10212))) (q (q (ReplayFast.packedGroup 6 0x4cc2e9810907520b7c0d4827f05520aac46f82e710e603644c488a91332054ca7741a985be055c107820d0266174c4b688ef12a626441c681a9127109fe16f8157041e083409985d305ca09fc4b88955132a0e3449f81a986b606a213fc2df05ca055c07f820f041a04cc2e981090412008c00a85c3064e25741b4833308b60ab413f94d70b1e155c13c8cbf09150cce084827b2ce90c9e36e82df05ca06b40ab820f041a04cc2e98109054e0c9ca02886e864f0074104820b002a01fc694832710e20e34759835b10d50c9e36e940502110b9646f88f3054e1b7444988f510c65a9447442df841e083409985d302ae11e416f8d9906aa23d216fc20d0266055c10785d307120f8416f427f854e0b920e0d39b25a60a220d6c1f703ea07ac46f82a710c5055e106810904120f8c0e0899111de055c43f82ab13a6170c36f81ad014a09e42c793be835b083c10681330ba6434c4b6415783820f8c4c888ef035a26a4107820d0266174c4b680ff0212082410580f9016256cc7b2827904fe16bc4e98157274106b610781e9041a04cc2e9896d02f208242db8279014a032443f81ad0f3e35dc36d89d685cf25740bc88de83830f8c099810904f6082410681c1055e16bc13c84c32b6507061f182ab0382163c99e82e58212237c4ca81eb1335070615582090a02082c284820d04f204442b595728353083c104830281ff03fc15480ff041a007400a82a70352274c03f82e513ae34a42b18ee4835303fc107820d0266174c08482a705ce25c443885c30dba4bd496881a910225abc0e042e7803a005403f82090a02082c284820d05ca3b2475a8edd047a15ac19942e5841214041058509041a15ac83b41c181fe0a9c104820d04f2112cad941a9803a0824105820d002a41d4868823b00fe3b8a07fc10904f60824011820b041a005407f88df132207ac0d482af055a26542e194d727b6155c2c7907704f232fc0888ee28353266436c813302120aac4398209041a16bc13c80a5283626142ea86e32b6611dc0e08557131253c445440ff81fe083c10681330ba6042410481a9071223bc0fb86e105ca0aac2d7845b04f20294ad9941b11ca11dc08480d90412082c106810520ea434438a82390f3a0efa172c0ff03520e24084827b0412008c105820d002a0abc15688f305ca163c13c8cbf02224344771823b20e90b9608485c3087e23ba0d4c20d041241bc10590cb0a0214240d4823d0ad644e2156c2ad026506a6106820902661a042f182ab0b5e09e489d95b30866139c40487ad041a082483794c7226503fe107820d0266174c4b6820f041a04cc2e988db03522574084827b055e083c10681330ba6042443880d911b607ac10485af04f2029416f879f0e2e03fc03b88a285bf59744ba41a9841e083409985d312ba042415581a912e10ab62db83a28353170c0f584e129ae36643f582411551055e3ce88150f3e1c5c0848209041a577c26494ea826704cc16f81a902ae0ab4172819b12f20b9c15581090746163c193895d132a170c36883b725e6514a1dbc0f9086626440f58b5d2a924ef45eb80351a5e1f02193c3a30b1e4ec43cc881f0daa1a443308663097225a2173c2ad02ae0b9c172c2df05ca131447d42e585be055c15682e5098a25e2172c2df0266055c15682ab0746163c17284c1064e25744b4896d0cc207dc9f1432785560c9caf1899103e222a2193c6630746163c193899513221b44a1943278746163c9f142e5855a0aac1d1858f0212237c47985c311de07dcb04413385be055c156810904f6082410682af07a616c44bc8279014a04cc46f88fb10c61b5406c81f306721e7c38b80ff00ee224a099c157021209ec15682af05be0f4c104820d0b6209e405289790bc610cc0d4813305ca223c06c8327076e03fc20783d117ae495c27343b7855a267410782090e2a1e741db8331068e0c044a1432782120b9444780d902ae0ab4099827b055e0b7c1e98209041a16c413c80a512f20c9c07f87110e6236244ed432785ca223c03b88ca85cb0ab40ab82df05ca21cc193807711510c9e084887301b22574099820904f6083415785b104f2029407f87110e6259da172c2ad0266055c084827b055e0b7c1e98209041a16c413c80a512f210cc0d493b12cd21e7c38b832710e2036407f840f0af2023c5eb86f904b90b7e0d48157055a0824280850f041a12941e3899d12fe0b7c15589950b72166413c811109550b7e156897f133a042413d8209041a0abc254897913221b4c16f82e504f112a6104820b21e6426c11e91ed0bf647bc21a91d0878f12940d48157078e0ab4084827b055e082410685010a1e16e413c80c712f212a41568979135e258419388e28953082410591ef21e6426c21c823b1f46044478443c7894a06a40ab82ab09fe0f1c13a85fb09521b844ed44ff82ae0f1c36a81570352129415582750bf612a608482090416083496484a909160cc427f80890a0e41d4832909b04fa0da4a4288708a0f122c105820d0a0e08f486890f321863fba283d1ed22a6430c82544ff8412082c26f44a5894a141c0ab85ff078f082410682ab04f20f1c27f89da878f02941e384ff89fe4cf2283c2ad0412008c1068015133a12942ff8279197e264436982e4894b0ab4084827b04121404287820d055e16e4186c11304f106a60ab81a9094a) (ReplayFast.packedGroup 6 0x203ca7c8cf283070774989803d079209cc07181d90f4a07446b581830e6e13bc6d98e73024a592a277c1dd01c609cc1e481d90f4a060c39b87af0e4a4c4c01e84ef1b5638040d38cd289df017c09281472c96069c6d041838306337c6678cd719621236305929683b3211c4248cd683a3077498980e304e600f402f86bd0d6a07440ec84d703661a642bc84cb0e6e211c21987a50f5e1c94386848d034e051c0039654891b1f3c3d8851d007a060c02f8c951c1a37dc70a8e01173a02242b8860b024a591c93c96332a561234af281450d9e1a0c0f2819d040611542774579997a337c6678cc71aca4be42bc41dd84e2077417f827307f220a40e881d903661fd402f86bd0d6a135c34c84cb08660ff42288d6b0c7a1b0c09085270f4a1ebc3d58725101e212c6488147109a32f46798df31b420144b25484d834e341ca7c8cfe9097017c6938d391b5a34fa31ece150c7a350a361cdf11a5a33dc71a8d171c51077629786bd03b2086400780110026011413982690706077231ecdcd1d0e3434b078db683bb0774209d3b505464cda0eec1d103b206cc35e81dd0d6a1b0c26b84d90d32132c1b0832f05a21414285856b08620ff420943138c7a0c4a421c7ad024120a61e483cb1c31017e414805f1ae6385417b8d429053017c4148d5305fa349a414c05f05f20bec688454780720f6a15bd25d04ef1a2c93b405f80be210c6e6805f05aa1af40ec84d709b209dc134838310524e2429782190fea003c0088013008a151c1688e4d0a16350c73b8d0d1b6e337c71d83cb00a210c409281a72c96395c38282b6905309a413b805f10524c4c01a81a71096038c73b8db719be38ec1e78125040a021c39b938b108d212e16a94cb1b6e38ec6698e869053017c41445798a3a4d1a13bce1500bf212c98982fb109a33cc1378da1040a212c98982fb109a33cc13b8e0d1c02182c1e780e3030615e494b87a500be32f44238df080bf212c98982fb1c02182c1e780e305aa4e646f884f9004e017c6f9484d90964c4c17d8e01024a182c1e780e30a36060c16a803504d2368410280870af21fe43a087a50dee1cdc65e94cb1be22124706457989ae13642b985791c1a12946fb484b85aa14bc10c800f0a8e01149c487f510960bec7008cbd1be233cc6f983cf024a149c02883db0f4a592c1348da090970b542978219008a4e243fa8d271a5a338c29383db0f52201c42582731a7d212e293868b08760894b268d18905b20b410c484390860b8c1708d429087349c1748e14905b003c95f482984e2343240bc2e92691202e12580e290030ff46ef47f58fea00f40198ca68feb34b40178cc28fcf0ff46b1454789b2151c1f847e38bf64bfa3e3c24901c51f0e28e87b5807a1ed23e0c03d028e4be41eb47a38c16359a3c1c62d09e64a6a3bdc2e92c251dae93e803d16c11d8631b86d72d7d1ce60a9948a8e6f013c02884ee8e23182c71446f981b64ff2373c247048a3c7a1e8cde307a11b2641b8e03047a3542355d3e114fa0e2c53f46a780224b3a34dc04128691a4e0f8813b28b2515a348c60d0a421a2c2b9862d103a496c3b88d0e8d1f14ac5b5467da83e0b4a33ac5c31eb919a63ca92b08ccb1b742f8465781b24da20cbc1970cfa555232ad0a305d241ea310c0f3005118560bd81eb2cc5184e15194c88c1f53a41f445d9824a1252145c5cd051517462c484a88b8b152cb084005800a51d22a1c005183d14e600295ba8a2b00149ee4513800a19d20c8c0050321096600282588a230014a08450f800a4f32286c0051481142600293c48a0f00147174501800a51da27fc0052615132600285d08983001496544ab800a4932014c005005112a60028514894b1114a52448b8b9a4b9a23cc439087643ea23bc23d2409116e11e9234884f158cb38440f8a460f621f1c1230c1a34721f0d0772bda3ad21e9c1ef0d9104ce099845087a320dc6b482411a9d0f1e0eb925285cb07ac17243b78daa56b21d1c5c32d350dae1d98996866707dc95943278a5638c2188c1f72c9d0ae60ad82b8861f1b84ad441098bae109a076c00504f6042407642e7874e4bba172c6d328650b7e1cc951084ff1704a8441ad86ae54820d4c20529c505661c395c882af03ccad84133898210c200ac133098e005207fc7b31f0103ae07592608193054ca234023a5761dac1874015841e083409985d302120ea410580ff02ae06a400a82a7004625b4477887f06d60da40f3821d01b235e44eb87391179008e01181ad099e005415381590352055c07f820f041a04cc2e98109075225c4442836b06d203644ef87391185008e00a82a7041a042410485c3004609e40528e2b10c6535c2b1888a804704242e181ad05c9005616f8157041e083409985d3132206b40ac8995021208241738279014a0054064827e802b082410681ad05ce09e408485c311be008c10580152b6632fca6b81110aae2f3a173c1090b860b962c793da855b0cec6cc427f9c56116a0acc1a902ae03fc107820d0266174c08482a90556116c13f847902b2236c1b4821d06761fd43cd87970efa4b4418886a5108105660848389043a0cec3fa879b0efa05644b2427f8556082410681330b5e09e4ad984330552178c0d4815701fe083c2e986810212082c46f895d06d20e3410e90df20b6139c405874d1a9a436a0d4c20f041a)) (q (ReplayFast.packedGroup 6 0x205a478c1d3014612aa0cac1d3032a186419748ef86f204bc1694195832a064c33f48ed875e12ac014805f025e0cba0afc15f00bd23ae0c886c291d31b3c31b88e781ca29b2472c30726a60b4a471c34117cd159628e8e490ac9238610e8ab090a3113442848df807a3cd246ed65711ba0d1c1a78ad091bb28cc1ac83551541236e9b88f5891b3433411e9142835b054c0d648d7875a017a46acf111e0e3aa4a808eea91a71ac46dd48d1865a0cbc17f8364919f0cb4ad7832e919b090c86540278796474489b91ed205247c488f802722d9232e2558362919343a475e40278ae6009a463c4b30861230e1ac8353166d22fe1d784a910e2115cab048bd99a22b3245bc8b71f4122ee04e802891734b54a8148b5916a47ea45bc43920f122d68eb902d03a245ca458d0f71e1e090c8fb48afa3423e3421d919a915b1ebc1ed48a98a8a1912452c6ab1511228e37186989143115c183489f990231bc60c940d172521565198aa328ca2efa19fd4a7254a0cfc56247e790aa1f9c179904e913b07b4506489990e20cba44ac58d0951224e36b865891231b643678c868a57149c2959583218d21ee54b940115c9060e1d680e3030621ea446c6b91119223e624957d02e21ca43f79292911b1634438488b95e604ec5aa488989ea19fa0afc01902bd221609d93ba883f107c930486b90d628ca440c065045d21fe43880e290fb15f443dc6770951121624281fe90f307c44f94877a472193c91a4875ab1e4112439cf411e9210d47a148718c861904254486f8c722aba436c58701c5057e010815e90d72a9c5e48cad179921a653b8a7105be284222fc45f25a9219e6f3814690b33b3487690d91fd6216487c48658b423ef2013c60d004d218e1e583cd23b5218679f8f9f1f523dfc662885fa666048242ec5512c05216e10d883708ae0c9427a84a8896f132c28984b690b300cc31e4857836206bc02f48558fce3f82429cecb06c921460af805e909f14f4877484da3460bf480a47dd8fba47c2425c2f5214520a698694ce902f144c3a6480b8b9a513a400c09f00bd1fd601a87230e164dba3f3c2f105ea42fa3f2c2d5059d169631c85a48fc7533cb2587048e1304940d380350e1202ea3eec2fd20511f2622b82ce8f8f0804101820520ca09a486847a396f230c46068be08e9b161c218437b86f6099a20bc571079a148430584168e6f19c40cc41d981120762388c1930d97063c01446c3813e10ba35ec7c928a904c60ad81308b4b08741a185a48cab5acc32a8fd88cf3108c33c963f08e503b6076829c80cb0194030805e8d6b075496a924b0bae11c234dc2a706c51a3e293935e8c970ba4662463d8fca4be4090461783f64d4a2eec2fd27a9014e02994348bb3014c34d45c580a6171227ac0532b451366029968089af014cb3944cd80a61772252c05324d9125e0299576892b014ca21449380a64bf222bc0530c2d115602993fe889b014c983429b80a60a6a0f0c0532631060e02992a881c7014c365405f80a60782001c007000602e202ac3571b31014e0c180550806038c28e83fb07fe38fc64c806b00be133469a803d0d6a0f6c7348e5b0f4a1ebc3d5860b024a1bb43e78725101e124cb1981472c6e57ac24c817b03ca05c439387df0df64ac402984571005105e3fc92808307060c71141dda97e36ba0ecd365006e52fa0c1c3ff00ab060c0ec8d5903060764655805519ce07743f380e283bb34441e4802d191e017c39b851d0d7a0594361843307b635cc6b387a50f5e1eac3d181250f621f3c392880f2bca54ac24a862d028e592c325817b0cc2352c6b58d5f01121bac27a8203082e115424b41d983b234b40ee80550306113467b8e3b1c5214a409287c709b2135c2528e1f079a017c1fc8e1900a22caa226c44d19ee38d402f93650e961c2c3918525006238a41e781250bb2387c5958d2300da05122ecc4411c45113602f84d719ee38d471d92e11c524d9438881250e92371440787dc83bb330c02a8ca100be077464d8849198e340c66b405580aa332c6678cdf0c16330c0c18cab00be1a3c65e868b089a335a02ac5d9030618f407180550492358a02ac1830bb218f4071844b0fea015412486c380be135c6ac851d108e35cc6b387af0f561e8c0928725101e18b43ed81468d7b017c6ac851d26ae359a31ec7e70c7a0ff471146b580be4d5c72d463d87fa017c11d8d8d0a921f8c73181dd130517662ec8183198e357c727824907fa038a2ecc4d709b22ba22bcc28d04f113be27e856a83bb1ebc3a68d4c83b3017c9ea41d18a4e205a0c1c18303a237840c181d11bd6182c65b805f1baa347c3fa8527258e048409287a50f564c7c3e7880f2a5618b436781d907be34cc121825683b3135c02f818303a237ac3058dd50a4e32dc3fa81210f56203c31686811a3e04943d78725028e066c26587a50f9e176433092c70d9e05eca95931f02ca1bb46498dd71002038c2028d1b088211546ec41d183a2202c1fe81d900be34d47348e5b2bf6388a0ecc1d102ce4c4c1fe8d3483a309c46508ca7199e330c3fa8cdf02421ebc3928d651979060e0e8818304e61b0c71d41d1830609cc0ee931301c61af435a87f51c6a37c434c8e3b0a321a2c0e8844b1c45074602f84d70996066c22c8e28830709c40ee80e3262609cc0c18ca11a1a341c67f88470f56) (q (ReplayFast.packedGroup 6 0x26ee15780150b6a16ac43883071da60b0c27f85550a8526d62d795b50c0d23ae8be864b206d223e44789ad15e522eead080288baf30d45be8c45281a2ffa0cac2510ac61d544158892806f0d9408a810d006e01f403d801506c622ec1834037806e044413c403780fa01ec00a81150222096403e807b002a043408a8365151200a416a83630616163c08882ab07f6100c536819508da58ec2eb88eb0b76555c4dd823300be569428b8319006e426c5938c432b2d06561b28363032a0c1c18d89b4832b29b403e807b002a043408a836506c60aac37489c305424edc183831b032a13d42f04a6daafa100c03e807b021a04541b283630556005421982d50b1e130c1838ed30dd20afc0ca85bb155e29b484d4aaf964e4f6cacb4aab9fde412c11e8fe0955326249188fc50e12412a0e2c1c5175e2c2c1cb8bc2953f198430a4a8992860c1a53ed07102564292536cd852a0919567ea8654838b07146178399165907161c981c494d3361488a4a418a660c1c161932693cf459c15d91d2806f4f54a828b271ea600dc10987450e921dc440789e722fe0aec90949e7847a158c86d94ab2205236e4f388da9413574c59b49e7a7aa44524f2c9a90425196e1618306832b0c644a1831b00be00a427a819501c513c632d84f111b5196e88a8d8507aa41d432d90b293c7350423748bb8632250c45d805e89e34f549089203228213c481a49e187da107425449df83a625ea37cc3bf1b321e5c9688a5917021be462a49dd89fa19f24edc0cf0d69042e0ea810b0bb1276617b8d4c93af1b04446487590ea28ca4eac2d12aca12924e2c03d26b5017642e93b700ba4bdc0714943825a250a0a7c6d7049a1d54415814e835b31946158add035a316a46bc34117e921d61ac89c490e721cc43a8439087640ca1a6c34d11ad274e2c1842891af2a8c1a98bae859b04bc09688d70599273e2c1842e866b0cd455a4913a14e38947ac434d869a0d1c562486d8dca244a2c1c58310d926f6abc89bc939b04ec0b748298ae620a24e5cadd18be319c16f8b3e939342343f39684938f07e49a9429b899a545c14d44098e5210224e2c343153d270e27c94dc935300fc4d449c19ec21ecc86f487f875e21fa4dfc35306762ada4dec7e901c526ee11995c0937316a443889b4936f4f5485f93d520fe42ec7f094f52666192a4dac23309b126ce36b92e486eb0dd4a7382d2936337b46e549af9b46314a4d6ca852b222b3a4d5cd8511bf00e446f49a9806e00ec7a049a5831624a24d1cd412c8a53224d0c6c10d76186c28347f5834e1fd2277c50509dd075e0fc81b303ae1364444499f8d562b4a4cec50708e126663c9839a932f2cfc6158c5f2a82319a4cacb3f0ac62d02467c6b9119d223e1e9888f18a1264e438850e8373142c0dc499180264c6a4c6c56314b9262698a85632139142618b84570a11215642a8bbd02a62a8a4c2d08b1e9e10dc8434983857e0dfa4bfc2f91b0925ee0e581b28d230b8c34848b3887622ca19ec1ef067925e600a82588c7b00f431e46778072334a163c677058d224636b88908cf3175c33c48ef8c3223ba0f0c21b03c117ae36885ea92ef149c65949758066592205fc343017d25ce36b9478916715cc459433d8b860cf221fc5c1087d25c636b938092df0eacb0b4501aaa614024b6c46f00cd25ae0d881af0bb114262d680150a1213242aa496986c61a9c00a80432646232c468496786b229524b2c2f705f240824b1c0f700bd2196219886492c342b48de4957a24a46842b9859e912b005444a47e78fce5252463c8c708a110c622884b9086122160f2888492ab25544ab8395072e2c3a159cc4d18961b3cabe8acd18762de46258bfb18622ccc626863702a60ea4159428ba5a21f14145940104aa101c2c6495f885210ac2818019257d25761aa83531535256e1aa835315cd22f645e835306b2312a4accc59185242dc56d4957976a0e64599495596b231341c98bd092a72de46188bfb281a31024a8c6d918a5253e6418c71172a503460d45d18ba2038a287d5530a1d25365658ab9151a5034563494b96c62e945d9940d17611676942859c928f543c26e87ef0fd61ca43e2946b151a5004563494591d6017a4a1c12f00bd249e4939596858f0b1c1bf493f9a462da494a493b9dfa10ec781493998c24c54a878c2c924f564c49348e391c62b4a49ac93512722ed41c68bfa927338f41c98ba8926b2ccc71e8b2492671b54b2042b38cc60aca498c223114112d625a84ca82db05b45d2415982b250ea0c8c19109952256264889483b310e40ec492f83e22b12496c92b1d3210d474f492b887610dc7904929813a099a493cbf7165a0e4461749238da64dac27142e587220b9248fc09f0855247603292be923715a42544889831a22220f4c1e9077d24660338404922f0d1c1aa8a32922b19cc45149138ce2038a159c179056522260eb83c703162222488c911048a08fc82f49119d7208e4766490da3de3e8c21d91d09217242c486909f121f0914786490d848e092c75c490ba33e42141248efa92132424786823f21e9242612582411d99009e01391dc8b3f148cac2859e920f4b8c77e41dd806e0772482d4c10425240e10d823103c320dc0f049018c0e4ad49f948ff8d5e1aec30348fda3aa23ee78388f7848643b247ad0e504863bf2479d2bf0032) (ReplayFast.packedGroup 6 0x30b45628a490da653c20e2c567054615a42fb80150c020aa40e2883f117e0b7c8dd88bd11ba17ec1fc86031752261c77f82711f7a132c20383050cf224420e2c3b905be17ec15486010c06178c5d48eff04e209a4ac681c512ad0ee616f82a90bf60fe42b485670c0217dc30180150bc62ea477f827104d20854ac68957124e060c35c82c485bf0aa416f88bd0ace0a8c2b485f7002a1804154883f117e23742fd86031752261c1dc827108a2101c20e830512230ac4454c8a906a6230c1ac8bff05b2314a454cb2b0d562d7499e8ad30d7a29fa1dcc83f11ba261c48842df886617ec15182a90ad2159c30085f70c06155c00a85e311520ee4138826908a2130c4ea895712aa3664a9682df250e18c431b86390b0622fc5ef42df9466314c16f8b36915310cc2fd82a90ad2159c30085f70c06155c00a85e31dfe09c41348451098627544ab830508ae12a44548583130e18c45d8c6ab2b2e4a1c0734bad83ce27ea43ac1f503d627a219ac33510e9206e25c881a975300542868698974b366456d42c5aaba0dfc16283830052074c0ea8068974346ac77e8249210d2e56151806696f33c0c8758243238d125e24b80d096d70054260932e96c3149464f821292cf2d841a9896696c327cc1aa89fe96bb256c563491192222ab607383590d551e0655d8ad7155a1e04540426584ca12a2597c04526411676291859d07b52cae4ae8a8c95ab09c41844ac380ee2b524b0c68b08b122964b091a68d571aac4528ad307122b0a4abc957233527560e78cef1b3a37a44598cb481cf574c07349bf80362752471c9bf11c52c7e2c4867e95df078448e48a9895222a42c14ae99d263e641248f4e91eb567c4b688f5127610ec12190ea95cf50949584aaf88e203cc9da4aa9969e20fc544c87106590a762ef80f5053929b69fb84a892db25b4746824b047e3db2520c07714b128262fd86031f79279647a91aa93bb3a7c1258fcc93ab00640cc8064937721c4194451d8a3a148c8e3499fa25a3b6c12190c892db3e6474982431ec518be4a182d28c5301dc0f6937689d318bc274862892d725b49a2461f8c3e1fe21a8c43b06a125a6b2b834f15f12136426908492a7250c1684335acae0d3c19a49478756185c0d989d503aa1ad42364935871a0e6461049018d8e541244ac50708d5223ea828f53269a1b1c3fac7f50f220e6a43dcf4d034e3f4a3eec3d513cd1f2e72e8c2480b71f7402d45ada3de10ec7d143bb964e16b42b180e6835b25241df9437190906468e8913723de19dc7d1414f97520e2c5e840e794122ffc1c88c5280bb5694365837c80b700dc021805b022a0d94138807b12f2100c10b82ff05aa0d8c1fd8117021a0aac134827304220824198806b00ba58341198471032200840ad8d9b098610ac7de888d01ce053a0c8c4bb00f608240218029022e0434119847104e609a4b06811504e225e42018191111d053e0d688d104360eec616814f18490eee6cc86df12b10646abe82d50542045c08a810d00d6130c0738fbd080e027c527805f0d32052c3668191129a175ca328952832336641df879b0f3e1ca43e5817110f5039e08b82ab01f22aa202ec0370086016c08a836504e201ec4bc8403042e0bfc1b183fb0542045c08682ab04d209cc10483310dd2039c01484ab0262366c0c7819100ba1144b328407133a223c5939597112a3664a9b81c328a22cba073c117022a043403d897908060a8415595a50776039c0a58895111f009c8f743bbac6a55f403584cb08a25114203809f00be052c44a888f0776251c15943bb9b321b7c1dd489580d6565c1878d9926c2267a02dc03704d2010c139932300fe016c02c836306ca25a417f93ed055e100c40bc3ff11a500de01b87dd875e0d8a01bc3ff006d1be622884b10e991abe6058c2f07122d0a334c38b182d184eafb89dd2989181e5fd838f189917f64db91148beb426c9ea91d08b5b2c9c2b195d283b307648fb45a79b3224d20ecd1e51f4a076484f4509980e30ac1c58c6689eb36144f294b51ea64d34b2a8089240a08f487d445b88b6443a278c6d31ca50f4e17c95c282171f7484d403786ca100c0858363006e1a9c00a83fb09e213d41e98041094e12acb3285088b1b1634614450984d6129c47f88d3002a14cc26485550a1222522c6cc050716318a284c0410d4e25ac67443d386c60f4c7de8279060e0afc30943d38a660d8c198806b07a6005413c830704aa0b0c15f84c92992181c23586cd0a1229246148e531845142618886f887a70d8c46986a708a212e448086b31da6155428443bbaafa0acc1dd83d30f3e2bdc577866915051426520827889eb0a8c08544f182160fec2fe85f506c600542d385ad10e21424183410b8806205c27a83fb006e0abca30836313221a9c00a85330a3e13c432d8ed3060e042c27f84bb098e0c6418d82bf0d5e1554215819903fe017c254828f0b1913c637484f50a3e14cc40b810b87f600dc157946104f60d8c16a86a7002a3b4c183831b058613fc2aa80e3095226f42c4810b09e1205e26186e907f613d42998037055e0d8c353801528c20c1c769831b058613fc0718555102e12a4228858902170d140e6810a89eb0fec01b82af28c209ec1b182d50d4e005413a826d137635241838ed306360b0c53686e909ea16e428b84f094db16cc29c84ff0aa9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54a61848707e60d8423982c90a0d0cde2a3829f054e0eac16283fd0b5216dc2d98681006e005413982750b1e121c1b088710976131c34a84d90b765674283861b062e0cdc4a396290d8e55cc9ed84f5071a301a19bc3370e6f55cc2068ca111b632c219bd5730f262c345878b0715fe281419b8b108d8f296462f8adb18b25a9c6304547858a0d92193cd99179a31c45b242c587fa16dc340803704e609d416a82c518360eac1d983c1054e0f0c14f835b0976131c2438737060e0fcc229832709ae118436395730f260e7c3c687910f1e1bb439187ad0e924914206854716e624f493c882321510c9e08e80212bee0c9c363c9472ae613d620686c709ea069c5ed88c92d1a3f8a193d573248a1e4c1cf878d0f221bb439187ad028e2dcc19383da8f27103436393d50f250b1601b801504da09cc13a83ad058e19cc29c80470d2e07841624c1b983609cc32d83629837005429c86970d2a07841fe85a90b6e16cc13683f306c6323c43882330aa917160d38fe48a9f0ec460d44cd8a9e17142668c1a996707b4b354bbd9b862ef2658c4371191306e1d58c1a995701dca7f4ca785ee0be481e4ca1927a0bec9a64c9f83c2178264dcecf047a3c6264ccc990353361485c90b3217e41d430585270351326685390fd04763c5264acc0916820e446344c93969e077c6e781f914c2017a4dcc3af0b6626e2648c08712e9323e157829d090d320e5688afd072e2a1a60dc1df055d2e7e1e483cf2415181e24a92fe867b2ed45cf8b65154a0cf45e6437980be0de44a940ed81da0aba0a7c14f0c0e0e541c38c1a935726ac4a4414f829e2ed2640cc5f084e3182638c5c32c0d31be2b192bc9757158c4b94941a9a623ba162c5c5058924f68578f1d0476440a189cbcd14622c444a08bd5175624f41894c658ac65962477c231110223bc0f04bdb9d8e4314121906a936f02c408149aba71a17b2447cfe505f643122a3c3270a8d1e4e4808437034e3f7a1ebc4f5111e26ac1eb87a50f5e496c376879318ca4264980906e91b70bdc17c8f4b269a10dc82345fdaaca228201bc5fd04e600da2fec3ff0bf9184e8ef823d21dd17f6201861300b60a7c1e186a7184201ac00a827304ea0cc42fe85b7136e14e425d86952bee078446d49b788061a9c0358505276e12ecafb88db8216236c42a4947932a2c045058b3f2cb22cf22fec40307f6184c02d829f07860f044c88c21061609b41398275136e270c9db81b90bfa251c8d982d0936f100c309830b04da09cc13a8433088a042c5ed8317136e31ba2fec6550bf9184e1398613006f0a9c01b461387fe184a637d1d118c745048bd8c6f24052fbe6348bef15c2297ca338c6298df04ac9054c5b897219fc1b38c5a98cb0e6c43d92a31fba1fd47aa4c5b9f5e40d43fac1a70fe9184e02d829f293a1a9c4c8827306c20b5413682750806316c1838c650c26236a632c2d5060e2f6c309d5f70976184a62dc40300b60a7ca4e827306c209d421982d5088a2f6e27a909b214e26ac1eb87af0e4a42fc55590b91aca3d625b9cfed0aea40c227acd85269e541429484f4964b2dcc10e8bda8d872d641c78b24859f15fc36142cd859a0b3a610c35b00b525162bf846312890f4e2b1921282170f4c0854c1f96222f541c88baa87a70f4c85f82fb1fc10dde050837704cd13c66118a49158a30bc03b84f0983310dc21d922a982329c40588b56981b0d54543448b98522e0452c848b18a9260e6148c11167919ee33d898296bb132ca0f89268b0f161c912495b92b630d41ac8b5c8e6f086c41b8231045e22040f0801900361cda5b0c57116c12fd623d92b494db15cc2b8913488ab1b6493786d90ca10b765f392fa85b70b6c17a82dd200d0b6e81782db22e9099622a826514d92f9e01e80331d512f86260869894db115453645818a0616025efc2c313752f5e0c692f6978709cc7594bbd88c6017a5d9c43923ad213e29d884e96f330bc6cc8c62963f0ddc58f499f9e62090476b49578882132a221c4430b064ae2478c1db11e2255610a8046927739943458dfa921332e466d868b19a923d643291ba915324ec749488d80724bea2f9c57325f50ed604d842e838b0aac0e282a905462ecc139826904e223d446e88bd042e17cc4cf847b0bf20fcc40583b51211202e99782df16d50ed64b391bb107e255c45e88dd002a0c14158888d080e22a425e895512b60ed4405895c92ab175c1ac894c911b22342aa88d112aa074c25b499fa37620fc46e821512ae22f446989b51f7a0ca42878955080e0ac42658425115117ce41f88dd042a255c2408451098a130c46984070652234428782b103a617cc45448f5976609cc1388269038a23d42f18b7912da27944cf8bbb8a4600e49468bb9a50a4a3a5d9c1c51d6526d637189b49753011c265842500512cae0ed88f093ab026c02f434facae2a8c1a78ade930f228c25d8a4e92f74c44a0f891e92af20fc4c388dc92ab0cb40e9897b0659206e40d845092230b8c17d900487730bec4b042df8d7215520e2c2a3055217ec1fc86030556071426282df11ba46ec18482711f7a1ad40d981cd1cd63ef42038967256e01dc11f8b2b02922d7216fc6030bf6071426282a90ad2159c30085f70aae0aac2f18ba91dfe09c4134958d07720b7c4ab43b9802a060c35c946285bf16346cc8c25185e) (ReplayFast.packedGroup 6 0x112428b829f0d8e595c24c46c7954e27b45528c651515145e139803709b7237424c4461819a011a205c6dd0c2904b6096840485e7278c14e42cf83e221d213ac2cf13aa57da0a7c037029d060628286412ac1053e6078017806e09cc0c082f31c3a0a7c46e801704ea09b419b8a3311220cdc2c7840b08c22f340a795f488c355645d584da88170cdc4e1801528c621f428b8499090e0ffc1f98453248a2e849ea83db211e422475b96790f490c9e1938b630f1a2ed219bc33705d6102c4258fd888170bbc1768fe6866f2134199c96521260bec7eb42f3802e09d44ef96b9030206e415783ab1b2207ec30b86b10d664cc44a984bd2bee0cac19a84cd093108de6cc8c2c8303131c00bc017006e251c139826d06660a7c70e81b91386163c8d9823711e206040fa8a26846f0b5c08582d107fe006c95f8eb2802f00dc4a3827304ea09b4199829f0756163c00a85a90b660f140f181c9262226cc0c082d705e6042c1ff8eb3121608dc43884bb09b216ec23086c709ba4f6c3f787f10e5220544b48017183a0e345ad40178db2005c48c840b066d1b1e36387e715d22e844c2843705ee40623f3d6570fce2bd20c0c8f11426595c0c04a13954e266c54549b38806284a4a3c037181d1f9e3f3835913f51f9e1ac8946866709cc199454392ba2df2199c0370612150c0dc833305ae0bcc13682af076203d40ff91b312a50cce01b83090b1e09d4abe88dd0665150e0ff82af04da00dc2c783092afa237413a833305e60b5c1d880f51286177c3f384cd0a86507c16793108a871a5c252433394660ccca1b89b30a8602c479e8f9d1e9e17747c74543946650dc2a18b0e94274cdc1fe8efe90d742149ea919a85e7121c3f342eb85e20bac179902e85b70b6c8af45e98dae17a224cd01b237e42342ee91a6830328cc47886d913661edc3f78bab0fb221ac5e48aa72a7212640c04a07ab9a281c52383891425184e309909688131b7c1df83490f36070c2044b5f8b82170c54845db87da176c2354b4398420d8a58ec18901452c6e163805d045a12a2584c50724c10a5e14b822e957f2e6c2828ce0950b16dc2384a6ba0460bf48ec4a43875a0b2a20fc0290b6e107a28ac5b70a2a11b251ac0151bb61452467c2bf119e0dfa4dfc9bf257d283e5078a84944f28bc51a8a0505ca289a031c06301ed28ae0079320941f2f8c56749cb8d464f6a4d9ca31175626ca4dccb57073232224d9ca05274628ba4b7d111246e090c794494583f625e2434c86913fd16ae2d5902923e20ba48b64935926a2d7c1c78b288d871b0c1c695c4866f2d544a28a8483270cdc0c9494599562d3248cc6d9128a246200bca0f14d6299400b8a4292c7004410c4947952e2b6c54189b315e525165788a85002e2afa48ccaeb29362a4a478ca3316ca2c3c5e68bbf136628ba477d439295923960d387c091b7177c43f4793806600f4751478d93362eda3c0cd851ea10cce5e08a2b175e0ccc5df47378186032c0144621862e08da2facc432bba170c2b18b7c8bdf019418e89628b6b01dc54b45ab8b56402c17d918c8b570b84171904e8a8736642718b3517562cda266d661090d1116a0f835d085d0f5e18c831b06f20f1c02f436b9e6208ec88b416d849208f476b415982da2c241b5815885933afc9ea8f14835347b47848249213505b61b5816d1611064e5a1838f164504b637e8bce806f06a41eb85b508660b5401b812d032609b41398445097213341d583c3053e0b245e792ff0c0e14d497b8367193113360d4812d07ae12e40c986e904e60c1c2d580370326005413a854f06c6550c16185430cfe1254266840487af04b401b819313864bfc202827303520c1c96c8bce835300dc096819304da09cc13a836106ca0a7c1eb85b50b560b241eb843307860ecc1d7844509722f3c08592ff09de181c2fa8c5b0a6a4bdc1b381a887af38740eb433787320e3460541d7866e1012096c19304e609d409682a1054e120c23e8119021e1ba40dc957b06ca0d8c18383af06320c6c02f80e303ae12d2096c3fd02590c4e478832e825b09cc13684490c420a7c1e183c1076609d401b8047090e064c0dc83f3002a163c4b7831305aa0c1c1ad88ef0afe132c33e801b025a2514206957307ae1b1c3c98c11141a2d2c5aa8737150515fe0c388e487af186c26d87ed0e621fbc3be9573056225bc19884cb2d6a19f40968d9b01a60f5c3c98b1d17562a149e58b1a87af1034ab9894717de3254b1481a7029a1e04a4783d6862709cc4b78449090e064c0dc8037002a09d42c78361062615fc6e18bbd036605740ad8ba886270c4c36385ef146628bc5e38bcd154a1cde44896a48bdf195418b87368627011c00a861b09b61fac3f892d1102a0c4c0c381b312f2062c2db82d103a611cc03486550b76086c2f78b67108228c2189c3312d6a0c4c32a83172ae61cdc64a8bab13950c4e5198bab062518861b283631da6323a30dc8910da61b7464545d3993e038a2dbc0ef0c41151e5d78b2d071a2fda27ad0ed04763c1a162cf29047644420c9c2c5053e0f0c13a80370326153c34a86070b660b241398bce866f019c5e742c586c60b141b2801513710b2699b8918858b0d8c157827504e600dc2d985a903260d942a7801510e2005426c865b09fd064e2db85b304da0b1419b941f0ba64c440ea81932bee)) (q (ReplayFast.packedGroup 6 0xc1c254831b0b05060e154836316860b54183831703064aac1644183a7aa42cc21a92c482bf45140438fb4829f0b2496292ab27aa167c2b990748257040401285690ace0aa41b18017002a2dac1d7827902560c6c183412b8bee180424981830b12144c450867e820300942b4856716d60fe41fe855705522d0c1b182a30bc6005c198827105fe09a40808433098a11440a789470255053e19886310d720dfc5d8814e825710cc2fb8601075e178c00a84930306145c468814b0256053e16e91370ae647ba095c0e70d56075cacb958926c1040613482ff004a15a4138856716d617dc30083f907fa0aa45a183630546178c00b8331002a04ac0a7815f0d720c84438837f0ada04041338e6b08465ae4265426785ba099c2c64101875e178c00b83312ca604040cd8313032245ec159920e8627149c95b819125ba0f6c3d787a90e4a201cb1592331f8e3594826410183fe132c259805f01a604048e881010b59057e2b48567075e251c3f48492829f275c189412b842215a42b3855706c60ebc00b8331002a086c18f92bf049e251c0c180190eaa26f43ce8fbd1122053c1889626804b0aa45a18363004a04ac18b8bcf002a005c1548b4306c60ebc012812b062e0b0c18d815f0a66132416a85e307e618142aa88750952110c2b6957320ce13c4242859e89e33aec49e934d10464a7cb154485a7aa10d4464415f8a6609e45e784c907e618142aa85d082570c1c012c2a906c60c2c5a182d5002e0bfc1348025086612042028b95025625bc0af920f23a20ace3489140825738dc1ea87a50ee225bc0af864b05764122012c27104d20bfc154836306162d0c2f180170662009446988ff080a26d41bf8b9511a2277c095892711620acc20bc8fb12550ace71b83d50b3e1e942b98771227a44643258ff68257005c47f837f06c60c2cb29920d025624cc12181d721d904ae159868f0f4a1dc4325815e804b09c413482ff05520d8c1858b4305460b5400b833108f600940cd84c7281612f40958b7904ce30a42c68a5915b61b5403b895884cf3664278412b8256257c133892b082e3c741219102882f24cc121885921b64334348910084cf38dc133848b138a121420b448ba0a610ec7a34485938a18f4092918e84cf0acc4e28267082f0494091919285670acc1218eaf08763a22159cff108763cda133c63d138a270409282431de504ae439801f025621cc48c95b7005e051c38d87230ee2208447589e70c9653e48c0412b9c6e1a3c31e87b5138a00f43d7892900ee001c092870d016a3e12012c5f907e611ec10b821105460aa400b833102560acc48a880b1272086c0128983091500966cc80251492099c5ba42b386620aa423d812b090a17e430283f304e209a417f821706c60ebc5a182a305aa178c00b82b3082e24ac5ae84cb2cf63c1c2598aef11ed105e1988363002e00541d7830b0bc62d74265967b17ce12cc43f8aef10c215b444688b085672de443e83af002a275c071865d16ba5ad44b282b323b247548e791cd22ce474c29d8207082d259643e8b5d2d6a0acc536859e825711ec138826905fe0aa41b1830b16860b5400b812b125638dc4b28681130e21cc00f89b30d1d259600b892b055212141b1830b130a2592495c92b23a925964398f1f2d6a00bc0eb89651c6e4752095c47b04e209a417f82a906c60c2c5a182d5002e25ec340898710e6007c28d89b30d1e246401789c7025625a47cf412b834e04aa4e3d5b7028e116438d877111d526ce3d287ab0ee2203c32595eb2c7a46424bdc2a9090a0d8c185801712f626142fc860508f60aa41b183af05460cc4265967b2c8a12cc0718aef0642017c069810111f526164c2803d006600e474449858bf2181423d82a906c60ebc18582a3002e0cc4265967b2c8a12cc0718aef0642017c069810110c210ec4584101ab2e0404503497b90e6007cb5a851b12ca00bc01e893292cb259448c81d710c225a65d991ce92cb007c43983db0f4a1dc4325892903ae218421b916a85bb474416e91ee928f509c73580f503b64ed446849339e363bb478386911dbd24ae90c917f22861a4490b492992563a4248ccf1b1e2610e474b487983ea21e23e4ca430f9123ce7f582e921b123c617182fb1fd123a674a82431ec922466178c2518462fdc6168b750cc623a243ec4cf09a6135463542b3aafa4db449982b28d1b1b3c346422d845a1402365cc0116fe30dc623940d185d0d761be835d0d95099e3f592d10fde1d4c126937b158504066cc810082bf437477882432311040607386ab2b1201dca7f81011661026613389290132057a43ac0e30aaa144a2d8c5b1006d21b681582491fb1075e3558077140d005e00b81d7055200da0ebc01704e600dc15185ff0bf6016c0eb485b848242ea00bcc0f002d21365fc8b70829f16342454017802e16c40a744db87da267200bc0170bfe0aa413984da9097101403381c482573eb47b98fb102563e023f3cd8f14690dd62d0897a852f02741ba40f381e650b2030c061052d0dde2c583768f1b0eac4364761818e271a363c6dd27d51a4e26987608c1f0e64349420d8796183a002c20d0009145e10588f289ff083c42d43e385d20f8a24cc47507de107a1a5c2c310e20cb427f834a87df0fbc5424449859e55120a7c273029e00dc184414f806e09cc19b8a33029e) (ReplayFast.packedGroup 6 0x309a1ecc98913062b148dd8558834b0694aca8b2c834b0e5cb2840859656275c19640838106219c77040838106433c1ec808510ea41cc89f91350106433c15580f9165e3dd47fd81a7047e44a401b914f0876148c9d292f0810b21d48398ffb010a44a417f9151223a06943bb814f1042183489a913f0a4e323431e41a58f5a06921ecc24322990696347913e810b020c11f90ce810744d489f88911eea020c894808505aa06948a68ffb034e1f0a0d2cffb10ea41cc448808322523dd489f80f902ce0a8413993b5229e012421d840e810b21d48398085229a4c8400788d0810b2244041824b2251020e7ba913f055603e46d48da7066200dc8a7843b0a4614a4150914d00ce52b48a489750f4a1ebc028853b01060214376870d07b20fac05d8153034a069ca2047c39ff6059c3e14875a296227c43a90cf048a092489485292299234615093b4913f045c77048918226452a43ac86704763b82433c117229514a6155915108063b8415087bb06160c5c88e885d20e614a43a287710c963fea42ec52f266d1f7617a876a8a5314a4018821305f244d23adc75b04b51dd642e91970eea420c3ee82491df121761fe918c8fc328ac9da47dd87fe46323bac27322ea09c480991991f161ecc0d391830a46117c043826922451b2e34d87a910911a6e043875d0e0e201ca5b80bd07225932334c03d00723d2a323d39d0879189e16d85f59222459481045ef87fe469a2e8c1f900fa01ec4bc45ad8a46117a2acd5232a390416082847f05bd03b613480ec8a97329c2a5450d8bde2202284d4bb16d2593227bcef71dd61a2c77c43d78b82170c5c442cd87ae0b32272c4fd09f21392246c3cf09190096155802489e31fc40e1939489bb183409188668917070c9cb44858dba4dfc4b8425d8ae6097222fc03915b110de4d488de87470a9c02d432fa8920e8a187c30f185207bc56d430f83ee24ba145ce551a7a33e20c1c5210ee61dd43b8880709ee20742cd85590c4d053e17494fc8257016407b4065863e08c202ec06510b9007e241805d03f20aac06382a10ec2540c4ef82a706c6007c17f831b04f216141bd84c70dd1007e02e84c7003d043e3f08812803f017406381f9060e08544bc8269042e0a9c1b19503031a4cc44ef80150ec20a8419882ab0dd2043c197821b0256053c00f847d0916060c1878d990bae1b2c2b1864718262dec4738c328307227c4a784850ac619a20a7c2ab0b1a14241878d99185e30b42fa95370ac61a2c278412b85561aac23e8b7911221b545d281ef1b3232041df410f831a117c4e7831f2b0103a621b9100813b10ec095405d82261a6c087811900ba0bfc18b8319063609e4023805f013a0fcc074405d8232043c15081130d360d6c23e82d5060e085410b826900ba08ccb0683f30d0255f419882ab0ebe12ec0a7805f11a2202c10d81830d56122c1458d9909ba175c3f5856325a22dec9bd8c32851755f4155889f090a158c4a38a0f02a631d20c1d57d055624e42d681830ac630ac99e8c5e830724ac8fc913911f640aa0a7c6812afa0c2c00a83310556052c18e8b2b030610a452786cd0ada14340a7848b12d212144a685d709ba4d842b187eb04862dec1458c32891724ac2458e37007a0f6c3d787250ba23f3491d8d6524811436abe82ab127214342d6c98912b2260a286c8b111d6168c40288090ee21eb43ee405d860e09a408c810f0542044c23e83f3060e085c10a869b06b6005402e82ab0dd20054198887500be143425a880b13ae1aac0719597164e0eec2dd8c43125630642d6450d924e143243ac2ab0dd255f400a833106420c7459589d310ea16ec4b79597124e2c9c1dd8d991eba535c59c496f829e14324b4cd99128e158c44f496591fe09247ab450daafa0aac4cb89390ac614344accd990f950c9e155832712b22a940f78bb4865f275c197454b94d64252232c54b08c90cf6155833d0a2d25660f881f715410cf6155833d1b322a845b181f11335251e6cc81ad18da2d545c88c7f0f3e05ec6ca493388ae2c7c0714931834e3ed2496c089010e453a494ce910f663bda48fc1730305246600f86ab05f621ca48ad59b214d23fe4968918878f4cec449437b813a0f1c2c4837a91f747dc45bc57310c114ae29592e081d303a445b48f7a37a23b6793824b246923ae71b85190a424862469cba32ad1233617491f8916f559c476488d85ee4f5243ece3710fa4864290921690fb146428d921a90f33ccc17d8eae90df40ec17d921a90c314842d1928524f921668d591c923824074092876a901712cc48f47e9983210e4902450d967a317c614850d17011bd62918c908d5722dc8f3467f919a3b72329c5270de9174621d85ad9ef23f3c3488f868b3f47dc82982fb2481145e5db8d991799144e630897118a914362e1939289e31fbc3f88827102a587c3294311862221e216fc31105be07b452844859892158c625405d86fa07540e99265042e017458d8068888707945d644178a1a23fa012c02506270aa41b242df862221e456642dd9492366452c42c989660662159c63710dd099e0f6807704a62d140b841838d320b7c5f0414f825622c421d8416825723a47d241019f8e41340d391ee804b005c01283fd0ace15a4080812b04d617dc30082a906c62d0c16a85e304ce060c765814e84cf02941d780151262))) (q (q (ReplayFast.packedGroup 6 0xff4124905484ff09cc13f8eb11fce091415a8037204109fe13f90551fce0ad401b824720410cbe21c893e85e709c41248fe6856b0cbc19c905705e63ac42f182490a320ad47f343398bfe413a197d0550c06413a194c2d506c90c0621d86ca85e70ffc82742b5856a40f2166d25b04b90ad6134827120063d2c33485730876394213fc401209d09b69da81c484c70da4774425984b2235c57e425986b20d0c55b42578002005a119c26904e23dc20bec667056a05f2105c03d028e4be49474133819e04ca0eec60b04190706293862c82b3056429681c105564cda0acc1c1002a1a5c34a80010b5216cc0ac8405268a019c46d86fc82b3005434a86970382078429c85b30b520564155847d054207844819565117d070634b8159054e1a5413982a10612163c15588dd031e181c1d783370679063e0008eb282b30aac01b4131824a1bba000c3a3000104567e4803d0d1604843d5880f0c5a18347c1410d926240ea073cb8318ae2fac10e824d0ea24dea05fcb3f168226545808b170dae02fa050c87b20bd01ee22b82cc800301ec0738111022e3e54088811701ce563420180f901420004086851d251e1ebc38680bb233a069c80d410d81ce17ba050d58d01f2469c28e943c80fb1a2c430407b8806045c073807b04e6439a03dc0a1022201ec08a9557021a0a849db85510a0a5274153949f0416039c03e818f0eb209e4098835d0ba2189c43584d902b104c61058943026222ec4a941b5a37a3e548ce91bf2036345c8dc418f822e045408882a1293a01f49db855100f61404ad280a1021a0a9ca4f80e7060a04c458e8c0f2ba21144060919c8143045415093b7293a527c086807b00fa09a4950805f06460c0408b811502220a84a4e820b00fa0434a4f807b276e4a8402f84ab0142098c040832304da09a4aab806708e20a9c073840301f2219422885d1070e3e348cf908524920772098c20b12860c8c400802882131c4498840e7854e044408a807b00fa0054073821b021204c40da8359031e256c1508b7d26f61db461e81530382096459b41c183ca558a0dac117055626c40988ad1021a039c10d801511ba20fc19882a103022a349db84f909b6256c9bd92d1102225c2098c07d00f60454088801506aa0d4c0988259150d063e086807b01ce045caab963908e104c603e807b02120e2499e88bc8213005446e883f01d60afc0848029031e04c2084c8dd2b4a20fa073c01511ba20fc198807b00fa0ae401495a501ce03ae075835306b22ffa075cac106aa2ae2073c07d066220fc46e82b900f6005401480eb055626c408b83a501ce0d641aa96871592198c349835506b216ec2e085c312b62a342378499084a0bca073c0eb135e0a8441f88dd00fa0cc415c807b002a00a4ad280eb02220454084897901cd042615589b103822df42e18331107e198c36888dd00fa0ae403d80150222045408b810d021206d440895cb237608cc19486310d82107c4ad88e7048217c2119cad1056208cc4bc8b3684670b6445e41b5855626c42e18331107e30f426986630da2237415c80290f0a1f14a4c863106520ac41b79483255a095459b8c45163a1094203940112b50426198883f187a134c33182ab13621b4441d88350fe61e14a4c863106520ac41b881b50211070633182ab13621b44198883f06a625741c58aed0b86134c0e08835107a1e14a4c87a10c620ce419481b527ad0706198883f06a62bb426982ab1362170c3688233048222f41c58663273607043cb81bf0f0a52641b88631279108ce15589b10716572c8dd82ab13621314aea832e8213138c45e40eb802a237441f833101d6142c27e8bde81d72374119883f080603ac29c864304ad03ae46e8331046603ac03e883f057201ec0148111022e100c13c8217010a1d7c46e8279042e1a0416a8257095215b4084842107e246ec3e3920d2ca64b7c5cf91050c9e13a440e87f90c160904885425787f61552075c07d066220fc46e82b900f600a41198111022e0284075826d04ad0606161818084af114447a40658d721ac40f08064834b1ac418d87c88183105c06081a507122b120d2cabb01834c5406080551305030606083df13124c54198841703ca1f2c4c140c181820d5c12b801681830f6415589892376427413f8357262a1b5c0608de517ee0e940d282a116ea170c61286370ffe55421abc357082d06965fb81a50d5e19ac20743d9882e0f641abc38906ad0f6698a83df14924274b538c2481830694357875f262a0e1c2018309042a085c99b832d0a1e072c0ed80c107b2046a1dfcd85120d0d5e98a8529147e2fdc1ab86db082e079403b83bf0f3e1c5c2a3909d05461bfc5b74547ad4e300a294c2ab13124c545fb83570db6105c0f283bf0f36209caa88c02882f2d045968a8100aa2cf21c3c547082e2c8c1c38b0a882f0e241c98ba687bf069435785af262a005445183d9082d09fe5ee93150bc618e419f898313124a1a12bd1bb034a1abc2d78989158a2cb45fb838d175e08cc98a909d0dae163c4c183d904fe308cb1d83df04ae30921eccb2d13060f641558a490db207ac1518b7501b211ec61185cd09c61fac3f892d10e2a2104083823f04861f2a1ecd09d130625f45fb8981034a1abc4c483d9158a46eca8e8bab0fde1fac29088270fbe224c31a8633253215c4a2f840f8976) (ReplayFast.packedGroup 6 0x146c21982ff05aa3e04103860d0bce11047d683cd0ae217bc0c1853d0a76192c7b38fab06161bf22f3c003034e3eba09fc0b70aa6009c001857b1f3e474402682ff22ce18340018123040e009c783851b0882473c1e68571011250fc876813f0e8614ec2d9c3f32399154e13991d704e6043205bc04d013e10cc013827300060bfc16a887d0af6154c783916723ae47547cf8207024618348e8844107e6473c43191cd0ae2022429d80b70e85154e00180270af609cc04f887d009a0bfc16a85531f02189c7da45538006009c2bd827305fe0b542a985152302081c09185b308a2481c1e6808907e647fc0288cfc8b67110490745af8ee2053a2a9c003004e15ec139809f10fa013417f82d50d16154c26e917e8aa7000c219804d0b6609cc04f887d004e1a2c17f82d50aa611042d791788b6715c4044929b16d259522a9c003004e013468b86331e2d0136219827300060bfc3ba8635005e09c402691d924363edc0d385b2809b0b540018273013e0bfc3ba8207024618d443e827108664bc43d787a50f62496c1e4802f0bce383c8fd8e131f5247c422091e901122e74375962d016e037c026805102f6068439e87cd04d2154c12d913c8bcf0b5400182ff0eea048c13884330bce23947e445e785aa000c139809f05fe1dd4091887d04e210cc97887a524b611043298fd11f8218642f3465388662392321cfc929a2455a31ac02704e63ccc78882ff0eea10cc00182711d4200d40d394d104d23ba2319c02f0a361a2c21985090c6309a48a046278d16137230cc369011e0972303c269227917be1039298827f048c1038779001a192c028830b0dfa473205bc7250e1a04fc006806d016d179e1348f7a8bc345cc0d38f888ba309a488c45cd8a6e52622d9d4d104d2451a2d7c77b09ba00bc78d869104d23b7a2d4c60d26c515ee01a857a813f0fe4138809e8af700bc01e8e96813f009404f41fbad060aba04fc3fd013d03b60fd81b2813f09cc22880ed0756027c297856b0786125425884c325ed0b1eb37882f2a6503b629793372c1615ac2778d93004e09cc17f820906c622640ed815b058e2d3c26d8431002203b2163c52f266e582c241821501d9027e17f809f058d142e290852723ad0b1e134837c813f09cc163809f07fa1142163c3fd03aa14bc13982c70a0a142c46384710baa15aa163c52f04e60754104899d118e00946c9402780b60a9c021807f00b20eac1e0805304e22644353826907f6009c139857b0a160b1c2d4819907fe576c46345a9898a009a2c9c56324d115ee01384c5042e016c153804300fe01641d583c100a609c44c886a704d20fec013827305fe08241ff8451133a12cc46392650331156634585210f0514e629c84f310c10b260d38035024618341b48e11028d045629381230c1a3912013c04304e6000c17f82d508060ffc1fd805b075609a413882a707821a9c4c8805305923ef443e80270322318c4e280070246049422f8f84804f21f4080802718c6069c08a42c98d6a0f641644547931a296a1b6c00100fd04a67888f070c7a3baa090c6530241000e1388002824f09ec1184003800609cc7a4826904e6049c0018eaf05fe0b5413f903b005a0484816901120020da413f87a50ee23454828412780060ffc139904c800709fc16a80030d16049c094836d0a731484316934b109104a6094836d84e209fc00182ff1e761a441348f38825340d41b6903905fe4024093827f000614841f99031079614ec09482070ae64caca5c436d87fa40d2094c2691ff1049e13f82ff0c1a182c80640fba4b61dc43068d0e800709c400183ff2051000e8118f3f04d23fdc754827f05fe401c001836d010e148421d897501fa021c290843b0ae600b4419927708be4bec3d286870356496c9f4825a80073cfc754827f05fe401c3068d211a4a0b5421d88490f4a1ebc3b8870d057a001c093800302524fe407d80fd0e7514a6316934b108d14567578ef71e6618f478d450187521cfc95d44f1863a2202179c2f31fc200bc75f4315862a1da226cd52f11fe059c43944ab86b251ba24cd1af0482440a222c5c30511067636b8592823f021c29183c90ae606840ce802d24ee4bec41989750da21e9407d925b04b6170c2f88819038e047c026964a8887203c92144218a4a1f4a1f8c3f1086a48641f88435082e40e4210860b242510864118749101e490c8ea441787e210e421a84172155107e1f884350872105e1388fb2881f074c0e581db12860c6498882ca87e30fc47df858f0fd10fc690291e5208609c485a922d13b21d2440794f92451042600a810887bf148c4c5405d8d8a017200ec01d07bd0de635f8378834b1b040d240ef81de588216fc31105bd0a5e0f58442825f04bc14b434b83ea1b1a107c20f069506b695781ac87df010428a43eb88822ef2132c01504c90f7e00783ee87b3499422243798c320de21c3c2f52bf10dbe3db84f128c90d5e31191f0867b15ec2f04339820e1c6433242f3806200ec756410583ea4e1c08242b5856a1b7c36a8c66856b30ac3688c2e84ff413c81e827f20ae0ad421d8f4b07fe3ac417983fd20a90ad615a8fe707fe3ac481e827f20ae148c1e483fd07e620cc82a903f0f4a1ea429d805124b61bb440383eb07d2090c1388f4b04d2400c459929704b6179c31d88e70cbe593215ac3ff1d62)) (q (ReplayFast.packedGroup 6 0x9c490d8003008a3f440d3801f02460b541fe96530f8102ae43e89c4813f09c413480450006009c00f827305aa02ac1fe887d07e6027c7bd8fcf1f760da42b9853b2ab63f2a04fc3f3005e048c0d3809f040e451c90083690ae6021c98483cb00a205da055c2732ca601141348003004e00bc00f8fc9034e190a022c0ab04e647ec8ec85230006007c091804d05aa032421d843523e23ea48f48045012e044c068819b1389032605580c904e23ea2064c0ab23b2009c06491f9295a1e941e48003005e007c09191f101be01441f991e281bf592c30340c981560ff48f840ab85aa000c00f80270156022c06f82d50006007c01380c904e602ac045860d0246081c8e8850b005e16cc1e580510a7609a4981913281bf47541fe91d081570324013801f009a09cc00182d523ae18f48eb91ef0792381c705850b0c1a048c103819b0342037c05580ff0d0202f207fc02f07e6132c8f091f50946014447c927081bf0f24306802f024649f43b587a50f5605843b8880f029e52ac2a9862c819309cc06482711f4d032600f802700060b54976808b805e022c9ba8dfe81171484306802f02421a3caf286870d061e940e387a6804f007c01382730006022c7998f0f01923b9c1b4814f0eee1eb43478f1a819309cc013808b1e1e000c17f826f1d3e069c28a408b804e022c7888521003e183465d800305fe0b541988f070252235434781d1017a1e943d787ab0f4e079434387cf0e4a203c06f855724d652a478540bd807a048204fc43b0415022e001801f0246009c17f82d5030a02f4796808b1d4200d40d381470e421eac4248f1c8117009c66c8cdd0006007c09182d50662027c15e87790faa52a407f8123057a1dcc3ae87770e4615cc6d8825d028a051c0cf808b03ca032204fc01f004e027a07fc26f1dd102f600f800305aa148434580b704e2007c348802704d23a3a05bc035034e137204fc26f04c5007e013827300060bfc16a801f09ee1dd4776803d030a048200fc01f000600bc04f82ff0eea459c13880ff034e3e0200fc00305fe1dd404f801f05aa0cc405b80bd07f236e46de802f0a420f6c3d286ed0aae45a402883e7295e1724276853f2bca048434386832a1502f600182ff0eea00bc04f852107b61e943e780b729421bb416a868b024213b405e94af230902f61fc801e816f0bfc3ba8003005e027c29083db0f56203c05b94f905fe007c1fe9186816f02dc0cd82ff0eea000c017809f0a420f6c3d5880f0f4a1f3c02682d522de0494b1995eb0946189205bc003005e027c00f855705fe1dd416a8331016e0bfc3ba8003013e148416a89c5000e00bc13887750a420f6c3d7870d1efe10ec05e40b78a421ed41ed87af0e4a49e43458e6f024218dca3e84f30fae2094449859c813f09cc17f82d500061dd40138ef723020454017852707b61ebc392813e803f0bfc026802704e6000c16a801f232a3bdc8c087750a36211c3d287cf0f5e1c943d5880f232200bc092963324f257ac25187da803f0bfc3ba81510d16027c026802704e6000c16a80b71dea37248bf802f003e05c47c3843b0a7105c68bf87750d161484022826f224222dc20f809701a2066c22c918e816f0bfc3ba8151013e0134013827300060b5405b8eed02e2044c0228eed007a1dd4345852104de3b6445b84351dde025c068819b08b23bca0b8c68b1d2224a429c40b782e20bfc3ba8151000602dc8be40ff8d1614847c080ff0a1209a488d4183a9da007a0b8c15105fe1dd4001802f05aa14841ed868b0a521ea44038e6f0c1613cc2b1859b0f6609c47c2415185fe1dd40138273000645cc8b88eeb22ce05c40c1855d0c3a459c01791730a420f6c3d283c902a1060e16a802f0a420f6c3d5880f0c5645ba0b8c02705fe3bac3ba827322e614848b882d5038214a204fc2ff04e6027c8c082ff0eea027c8be800322ce02de68b82711f01027e00182ff04e638dc16a809f024a271405b811584e2178205bc7750c1600f4090868b22d9027e17f9186809b0b540018433013e013405b82731c6e060c08a92f10f56203c3d488070ab1045619882d50006009c04f804d016e09cc71b8183022a0bfc0b881c18c1645ba0b8c2ff06620b540018027013e013405b82731c6e060c08a843322e24bc43d2916d07920fcc8b4853b02a34a5c2e8411588664bc43d5880f0f5e1c943d287b10ee21e9c08a80df1bfa10542208df481bf18340e0868329561b3c3b8864b0c7207440a8863d03ca053c0bc81150792071c78680df02e20dcc39385cd252d071e31e81d103ca1dc40a781790c9618340918207007a0f2406f83730ae61fe402582c70a6e0b9a025c04b01161baa06fc639074e05440918207007a0f243c4878b0f0e1df441381c7101a325ca9980df0a6e17942b782810b9d060e16a82ff000609cc01380b7009a060c8b9863d079200f4219809f1c6e4bc43d28e0b1c0e3c3c0918771029e22d40f281610f56203c30681c12956154e36783bd82f2525c9de83bd1076592c02581c6830710cc04f8273016e38dc00192f10f56203c3d787250f4a1dc4026802705fe0b5408a91951dee060c2f082430896111c86f896b0809060e21992f10f56203c3d787250f4a1dc408a803d027f49e48c840b784e2027c05b813f23aa000c04f81a71f6504fe05b813f009a154c3458003034e) (q (ReplayFast.packedGroup 6 0x1a9c1ff81c1118e114427d858b028e09e20e0c05b07fe0f0435380171322202c7de81c701f60754198806b10aa234c08585ab2d6a07020e3c0fb03aa0cc4035935310aa042c2d581c1828e13f44a941a3a642003c136419f83d65154966967683271544116418585c20b8c13f41778d4e571a0b8d5350b09057e4f08b0882a30bec21d868b0a71052618380030609051e0019398828b1754a308aae81fb408c81480fd07fe3aa209fc523086a537c41840fd827e40b429181471e7e10ec41987a9100e1ebc38687a50f621bb40198d211a4a0514813857101122e7469183df044a106422f80db0b8203f4368817b0cc206ac39787330f8a1f7c37d87fd102a11749b9849b296617c20a2c13f205a148c0a38f3f087620cc3d488070f5e1c343d286ed24b605147ec8033080e05447f582691fee096c94694cf2c9a09ec06c85c302921b440338289204a4b4468d8d7c82a340a409f902d0a46051c79f843b10661ea440387a50dda496c0a28fd9079234846928203048640ac1348ff70ae6096c94694b72c9a0fd411085c30cc61b4481287f924be18ec9514147828a09c47ec4145828a0844436414587fa40a209fd02904e63f6409f902b0bfe00dc1239014827f40a420082731fb217ec01b9015048a3aa2098d0cd260243ea094c27902260aba080c01504d603341ae40ff8a7a123207dc0fb01fe04041e88115806e043e1558016820309cc07fc0ff0742088c35b86bf0d3220dc1d683af076209c41348cf119da34146848ceb0d160da459240ff81f6073c1d683b1014a03fca648269051604040878d6d1d0625fc704410f839e02941458039021e0454364883705f239f41218cda822b073c052828b1b09043e6ae8d511ade15c413b410181fe09a41d5805b01f60f4207fc0fb039e38dc35b86bf0d3220dc07f810f1cf204041208de8821f10ec01c83b10756043c6cf8db50d16045415785e31772139a08ac3af07560e8c4718d9c821f10ec01c810f01f2045c49d8bd2821f15cc21d803907620eac15785e325f503fe0e780fb01fe10ec0878caf19b6242445b8ca2821f10ec01c810f195239f413b8e02821f090c41b40ff906e39e41218cd481f70ff4a7680fb106e086c1d883ab01fe0abc086c403038904061d5805a81ff100c0ef40fb814a09c411140df8dbe07a2064c167070d01167ed934d1fda100c11d8eaa803f4954134914523ae007c022921b242a40ec0cd8205010e00d46b280df0e3e012438380b501f201340378f1a809b010c03f401f803e011643791d6803f032478d804d0006475c1349145004e485c00f8b07008a0da4121918122020a8431040c9a3ae09a48a2903b040a010c02d886f054e09c403f925502be0434024803501bd013600191d704d2451481d8205039e507c026804300b6486c437829f17460a9c15483c104e201fc029925502be04340248175006a2c3457f8b13162202dc3449373021e526a026d1d700060324086804d10de29ea026d1d701920434134815f20763c6c0179145040a486c17d807101bd011653d80771409009e134804d0006475c437921b165e3ed40228027264200ac009800f271245140af80fb0592460207dd145040a475c4378f1b157e440402780dfa42a02de1e7812519f90136022802700064e240268f0f1e6621e4293935d1e5501361fc80032642003c009804d157e441c0d294b107920114013802b00222cbc297820904d20ff4a61800907660aa414f83c3078215ac277960b094a14d403d8367283e55d42298895139e10cc05b80df1fa248848ae923f07d20814043813081bf49f417d89990f5d02de8fd8fa70a16536489d404d8a5e027c2b58003165e0ff49c4854f264208241b283c3092a1514b0584ef07f201140138011009a02dc263878d01be2254261967e81bf1d3437c8fbd0b562c2a05bc52f0ad6000c59783fd2712153c990800f082608246c98365078612542778269004e004405b83612902074c0ed837d09b61be42168fbd125a2c2c22f81930a4e47c205bc0ed0c2e2f5a04fc003062501367c4863d1fa101161fe904c804f000c59783fd020100261b28003808a000c04f800904e6007e138810c8007027c004804d04e602dc138802700a20f2c04f8009000600bc00f8123040e09cc16a8cfd04d2057a05bc3f923fd027e04f80450006009c017801f05aa02ae293927e8013007c04f860d008a000c16a868b017a007c0228003013e013429780ab0bc600241fe8630801314841b48573029e1dcc3ae825d001215ac29a83e28157027c022801f05aa02dc2b980fb015502de16a8003003e027c022868b0c1a02f413482d50006007c022809f0a4209c405b8f72809b09c402640c9814a4952026c01f013e18340228003004e00bc0918207009a09cc16a887d0192037c0d380ff242e0b240a391450e361bb408a91ff0796014429d8d1b19fa1fe422984110b42481a08ac273241e000c02281a7013e009c017801f0246081c026827305aa0b242d48147228a0c2c3908d810dfa481c88083cd0112013c37940ff81be069c09189c481bf183401781231f6a27141ed80bd03461e9434493bd0b5d0326022809f0d1609cc43e801f0c1a000c16a8269016e02f43488f72816f1a2c05b40ab900a58aa04fc09f04e609c490d8003008a3f440d3801f02460b54055809f04e6) (ReplayFast.packedGroup 6 0x392c11c8cdd04ca1bb43d28e3904a2212468542659cce0f942008e7e84a3081cb184239840e35c4b1784d509a601441f386ed0f4a00b471c82218a462c12104c4d509a601441f342079c72384c13f8e7513b21d143e7849083670a7c9a8419588fa005a0b8c3151081046e000811a828f1a2c91b411b83f20aac063811b098e0a8415381470f7608241188189031a140c262833f138610bc098414782360a9c26388e302e21314153833f0aae0a9c0a385990bda20643f9954f109905c608d82a7028e131c47183311d6609cc76a8599098a0cfa08dc2a7018e07e40ca82a1036609cc262811b069a1f840988171043213e427d924b058d05c615081f9001e4afc64989df1172140c140411b818e07e4530811b07fa07e40638a61023606cc10a84c504d209cc0ca82a100ce131c07c819b237605c44ee820706460afc02f8979031a01241108f2f22b2487c829802d040a021c1e580b50e0a1bac092923a84430aac4d8856308fa256c2eb843f1179081ea0580eb040e092c7878ef706d23b9a103d1f72a0e45620d9c8dd1da60652098c6e70261020e0438089010504c647f824b0261065626282ab03f200540ca81b3098e0aac1988e1d02e23b120d9c3310a5e23746c982152662264a0cac4c706623acc1398ed502e30aac4d891bb0b325a1c4d7414785562d44155835306762aca098c4172a5104ae13589a5036503fe352889281e71b449de40e782f20dc205fc13b01f9023602280bf04e6023205fc045017e09c407383ff2b19039e05f827101ce0ffc90682411ed610ec88740e7817e09c41ff90fd0482483205fc045011b0ffc03fd0e700fe08e4123910c80ff216c832404d83a6014a022c05b07820e8c353808d040e011421981af2b8d01161d1805b0782023410381d504d601341ad829f293a100c00180170a3e0b541d9807f1b0a5414022803b04261d143a4925b0f1e236405f93010736066c0bb844708ee04c205fc2d50006147c01d82130e8e201c3a4880f0e961c8c1b38369017e0bfc9a786090ab2323493c9214817f45fc11e90da80ff0e8c02d83c1011a081c0ea804100fe09ac026835b053e5274154840300060fec353899107860ffc05f836701e6033c0cc95db052219f407340f386ce5274ae389db01e60a4416980e78de241d41b4907e817f023413583a300b60f04103804d06b60a7ca4e82a9002e000c1ff8403066201ac07380bf181228fc55d8c0717b21b5c0f68592817f005c00180be81cf062c0bb80bf8a3e4454555907525e21e9492d9301088e42ca046c05b009a0d6c14f949d08060e8c001801705aa0ffc1d98279011a10cc22894c906ce1bc426f87f5155502361d18017009a000c13c805b06b60a7ca4e82a90806147c1fd86a713220b541e183c107fe0cc403580ff028e29a488a8437251e1e943d786ed0e1a05c42ba845302560a44073956b0442065405f9629011a151c2b18b852cb62fb20cad353134a161428185890c8a038a0b8c6131eaa3f740d38b15017e42c49a994c8828f0b540a380ed025e05220a3c1471b0a028405f41479202265487f40ff80060b549068913047a4f5487e408d9eb6171484f404d80b60a9c20183ff002e016c1e180ff256a0feca3083c1002a0cc4035814706c2013422884c509721074261963502e202340ca8c85190e2d54579888518fd0656167861b09c61fbc3f68729104e1cc40ca8aeb169a183c63e4195a7662be4aaf8afa811b2f345e58bc916222d9c5188bd5154e054c1d4808c82e3101c1b08017256a518400a833100d605c4029804304f214cca64887104ee268432a82651466155410d8251032a1d5c31b87f3178e4d9c516427786320b24234805e82e35184035817503a6075423885bb02e209e410883130ac628cc43482770c364da40e180d926c22a6a13bcaf518ee390c5ab8b9303da054c09d82768627094c3ab87550fe61cb43ca882b062628cc4348ae315ea27345ab43138dae112432c86a10c6e12bc639404d87fe016c1e083fb028e100c00b83c328c21a9c026967f0d320c4c26586b501d90c4e353967f002e12cc2118053008609e429989a310fe0c642348170809b0ffc02d83c107f6051c201801701e611ac23685db009a05cc0ea96b90a6612da13bc3a928b5051e4c88041040e0fbc0e981af01e6111c15e40ff80b60f040a3820703aa074c02084a7002e0ffc2018277057a09c413584330a3e042c88a83d51b0a1e9483290bd217e42e485d80ff20e903ee07d840e860f03ec27842ff81f618ba173c0fb0a1901ee07d807a859303ec49942c781f6247213ac0fb04e9026607d8098857b03ec24b429981f626fa148c0fb0bf90a2e07d85d2850303ec1f5427781f6215a137c0fb15dd09b607d895284c703ec4e7422d81f6250a111c0fb0b05088607d8850841703ec450420981f62202029c0fb00a5081e07d85d883d303ec26b41e581f612920efc0fb0929073e07d8492838f03ec22b41c181f61132071c0fb01c5017e07d805e828f016c14f80fb03821aec02d83c1028e014c021844d0d4e005c07b805f06c20c641c09384838303ec02d83c1028e014c02181c1002e09e20e0c0fb00b60f040a3805307fe0f0c353806b038e017c03d80fb002e21941e1833106c20c840e086f901c5071e1479574838316ac42a417185320a440b84147802e))))) (q (q (q (ReplayFast.packedGroup 6 0x362a05fc399017d0b3e14b82cf113907560ea93fa860704c4a9742d7981a29fa03dc3c100f50b4606d85c1067104e609c9289065d0826aa3810683730a3403f419589821b9434c418f95062af41c88af6802f038c00b40b3854e0e0414f806b07fe100c0598195237e0cd416a827f10fa063c1ac834117e22db451d865717e5063e0c78208832b000c1b040b3808a100c13882a707fe594c43e804313221a9c1c082690166143c35886b90c824b0c0e4838305a20b54908827f032a47c4003d2f10f5e1c340d39655000e27120cac3ff1f91063e24c9357238a0904889415987fe48e2071c3bd022a09cc0c780e309060efa071c273055605644e182a7032a57042dc857d03721ba4071864502b20aac0ca95c1077a04544e182a70542163c0c784ff05ad065608a83bd0a620aac0ac89c3032a0a84118818e832b0f4415082a702b20aac3748195055605644e181150a620cf415383cb0372163c08c82c707ba0b5e16b830311ba0c9a1eec32501c6222425a43d1877a14c408a818e87970ef400081150a62065420293451d65065608a8001077a2f0c0ca83bf877a0004b1c8404877b05641de82ab0b6238721dec15904e60a9c00a8337055614b41fe80011b264b0470e8433089e2aa41df908c8763214c184415f82be267219fc5730b390b6e19f82da86d70dac5ed40f383ce02c407941b7a76206dc95843af88ea11ba1d6c27102150eae1348308874f045413c438b8d160e7a171c2e104fe03f4171900e85c30b848b882fb0ee90b8617088cc83ef07dc0fa8a5484eb0d4c13a426d80ba09b211ac6b1046901360e5804c86971b5c637430783a60c1a19fc2ed0be90cce1768332806300fc018401d80360072187cb5b14222d5c9b387eb0fbe2ca4a2f8b528587005448f429b82c6233a13ac1ef081106b61d981ac84db0a6c1374209a4324d5c91e41eb9fc2091c82541df8396076c136418b95b607ac0c58209158a2b849f38290831707ac5708209158a09d40c5838b1576097c547830f15b6077c56e8d9909c20d2c08d89f4838307041b6418b83d62b841048ac515b609d41ca838b15462aec6cc818b06fa0afc19f427584122b1499e8ada84130a9c56d89f503be2b7414f9409151d07ae0bb81df15ba07ac2b18ade83d72b7c56b863703be2b7414f8a8f0dae07ac415881518dd07ae0ef8add03d60cc444941eb83be07f44fa96a905222b6c0f58add0dba4e8c9f5829f151d077e154817795b62b1456f91bb17c903ce2cc80f2822304440bb41d184ea350413c41a18ace246a0a7c52f03be15aa045c2e90115048e306803907920ba409180bd0d1e18f416181d10f4a068436781610ee208240a743a3aa9e16644b943a182920d921cdd1ed2136091c8ce438789ca4cda1c0c00126450bbe304812085db0bbc176827e86e70b541b04371807e1e4a01dc03d007654521b4c10b217e3f8485e909b12c242e2116c309029208b418c82d286bb0bdc17c827e869b3ab4124904a8677000c99042b385662ad431f8aec867307d419c43239e8a40d421d904c862b11447de8290862756347ca912b237a469c04385ac8603405c80d83fd203a0c0480f82571d4e09cc189430186463a9c19d901d06023cf4124831486770ff480d432387fe406a180c43b064600e418040518ede0142191cfd7202e0cdc6c243218f7a346a18ac2711fad0c4e1248fd6860309cc1388269203e405479e8ff50a460c02164c11d1cf50b0e30682e92bc90a9613889df021e043419882a5038a205c19642a5859209c408782a306620a9408682ab002a4c8c19288dd042e0b0c26483130c0a038c25e84c517ea293c09891ba86270cc442542c986620a9418288dc828b1b843698950821b0cc4086860106620b246c8883f0a920a8c95f80190c062e540a285f70bf600542b488bf107e0cc456a8305064a038c11186f92a610b2615488dc85232d0459d831305920aac5058a8100ee07b49d987290f36327414842c996822cfc59d82c914165a9c54042c9967e0c4c5a08b3b0c6e2654449882f0f420b24189800b15010c4e540835916810b261538b2c85230aa459640578a82015a05cc1f503ce2a0a041c0f9010602e213bc5f901c50996ac48658806300c4aec40478196011a128d2d10f0a513422242398db201dc1ac848b28c907860f092be846b0c942a88235003607a2110c0d9020900de01b8500841300dc1de411f806e047a103c03724bd06ee01b9498823b00dc37d40518d5a00de0288d2b006e38cc10384d11c4e49c43e7881d29f237ba028c05107fe0144103811d26ea08e4103811d26ea34dc34787a50dda0824666411d806600f465240519c42081c01b8e6100a2358472c803f091e108417c8dfc80a301441388cfa80a3014410380371cc23964710803908760f72028c03700a206ec719405187fa01440dd8e2c80a306ec02883ff1981014602882491aad014601682070a4213541f98e1707960f9429d824b00a21ee46e9876304d2000c6f78da5297208142b98087296e3704106800d06ce182408e82d08377081c01c9375006e39c411087a50dda06ec11cc3f31c8106ee1f282091cda10046664037802e09cc15382ab006e163c11c81bb1ac108e62c78001037637741228cc883770aac35484d50376133c23e8c6d15ca36fc6184207840e35c47428e6707e6) (ReplayFast.packedGroup 6 0x4647ac8fe10176069c84d41198016048c04e80b50216361205ac00b0246038c48983230bba594a04ec00b0246002c13480e3013a0c8c08c409d84d2027400580e3121a04a405a8fc702721eac4078fc929f23f0a09cc03d25be0f6a05ac0e3001600f496f80f9034e021c05a870d115904a68aa843b1eed027600580e325be002c134812301f24bc43d7870d013a44dc9ac8f76813b002c09192f10f52201c3d7870d007a038c07c809d299e3f1c2b9929b1f91046600080e3001603e48268f451ffa1bd4756411786260c02089c0391a75031e005810a813b00f497887af0e1a533c7d14083813a23f2005c48305420464089800b054e038c041811705561ba4a6183fd11ba11f406381292b3e22a4405967b04de04e2063c47d01060a9c46e83fd2986120c08980e3022e0aac07c80c70286158c11b8c6082873e648d58f010a3a25d40448087236a168489641319396248a075c5050a92536a06fc0150a0d002e153808311ba11f426180e30106002c2d0830d097610a421584fb12c5002e153808306ca038c1e882a7098e55f400582ab1b3230ac61184851859002e26180eb054e131c04182ab031630a45df8c5f0522002c1c9879f0e6a037a075c2a701060d94075812981c60f42075c4bb054e020c1b2843301d611f496b40eb88fa10cc2158011085213ec0718083022e0a844af82190322241a06fcbbf03160a4409d94f709763172063cc5f1b3230aa041c3fd0106045408b81828107037c34080c7022e03e40fe830901c611f424180eb07fa21f4089826901060dd409488a92b3e04c409cc24306a104c623e84830542037c25d895e825303048928efb233632447c64083822e03e4a978083225e3e6c7818c912359020e08b8e9d0b46202438587ad02523e3c77e802d010504a642488331d2503ae06f80e3090611f418480c703fa55f4138833d07fa0aac4d888bd09c21fac3e2811701d604c415589b1080e0a842b1895b2802150a075c2a113ee0f741ac83d681bf0a8406f80c7025203ac1538d990dba55f427187ef0fe2209c40a813902862df42e18f5d090630b20a1c56304ca1a940ce413998a60d2c5bf40eb818e037c09482a7029a55f436e811709c61fc440a817511860d642a18c530272050c0754175951a0d2c568414d86aa0d4c641933c8287170c7ae83670dba138c4fb87eb04824b443ef844526f60a140df8255108a507c9d58483184d04e6a2a87ed103e1cc41c882e5033e198c16c814d260a1654052857b1ae904a623e80df0556031c15389b10272050c0ba8b7b166a30cc35e84070252038c2418c2b236e5ad40cf8bfc8253031c06f82a7055626c409c8175189e54743f592d11866000c08a8b7b29c209540944175aa8201545ad414398a201546454139855626b206fc2a701bd046e12188fe81bf046c06380df0da204e45998c4b0ac611f42418c3118521704aeb8599188217a4408881325a2207cb4f8bfb032e505c3d14139818e046c06f88bd2afa25243ce88150272581c2cc847d0906144a09cd57d117a25242e1813905422e4a09cc8bd084d037e45e8b59189a322421380de82370aac62482ab15e60d4c15580f915e6031c5aa8c872a4a1e7c3cc881f0e6a04e463f879725a211f42418c6d18be046c60b9417283e50c45c8411baa4a1e6440f879f0e6a0e5c6bf83b708720a840f740c783f2045c06389df2a0606341fe81750866046c08a800303a2103a08dc11b02ea045c063895503f225e4024819b05aa03e4180857b082622a40ec81430e021c720ecc1170866106426c4175898a0764063950302ea1d8415382a108fa062c15584c7056a163408d8d9916ea308c1d480e524e630920ecc3fd01c61074063811701fa15ec3b082a103360b5407c811b0426000c1d394c903b1084e8cf8efb1f1a10548cd41d9a142105c10981d8883b104c21980c70d56106623e88b8882f1e047cf421381761c2c3a58213212a3ae420ac8ef01750e9e00183a68827045460741ef855636645798b9118da321c0f78839280110460c5813b0521103e4b283f187e254a20a3c14723d9084e292821283d707ac18043a1a75248d20e3c4a9038e0e82204d5e92bce3b441208f24848b42fc7948245237d0ba618b83c107862502091c123002e483a091d211206a048c85388230e92203c90594f923a1081e324864d0c9e081a091c27104e63ebc90791d1206a484468b920a815700b408a8e5f003e48d482692390486443c6a3918b05d202ac091440188764f0a1fad1271ee210ec89743519ec643ac21d90e483230d44762411f81fa47448f7890d1bf23c2489b8fa3023e064217ec031042509fe17e83f504fe0be475143f585ee0bec76342fd81fa0e1417e8eb887df3c9c7848f291d5a3a6c68b8f2287d743cc7b5910f1fde442c68b911087cf16649be43e5803200441b643e395ee01dc53943dd96be27da1e8d52f02262292189c3131f2a069c8ce415f88ea057a1e5c52512090efe01d8fda877b3c4c5b08f1a874b036c082433d83fa46ea19cc5c30dae17c2164c2a9237506de1ad87ba835705e41d2835900ee1b3c0f3863702a64ecca789177147a0b24393855d0ac2187406b80db0f0a06ec106857727c905ee06c94208273198436a81ef02f60e5c0db96c3278204e40d5432f878207fa193d3670fe21c540fa92a70496)) (q (ReplayFast.packedGroup 6 0x295a063c00114bd030e00089f88177002c12580648157466c8d09125131e3e32045c52f0ad501f62b98f9d00fa3e3a044cd291b264cdc54440659e0e022475c808b1d2a00e4055800b04e609a47878edd087601942f9408b84e2022a055c3fd1e11019628c8573040a156c03280bb1e0d019603280a50b1e095413c8eeb0a32155c04380a50ae602ac6a38f071d9a020c01c884924ee117c08987a50cbe079c92d825b296e09f410480e68157146404385731df60904783843b007202ac424927708be1d9c3d2878724b6520ca5b40bb8792365a055c43b0a321794424811310821d6a030c11500c209e2053cbcd16ce000451880d903ea041c387871525a21fc4420869f09c5022e75c808981fa3c442ee8f0680cb18347884061851a0194157835b07820f0c030854d018d0206a7d822e80f301dc1b7403b80da130c01d84c7022100ee01d8025038900ee01386e3021e0a8c26382ab0902363c13885f90552376c5fa80a50436078403c86710ce6161c0f2802505b6242c46e803b0b4e252a03cced3045d00ee155817705ba043c2f1807702061c4c394875302de093401d8d85077901b6301802680bb1854565404f8c5648ca005d1d500ba01b48cf811523ee21243d488070f5e1c343d287b10876013c84f8d8500f23c3410080390792002c8f28089275a2e7458a8d23044a17040f3806f0f7e1bac40c8735026d002e027807900da467c08a805d2ae602948f6800b08820094040405d81fa475402e91f880db01b4027c0fd23f2013c8f9406d81fa427c178806d1b0a4752036c06d23aa47b421d8fa504e2427c1ff890e810309e414682af05d2268a02dc29f05d1013e02d804f1e1a01e61ff91ec80db005c8fb405b8a4e4752027c05b009e01e48ea8125087647dc08a80c9233d013e03691d5005e04941e78167233e0454001805b23ee21243d287cf24e2128c045836106ca45c418d83c31a8e43d4101804f0dd60204044826323c901b68ea802f024a0f3c219927d0f4a02ec03c805b014e01b4b2580aa814f467c08a91f7000610cc93e87a50f9e52843d5880f0016029c33b80aa814f04ec3158637250e28ba03cc12523aa02ec8cf927d0f4a1ebc3818725005e0f3c3b5814105c2351c87a8203009e1bac03c80a700b502ee0b387dc8017002c8f640ab84d244e202ec05b0bba427a02dc2711f49014e28e92f0807f0ffc013c02700ba00fc02d80531fc209ac055405d807e016c0298123042204440859688807f016c1358123021e017401f904d0bba48e201fc123004e042c135805d1a9a1d1c40382270bc60f7c01f811f027100fe1518027007e091491382c500ca025c223967f039d017601380ba80a7043c02d82710196030c06781230556178c08581191a9a1d1c4038121247206bc0d883df244e59fc029803f048a0b1402e81ce8243048c08c8129024204e62ee80fc8253048c08781190bba4132090c12300b609c40858119044e047e2f1809c8233043c02d827102464b7c113819b06d102ae02d810f055641d405584330fce2452055c10f217a048c01e85e30be500fe0558027217647b401f82f9246d00fe055810f246a048c08c91530bc6009c85d803f0ae6051c1e5411984d6016a055c05b0232155c01380ab094e2aaa055c1190156155c1a64119815608f408c812105ee047a090c4a721e5047e09193d50155046609180ab0aae009c44681a88157046402b80270156426c7f0812302a242fa08cc02704d602ee08785e30246089c05d40ab8156009e13880268157043c85e855708b6016c08784a72751016e055805b022f4f5409140ab804e042a02dc123021e009c2f18057217a42fc48988490f52201c945909a804f178c02b802700b602ac0918039087609a409192fb09d615cc8a9912b22ae193c2b240ab80b6009c08791bd11da016c013810f237a48d41c08241221d016e154805b021e009c08b8f270156015a08bc057024610ec01c85e3022d009e2ab8026822f09a42f9810d9ffa455c0a89136804f14bc00a810f0bc6015c2b3810d004e0cec091802b08764bec2b685f70c020aa40e3410d8546100c0d182690a5e159c151840316d600540e287bb03020684154810f022e19ec0868aad023d03e646182d6813b4a4404e874909e6110a02bcfc91e8a048409180f91e8a045496f805726ae3f0a07ccfc91f863e547a282f50246149c9ab80579e8a04a409180f91d36059c7ca800306ca0d841858fc902323e0c6a383191ed6090c7e2932107f200047dc868f0f4a1bb43a7857500ae114c13d957507820f0c1548379029d04660918fc91d36059c7ca812900060d84185803d10be192a07cc0f906b204642018119008a3f1408c8f95048e3d641c082411ed5046608c81299f923d6409185dd1e89046608c80031f923d14519812185f63e8a08cce9b1f2a059c7a240f9808a3e52063c30706f6017a04ec68b07950006000800b018e02741388ebf1e52048c2ee8eac81c7048c85e909b217e245415b40c7813a09ac13880f90016048c01980e3023242f485f909b20ea031c590411980160274091800b075a4f52063c00b01c6048c01990bd217e42e42cc860b018e048207cc09d04e209ac00580e3024600cc1d693d50177426c85e9075217e02d6345833e813b002c000809d05e6038c07c81230a5602d494787af0e1a) (ReplayFast.packedGroup 6 0xa8e0078c7484ef003c5aa4235801e2bca0ecc00f03b1074600781d0839f003c0e741a9801e06a2118c00f154d08be0078c4e8443003c5e6420b801e31220ffc00f15d507a60078ab283c3003c5cb4147801e051a0a1c00f028506660078c7a82e7003c60b416d801e2e420a0c00f15e104e600788c08233003c4e84109801e2312082c00f190903ee0078bf281a3003c0a040cb801e04e2053c00f159d025e0078b5a812b003c08c4093801e2bea048c00f190d0106b29832305ea5632015c00f070d009e0078271002e024400880130056010406680cb0ebe12ec049809505aa025c37281ff06c60ec432d95430332017c013967d25724b5c2338d930809025e00b817302920b5413882630d3219cc9a181051da6009e135800f002e09c4155829d004e03ea04ac0930122004c00b827106ca1b9404a81730caa2e8c0f240958122033425d8011002e1d7c04983650dca098c015801302e62e8c0f2829f002e0d9437286990cde2e8c138852b14660d841858681012a03ec1fe83f30a660b0c10d8097014e0f6c3d287ab0ee2203c06890c12bde4202068c37505761dd2053d07d215229f484a4097801e005c9ea892b0ac60924053409384e2024406680cb0976005c3af801300220c2404986e5078a09ac13181c9039a4c440b981e081270c24abe88dd066e003c1508a330a2e109c0d640918126131c26180d1012209ac1628109056a025c00b81730ebe05b40f0c1e1066a237437283c503ca55b20f0c00f002e09c418688a5139105b656a8093898e130c13582710126003c26384c301a2024404b816d04d6005c13881730caa0c340e2c03101f7045c071409381a2024c04882c50212005c18782bd01f60c6402f836302e61b94105416d8986131c162836c807b466c8d09125007a17ca087c00f17a216645e640e9801e0d44569409f801e062c57b859915e5009e007844b0231003e013800e8137085410b8193048900fe833868b00772f6c0b6836a804b11e40749108801f0094154800f2376003c0818d99007e003c081833f038a086c62a81b118c207cc64e879725a20a8c9bd8b80801f003c04d803b021e54ba04dc00f0076043c04d8a0907e1026e125803f001e00ec08788fe80db3da47b784351ecd003e19f800f021e168401d82788033140c27d882c801f027c007842b07ca003c151895f0389003e01f81c505520a8c00c800f054a0b2417880f9016212ec04d401984621604117400f8b42507c154800f003212f4060401983d2466a007c03f00da00ec2d0810f0546507c0e2958d115e567c1fa8b950c0a59ec13b81e1046a003c00c842d0ada13ec10c82d5044246b47c79161134e46a2110c03b021e147419e843b1f223e5c1108f7c867b46c48e19163044314ec6e841e98076043c2f191251f1a46844578bba838307fc0e0414581ae041a01dc03f007504160f4835b03c900ee012803a816b0194124800a807702d415482a30076029419f809b85e222f40a28105067a088404d8b76816b09c41358031021e178c19b83b9077a424c843906d016a42121dec5e327aa46bc04e919a877346b49ea909086d30da48d4409b81b60364a25877f00aa2a4204bc09701a1018e04d8062875b048c1ff83a7874e005c78143a7875a0e9c13883ad9d6e3c1477e85dd06010e9e1348edb1d263bf401c85230b1e22a442487a90d3601921d2c24921fd040e6148103031608e4616417d82fa09720b5c16b072f533424f43938ac60e4a150ca3305422a8411c8bb487272b8c27086a5078d009e240802686f716d410443758a4e57aa00ac01700290dc601382aa846b1b0411a401f822a007a0acc1591e650be60048852841f083c17c43698a420ee2025c205009509de302827686a31664567422b84560aaa1a6d259037e5172116c21b0539017e116805e867f11ec0134061987e30ec5988c3915ce138a018c37100620efa000c00100c10cf600083a4865f00041f140638002018a167c001059d0c3e000832e83ef00040fb419580020c3a00ac01503290cee0008a408637005439b422180020882026c0010099057e00a815e83f700040fd43118002151a082c00102090b9e00082e6810b0054042430d8002133216fc00105bd0c1e0008310852f000414b41d78002075a17cc01513750af600082bc85e700542db42f18002259a172c00113210b8600a899285bb005446542d9802a144216bc00114390b160008d8e856f0004a8642b58002376a157c0012649034600080d081ef000407b42ab80020aba0ffc00103fd0a9e00089fc85430004514427d800228ba139c00113d900a600a802884df00045224265800227c2122c015095108f60008a02846f000450a422780022892109c001142d08260008a1e8407000450c42018002292a0fec001140107e60008a7083df000453141e78002299a0ecc00114c907460008a6e839f000452941c7800228da0d8c00114b106be0008a5c8353000451841a3800228e20d0c0011435067e00089ea833b00045114197800227ea0c8c00113dd060e00089fe82ef000453b4175800227a20b7c0011421059e0008a0c829b000451d4147800229d20a1c001144105060008886827300044414137800227ca094c001149904860008a50823f000452a41198002121a088c001147d040e0008a4881cf000453940c98002))) (q (q (ReplayFast.packedGroup 6 0x1c5c40894230672199457a40e38a8a077c075405380a60d641a181e88067048c6c28ebf0066038a01fc03f2ae503a60c581b106764f64a1140dba3923e7489891cb0a32021c22f91ae819312cc6a240a784d20a34759407986ba223a007c059068e00d419884c7107e017415e82ab001e0cb415c86c1017a07ec061400f8556017400b8293051a003c03c8325029101e6114869d06560b0418d8579042a00a416c80a3042e088c1224061800600d202ec15b02ba0c6c4ef405980f201642b1805d00c2029c0468d8b158d029e03c805900ba018416f8239090a0802030c121159a18a4618405d80b201e402e8121159a5a9c61d405d80b20b7c03c805d0ac60d6411c8e5d0251017602c80790ac602349be805d020603a403c85910b2e22ac453808d00b20b142b182df15924d9c4fb813328fe18dc3f787f10b7e131c07c87d90e2a02ccb4e80b1016e070c06a8073072e0d3202ec059058a01e42b182df002e11d425c84c306e213142378407019204dc03086371cba11541ac80f90d06017202cc2df00f2312c08f8ad100ee029c08180db186a11d402c837081b75a6408f405980f20b7c08f8ad100ee029c0818059188a312c36e84c3075e13146298407153e2cda053c059188a312c36e811f26ce5a743f593eb24a24da459b87df16fa02940df80db186a029c20393ab28be314ca0a8bfe814f005c237926307ee23fa03cc22f0416073c0fa832300f2029a09bc37128c200e41fc88f70742002485e40c995a60324b538c3e82670c1c1c98ad080f70f0c03d40f58bbe03d4b309260821f00e4204410d80723b5207dc2db01e5013e0278359011903ce0a4803480c7119c03140f1ab720e0a061c337061200d2046c08d02ea0a5c153819709c21fc440a80c3026e060c1a580f28187065c1d9813705e23662046c2a7032e1b7404680350306131c0fe8623098a062c2cc84bd0186198496d868c811b131404684c703f90236046818303160a9c2cc80fb01e20a7c0cf85630752170c10385ea81f7198425e80c281e70a7c0cf40f18306062c15381970ac60e8a046c18b032e0a9c2cc8137011a1fb440f83b704ca052415f82ad032102f6078831b2d710236153819705be138202ac56313ed00d651980bd006a09cc02a829f146602f40468035046e09cca8e87f1102a0d2a02ac055054102f605e803501e628cc11c8a8a81e700d40fa9419011902f6046803526ce1fdc3d0829f0542245c21e40b780de0512046c035146606a40468230816702c4a2e408d83ea595c03c4035954a595c01a822104fa09a404682a1055610f43cd879d0ea620545198035042208842b18971049e08b45e24035844209f401c8017006a023415081f3016626ac7938249217902ce13e8221006a0234150801702464b7c01c8aa50dbe01dc13a83490c8e019406a81a70876117a046c221011a09f201ac22104fa00d4046caa5053e023201ac27d04420a8421e879f0e2e07cc36f8039126e005c552807704ea0d243238489028a00d406a8bc508ea2efc4db8b0f016e131c0878f2a811b2d9406c94230e2e20641a58a3280ff00e41d3406b94660e3460440598976314c08f822f189612f459b94550dba07dc02c93eb16f9016625c84bb18a6047c11784bd166e040c079941717fd014e07d83410549013e0c183410299013625c86790129012604b816f16ae0c9c5a3404385f640444398f3b1fe61fec80440418a06108c00a84ca807b0e44137403980d6100c1ff83fb007210cc022825705ca01fc046804304d20e04026836d0092016408682ab008211c435986bb2c0a131426192c310fa02cc0e48383009e0b2c19a82db075a0c0451981590ac60d9401e404f88a60b5410b80df0c12013c09983ad00a6579405e87a50dda05642b18803007a1a2c8d841599f32001c005413384b204cc005868b242e001c7e64133848225dc880868b21d9013e18080fd04b21a2c81d897720a5010612b83ff007201fc04683fb008609a41c0810d055604cc27d8219008a10cc201804f00820c02027c04f00ad04ce03f803907fe0f9412b843080830104825410d86da01641f29461053e0d1409988c7038102361ff8045080607ac03f83ff00ae048c12b84030a3e00e4022843307360ccc003404184823fba01cc04504ae01fc1ff80570246100c01c837104f602348de88490f4a496c020408d87fe00e412b807f080646ec906808d048e0e04489404184b644ac13481b880730ffc03f83fb0806048c12b92df00ae00e41ed87ab101e01043d281b5069e0c241d5804f070202cc825904d1ffa4124882848c809f01ac09192df00720f6c3d5880f009e1e9416a83090756001c1c091ed01660434427848d23d5013e8de8159246621dc17a862a8083095c02b812308765634020965310ee013a03fc04507fe100c253827100fd0ec603b81d0845709ec155400f801e08aa045c00f0115000600780008113003c0444195801e0652059c00f0165053e007814e870f003c42e41fb801e07ea188c00f06210c36007830c86eb003c232428b801e0a2a1b5c00f0c350d960078c1e835b003c0d64351801e0eea19fc00f09dd0cf6007888a8647003c6f6430b801e364a164c00f2c150b160079436856f003c15b42ab801e0aaa15ec00f0dd10a9e00782a68577003c60e42a9801e2a62152c00f15f1) (ReplayFast.packedGroup 6 0xc475d9573007e00ec1cf88430f21016e0228027006a016c0a44001806a0114013835b000604b400d803500060114013803107e60d6c1e181490a660004135805b089600fc01d8ebb05860ad426582ef0cf9000600d8045006a000c00090672ae600ec2068ebb00be054475182431fa5017e00d8f5b1fca431400581512155009e01a800305560be4013805f04d6033c14e8095179d017e01a82f9004e000c2068059066236642638035000655cc833803f00760cbc0474027806a000c018801b006a000c17c906700be09ac1f08ebb2ae60aac13d813f1192009c1358363057e01b41ec405f86c60aac187803500060be4ab98279081a097c14780870cb6017c00d957320ce05246a280c9097e025a04cc2350ac62bd204bc0c108722322013c027010d023e00d8ea31a2e3b02043c01b03ae0d44761406d819a031416e836302020a6cafe82aa805706dc1554021868e016200dc01b029200d4b59801b80da006c10880210056030a010c02100db006c16a83fd022d006e00d803506ba00e405a401b810e01b400d829f06c501b604382d5062e4f540364087810e0844184406d80da08ec1d2406d8072326a00dc08f05560ba400d8021806a00e4108835d00da03f42ee83848037023c08a82110a560b5401c82ab07660ba417e87490f1e006c0cd93d50072084449e809d071600e4010401b811e045416a82ab07660d6c174809707f20cfc1858039042214ac17e8747100e1d243c7880f0e8a1bb49ea893d013a006c1b3839d0d16008678d823b2201006e15582e90782045404c82d305fe09e4010801b01ee0ad422984330ab2561a04ec03909e9025e01c82110a560bf43a4880f006255cc833803f00764f5404e84e92bd60f4a049c3c50ebe56aa047c2110185021e01c803505d60c0417b8211121501d604a840480db08442a54025804a01b2038c06f023e19d402a40639ffe021c8214057829a00340d1404b800600d401c840500c60dd403d82e2803f047c0378055283201c42e186dd001a005c27089f70fd64b4400f804b2d6e0a12025c331048653fc0f3401f803e09a4047401f800600d4108811f00aa13843f5878525a21fbc3a9806f0b8627dc2ad855f27b65064219807106620934144937b050a01d406e801f040a15cc02b8441012e0f24a5687a500961fe4a5687a524b6024c0be40979ece3eb403383211f55024e2b994ad02fe1e941c782cc811f000c01a8039023e015427087eb25a201bc2e189f70abe4f6ca0c8071043e090c032808f01260a1c76f80dd0801024e01a80390866044c09184411e260f34755813d026a1f8a047c0571d2e3a3c2208e99281e021e04787a50f52496c403825d071e089200fc06f00aa170c968828504aa0a240e1807106621b7400b811f0aae157c2ad8279042200e40018113006a007c0438075027a09345a28168810f01bc2e192d1050a15cc102828901c22f4c414838f0cc606ec12888fd0c22019c10691cc80e702b40bd407180aa0234a04806e80ab0aac02a8331001a01bc08f8147054a066403b93b30e561c540bd4055801a01bc08f8147054a066403b815300fe595c02981630576015404b84c706d64e1c0bd405581b20ea408f8179023a1c3c0bd400d80de0154006808d023e1b6427187f10e2a0364083807308fe02dc09c81090fd64b443f788270fb2005c0ff86372cbe4dec42082830d46171c2e580870126092c32880b90c1601c4293812307fa21f205cc637093a127c1f481550ddd024e31b81390212047c36c84e30fd61f7c3f787d92b9e397428d80710c3a182c049849f097606f4256814080e31d0410686f702aa1282006c055023e1b6427187f10e2a1fac96887ef104e1f64037835902f6034406581d90c6e32b4ae794ff1cba1ce4a9c81250c16146c03a80712cbe15749bd83e9041a1ee42e394a30019015608f806f0b860152059c29f00dd02c61ad8034815f09dc0b38cb3163102a608283590469029605c808c80df01bc5c9806f014a2e64058806f014a2e6405981e1153601dcb4e84c716050296059806f03c22a6c0f68077124a248405283e71eba13842cc855b0abe1a942de87ef24a24da409887290fb202bc05481c301ae05ac5c640a5802e02cc03781e1153601dc081936724a24da43f580a5037e512c3ef847508a2101c20d93ab171d02ce0ce806f82860dec0a180d500ee225c44d8133016604a408f806f0206158c571937d1b161a942de85bf0b2a2a4423a812310661e943fc861d08a903560a181330ac602341ac92870c6e0682059c06f0163130c081406f828603fc03b81330ac60dec1f38129023e27dc25d8a9526fa165c2df85bd0d46225c44d807300de1b5ca3f84c7024202c405987d1069a0354a6640ff828604cc2b1808d06b20dec08f951d0fde27dc41380fe8287050c0a28a9704125a9c5c541458286056411c8897023e0514229856326ce51fc57193690fde1fc435285bd0b7e070c06b87d9102a17b42908a932852077424f4159823e050c36b8563011a0d6493581a0828b050c2b18145023e056411c84850405056604682d11521051654b82090c522e1a0a1c143055205b40fa835906dd04de4cf824b047e445a099c14300ee0aa2094c22700ee2a72090c23d00ee29e208fc1f503e20232081cb810426062c11c8b8481d703642e1876d25a2)) (q (ReplayFast.packedGroup 6 0x277c000800b02ae0adc204400b8436002c0008003000e02cc01e85c31b221b34b5484c5008200541ac803b02ee01c40fc40158b860234420876501d6027c1258656801700040018007016601fc01285c3060200bc10d803504e209a46c886cd2d52066c00b84c510fa002c0b28077002a4f6c25582ae802b0054acf85990ac605da00ac0ab01b61a2c063400b811a062c3da8765115e0da48d740078072001c005800f80023acc138896d04d2005c007807f0602279487181a705f6472c33b91308017000c00080b30436001c00b80c304e209a400780b90986002a007c2ed0175002e03f830101720094219800f0276002c17d80da801f170c04680a510825064075806700bd001e001800f0002005c05a8083010e030c022803f0042012c01183c50dca12ec34c80150126078c0e481cd0cba028410d80a3080e00dc03f8025000e567c2b18195055e305436e94192cc60192012c055004900de01e85c3009200ec4209419006d012632e808d00ca0d640ca840b03f101060c58359007606ba01ec055015100de04c80ea804700040108039018600fc0228083016a005c0118085006e110420440378002008401180b50106030c0228017007e0214265810f07e60254026842505c1008e0078003000200840538087009600e410d9283080a008c01b843308ea001c05d8041011a0d64024803d02ed01062e1803b014a50640c74007802e21f400080c3010602d4007807f0602014c0558007046601f47cd40078e12001c8d44037810e016c061803f008a01d406f82f308e6132c02080ef0135008e02a8235012204140e88119054605cc0d582768043000c000803901860114043800f002e008437284c317461a6400a866d01020b0c1f6809508110086000800f007200840418017004625b4027887d006d013e08680bb04b21a2c09b40378b8601fc18089e521c6069c00387b508760b3c9ed80ae8047000400780390042021c05a821b2506049c282808106ce507c20284cb12ae10cc01180bb04b21b44028804e804700040078021010e0ac403f803700a606fc0de802300ad01462e183a90eca00ec42086850566014201bc0010106005c00180390606003c01080c3016a0ecc03f830100a6023402b80ab059e05843fa803704663e4c072884480a701dc42c80a528320262010c05300aa009403f400f8166000a000c017000100360b380bf01cd000e010800f002e000401084c700fe000c01a827104d2000402c822b1b3200341ca832e805b0b7c016400b801644947c691a123361464a6c4035802e00040614021802e000c010803481730c0420888af05f63e748e5843b235d00d600b800100720e9cabe802d805a0162001c003006900ae13d802b0069015613d805480e309ec038405784f6015a03dc2d500f502de16a80e2803f09ec00f406f817a01ba00cc2d504f6006204dc09b0069020613d8080816b0eac01a40ad84f604aa050c1930069006e00d80a0814f09ec0c08034813b006c133409780de083c01a408f84f60dda043c3050069020e56a803480f309ec09740738036244a036c57f0069001601a827b000901ae16a81e480cb09ec16b406385aa49ea02dc2c10069012e15f8034808b085c01a404384c201ba01fc215006900c600d8252800700e415580590002029c018800f000500c600082df00b20e9c016c1ad004f36641578427004b0ec411a400381f220fc1a98355000602ea006cf8d005a3e34892800b234222bc8cd825b0a32537a001c389190658345604001807200fc00082d5004e00c413880ed031a06241e081870c2e0f0c0cd84c7098a000c02d81a504c6009414f826900ca062c021838f1692003463440439812301411c81108007000416a803106c200fc1388027098a0f0c076818d03125ae410d8d4700060c7c171840500ea098c07a830d00de16ec48c818b062200ee0f680728063000401382d50caa00c401d403f807e00040218271007500fe00082d50106009c1e183c106c2010c02d8319053e09a40328045007e130c34c84bb174619bc1bc83b5004a0c541c6806b001a301201fc03f283e132c228801f00f2012a022c31905aa0cc41f9806309861a645d1807506f2118c069802508220114148406390fa00fca0f84cb12ae10cc00f806700f2167c03683d500c60bec09d915b0cee3f3a041c001008600ea03cc0790ac626e203cc091073209da012c3f102360092032c87d0002019400588e91162020c33f88fd048600b4a5688b3040a15cc1e4927721f21e942ad861e80db40e417d921880cf2bdc1cc8a8280b70b8c02d81850eea0bec47882431d49016e032824311e643e201dc01b2ae601e413f803b04860bec7e9404380020b54187805b00621954171827104d206cc18e829f00ce0064202806d174612ec14c84f90432004400988d305ce11d41408043010d01b616a805b0062195418781b3053e006418f826904e20f0c036826d06fe0a2c6e3803f08ea021a036c2d50062195414f801904d209c403682c706fa4bdc01f84b90962021e07e86ab082101b632a82711b8e12d400f805f00870614021877480bf019407e82af0ac60cf202dc2d506be0c5c0048654808b03a4006806a807f1b0c006893480630ba4149829500f5009e194800080070a7c0334001808a009c000819b006a0ecc001805b0036) (q (ReplayFast.packedGroup 4 0xfac11f83ee800f000c00080c304e2005c05a830107fa0c4a002c001000a000c06180fb0a5e0e1c19f8d5b0592004c0fd87e503b60222002c0010006030c05a8045070e0c2c1158097107e00b403f40038002100c00180010662155c00b80b307860cfc002827100c214bc6ad82c90116053c1c3801100260ff41b980070df2007c0af81db2d7252040358ba30012003404e8153169602fc63c400995ea019c1ab8af6800f0f0c2d5807b00d6018cb5c8008800b000400283fd02150016002826b000e10cc00083fd002e111c01940058002001c23083fd000602cc015833101e602c41e18557002e09e4228801f00f2023c00286991036055c00e814b0b76002c04e81d101ce068c0fc81ef0da21692005c08d05662ac44708170800f000400180b301620cfc18583c1000e02b4036800107fa0c2c00b84bd25720712003c00107fa000c059802b066203cc0588557002e001c13582b505a619f4004cba30995001e03982910316006c10e8be9013a071a001c001080600240008003008e005c11583f905f20ca41b180f300b601740378069063600a402182788007016400083310aae55f40d6879b0ea6009c01840018072002c0008003000e364435980b3001e030c941801904e203b420282b7098a0752005c003000e00d4138803f128a) (ReplayFast.packedGroup 1 0xe4003800300020cfc00280fb018614bc6ad808b04d2004c05b87e50112074c0e580f0800f001c001800101860e1c138801707fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31661 : (runProg 6 (evenMask 217) (s31661,get4 s31661 0) p31661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h84 h86 h88 h94 h100 h106 h108 h110
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31661 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R Z7080 u74 74),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4750 u76 76),(R (R Z7740 u98 98) u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1863 100),Z5662,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u88 Z2903 88),(R (R Z6512 u94 94) u105 105),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z194,(R Z4036 u112 112),(R Z7221 u105 105),Z194⟩,⟨Z1148,(R Z4912 u76 76),Z1148,Z1148⟩,⟨(R u100 Z2068 100),(R (R Z5864 u112 112) u124 124),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3177,(R Z6708 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R Z375 u40 40),Z4316,(R Z7360 u98 98),(R Z375 u40 40)⟩,⟨(R (R Z1335 u74 74) u94 94),Z5093,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u113 Z2529 113),Z6090,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,Z6826,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z632 15),Z4519,(R Z7595 u98 98),(R u15 Z632 15)⟩,⟨(R Z1496 u94 94),(R Z5477 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2733 113),(R Z6250 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,(R Z6961 u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3848,(R (R Z7117 u74 74) u122 122),(R u65 Z28 65)⟩,⟨(R u20 Z924 20),Z4810,(R Z7796 u122 122),(R u20 Z924 20)⟩,⟨Z1907,(R Z5707 u124 124),Z1907,Z1907⟩,⟨Z2976,(R (R Z6543 u40 40) u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z239 65),(R Z4072 u76 76),(R Z7246 u94 94),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4968 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2214 u44 44),Z5956,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3237 63),(R Z6730 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4361 u124 124),Z7420,(R u1 Z411 1)⟩,⟨Z1377,Z5127,Z1377,Z1377⟩,⟨(R u49 Z2546 49),(R (R Z6125 u74 74) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,Z6861,Z3417,Z3417⟩⟩,⟨⟨Z682,Z4592,(R Z7641 u94 94),Z682⟩,⟨Z1553,(R Z5519 u124 124),Z1553,Z1553⟩,⟨(R Z2777 u22 22),(R Z6308 u94 94),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3619,(R Z6984 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R (R Z7145 u40 40) u74 74),(R u65 Z62 65)⟩,⟨(R u20 Z979 20),Z4844,(R Z7852 u122 122),(R u20 Z979 20)⟩,⟨(R u110 Z1952 110),(R Z5743 u112 112),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u127 Z3057 127),(R Z6579 u105 105),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4109 u76 76),(R (R Z7282 u105 105) u122 122),(R u86 Z276 86)⟩,⟨Z1264,(R (R Z5000 u76 76) u124 124),Z1264,Z1264⟩,⟨(R u110 Z2383 110),(R Z5991 u98 98),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3257 127),(R Z6758 u105 105),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4411,(R (R Z7446 u40 40) u98 98),(R Z481 u42 42)⟩,⟨(R u20 Z1402 20),(R Z5163 u124 124),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2610 49),(R (R Z6166 u74 74) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R (R Z6891 u74 74) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z733 15),(R Z4684 u107 107),(R Z7675 u105 105),(R u15 Z733 15)⟩,⟨(R u88 Z1649 88),Z5556,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 Z2814 63),(R Z6411 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R Z7015 u122 122),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3976 u76 76),(R Z7178 u98 98),(R u65 Z126 65)⟩,⟨(R u86 Z1052 86),(R Z4889 u107 107),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2006,(R (R Z5812 u112 112) u124 124),Z2006,Z2006⟩,⟨(R u63 Z3127 63),(R Z6647 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4148,(R Z7331 u122 122),(R u15 Z317 15)⟩,⟨Z1294,(R Z5028 u76 76),Z1294,Z1294⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6030 u74 74),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3274 63),Z6785,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z567,Z4478,(R Z7568 u98 98),Z567⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5419,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u20 Z2662 20),(R Z6207 u40 40),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3524,Z6919,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z757 79),(R Z4724 u124 124),(R Z7703 u94 94),(R u79 Z757 79)⟩,⟨Z1783,(R Z5604 u112 112),Z1783,Z1783⟩,⟨Z2855,(R Z6472 u105 105),Z2855,Z2855⟩,⟨Z3735,(R (R Z7046 u40 40) u74 74),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3816,(R (R Z7097 u74 74) u98 98),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4757,(R (R Z7747 u98 98) u122 122),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1873,(R Z5678 u124 124),Z1873,Z1873⟩,⟨Z2912,(R Z6526 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z201 1),Z4040,Z7229,(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),(R Z4920 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2095,(R (R Z5871 u112 112) u124 124),Z2095,Z2095⟩,⟨Z3190,(R Z6713 u74 74),Z3190,Z3190⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4326,Z7375,(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z5104,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2533 113),(R Z6098 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3376,(R (R Z6832 u40 40) u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z646 79),(R Z4530 u107 107),(R Z7615 u40 40),(R u79 Z646 79)⟩,⟨Z1503,(R Z5486 u124 124),Z1503,Z1503⟩,⟨(R u113 Z2744 113),Z6260,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3593,Z6969,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R (R (R Z7121 u40 40) u74 74) u94 94),(R u65 Z34 65)⟩,⟨Z960,Z4815,(R Z7805 u105 105),Z960⟩,⟨Z1918,(R Z5721 u112 112),Z1918,Z1918⟩,⟨(R Z2988 u42 42),(R (R Z6548 u98 98) u105 105),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z251,(R Z4078 u76 76),(R (R Z7251 u98 98) u105 105),Z251⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z4977 u76 76) u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2314,Z5962,Z2314,Z2314⟩,⟨(R u63 Z3244 63),(R (R Z6737 u74 74) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4366,Z7426,(R u1 Z423 1)⟩,⟨Z1389,(R Z5136 u124 124),Z1389,Z1389⟩,⟨(R u49 Z2550 49),(R (R Z6130 u74 74) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,(R (R Z6868 u40 40) u122 122),Z3434,Z3434⟩⟩,⟨⟨(R Z693 u46 46),(R Z4606 u112 112),(R (R Z7646 u98 98) u105 105),(R Z693 u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5528 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u86 Z2788 86),Z6319,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3635,(R (R Z6991 u94 94) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3886,(R (R (R Z7152 u40 40) u74 74) u105 105),Z88⟩,⟨(R u20 Z986 20),Z4850,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u110 Z1964 110),(R Z5747 u112 112),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨Z3075,Z6596,Z3075,Z3075⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4116 u76 76) u124 124),Z7295,(R u86 Z289 86)⟩,⟨Z1274,(R (R Z5006 u76 76) u107 107),Z1274,Z1274⟩,⟨(R u110 Z2394 110),(R Z6003 u40 40),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3261 127),Z6764,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4428,Z7453,(R Z485 u42 42)⟩,⟨Z1406,Z5171,Z1406,Z1406⟩,⟨(R u113 Z2624 113),Z6174,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,(R Z6899 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z742 79),(R Z4696 u112 112),(R Z7686 u122 122),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5574 u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2823 63),Z6438,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3684,(R (R Z7021 u40 40) u122 122),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,Z3992,Z7186,Z139⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4894 u112 112),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2019,(R Z5816 u124 124),Z2019,Z2019⟩,⟨(R u63 Z3138 63),(R (R Z6652 u40 40) u122 122),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4166 u107 107),Z7340,(R u79 Z331 79)⟩,⟨Z1298,(R (R (R Z5043 u76 76) u107 107) u112 112),Z1298,Z1298⟩,⟨(R u49 Z2511 49),Z6038,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z6792 u122 122),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z586,Z4494,(R Z7579 u94 94),Z586⟩,⟨Z1452,(R Z5429 u124 124),Z1452,Z1452⟩,⟨(R u100 Z2685 100),Z6222,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3539,Z6924,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z761 15),(R Z4733 u76 76),(R (R Z7711 u94 94) u122 122),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),(R Z5619 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2880 u40 40),Z6486,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3756,(R Z7055 u74 74),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R Z7105 u74 74),(R u65 Z20 65)⟩,⟨Z864,(R Z4766 u124 124),(R (R (R Z7753 u40 40) u98 98) u122 122),Z864⟩,⟨Z1887,(R Z5698 u112 112),Z1887,Z1887⟩,⟨(R u49 Z2927 49),(R (R Z6530 u94 94) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4048,Z7236,(R u65 Z221 65)⟩,⟨(R u88 Z1159 88),(R Z4958 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2105 u42 42),Z5890,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3201 u46 46),Z6718,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u88 Z391 88),Z4340,(R (R Z7382 u40 40) u122 122),(R u88 Z391 88)⟩,⟨Z1363,Z5112,Z1363,Z1363⟩,⟨(R u113 Z2537 113),(R Z6104 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,(R (R Z6838 u94 94) u122 122),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z657 79),(R Z4538 u112 112),(R Z7621 u105 105),(R u79 Z657 79)⟩,⟨Z1510,(R Z5503 u112 112),Z1510,Z1510⟩,⟨Z2756,(R Z6272 u105 105),Z2756,Z2756⟩,⟨Z3603,Z6973,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R (R Z7128 u74 74) u98 98),(R u1 Z38 1)⟩,⟨(R Z965 u84 84),Z4823,(R (R Z7820 u40 40) u105 105),(R Z965 u84 84)⟩,⟨Z1923,(R Z5728 u112 112),Z1923,Z1923⟩,⟨Z3018,(R Z6562 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z262,(R Z4086 u76 76),Z7257,Z262⟩,⟨Z1235,(R (R Z4987 u76 76) u112 112),Z1235,Z1235⟩,⟨(R u110 Z2329 110),Z5972,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3249 127),(R (R Z6747 u74 74) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z4392,(R Z7433 u122 122),(R (R Z455 u74 74) u105 105)⟩,⟨Z1394,(R Z5142 u107 107),Z1394,Z1394⟩,⟨(R u113 Z2574 113),(R Z6138 u74 74),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3452,(R Z6882 u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u110 Z712 110),(R Z4628 u107 107),Z7658,(R u110 Z712 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5534,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u86 Z2795 86),Z6342,(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3642,(R (R Z6995 u98 98) u105 105),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3914,(R (R Z7161 u74 74) u105 105),(R u1 Z92 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4855 u112 112),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z1973 u98 98),Z5751,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z3092 u44 44),Z6618,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z295,Z4132,(R Z7300 u40 40),Z295⟩,⟨Z1286,(R (R Z5010 u76 76) u124 124),Z1286,Z1286⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6018,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6772 u40 40),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4452,(R Z7467 u122 122),(R u15 Z518 15)⟩,⟨Z1410,(R Z5183 u112 112),Z1410,Z1410⟩,⟨(R u113 Z2635 113),(R Z6190 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3508,(R Z6906 u94 94),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z746 79),(R Z4709 u112 112),(R (R (R Z7690 u40 40) u94 94) u98 98),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5583 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2834 127),(R Z6454 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3703,(R Z7036 u122 122),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4002,(R Z7192 u98 98),(R u20 Z149 20)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z4899 u112 112) u124 124),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2028,(R Z5834 u112 112),Z2028,Z2028⟩,⟨(R u127 Z3153 127),(R Z6667 u105 105),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4176 u112 112),(R Z7345 u94 94),(R u79 Z343 79)⟩,⟨Z1302,(R Z5048 u76 76),Z1302,Z1302⟩,⟨(R u49 Z2517 49),(R Z6058 u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3320,(R Z6811 u40 40),Z3320,Z3320⟩⟩,⟨⟨(R Z590 u44 44),Z4502,(R Z7585 u94 94),(R Z590 u44 44)⟩,⟨Z1470,(R Z5450 u112 112),Z1470,Z1470⟩,⟨(R u49 Z2706 49),(R Z6231 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,Z6934,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z765 15),(R Z4739 u76 76),(R (R (R Z7717 u40 40) u94 94) u122 122),(R u15 Z765 15)⟩,⟨(R Z1817 u107 107),(R (R Z5648 u112 112) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6496 u94 94) u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3761,(R Z7066 u74 74),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R Z7110 u74 74),(R u65 Z24 65)⟩,⟨(R Z914 u84 84),Z4805,(R (R Z7767 u98 98) u122 122),(R Z914 u84 84)⟩,⟨Z1896,(R (R Z5703 u112 112) u124 124),Z1896,Z1896⟩,⟨(R u113 Z2956 113),(R Z6536 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4062 u76 76),(R Z7240 u94 94),(R u65 Z232 65)⟩,⟨Z1168,(R Z4963 u76 76),Z1168,Z1168⟩,⟨Z2204,(R Z5926 u40 40),Z2204,Z2204⟩,⟨(R (R Z3225 u94 94) u122 122),Z6723,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u88 Z399 88),(R Z4354 u112 112),(R Z7412 u94 94),(R u88 Z399 88)⟩,⟨Z1370,(R Z5123 u112 112),Z1370,Z1370⟩,⟨(R u49 Z2542 49),(R Z6112 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,(R Z6845 u98 98),Z3399,Z3399⟩⟩,⟨⟨Z669,(R Z4546 u124 124),(R Z7632 u122 122),Z669⟩,⟨Z1519,(R Z5508 u124 124),Z1519,Z1519⟩,⟨Z2767,(R Z6290 u122 122),Z2767,Z2767⟩,⟨Z3615,Z6979,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R (R Z7134 u74 74) u98 98),(R u1 Z42 1)⟩,⟨(R u20 Z972 20),(R Z4834 u112 112),(R (R Z7832 u40 40) u122 122),(R u20 Z972 20)⟩,⟨Z1934,(R Z5738 u107 107),Z1934,Z1934⟩,⟨(R u63 Z3025 63),(R (R Z6567 u98 98) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4100 u76 76) u107 107),(R (R Z7272 u40 40) u105 105),(R Z270 u22 22)⟩,⟨Z1257,(R Z4991 u76 76),Z1257,Z1257⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z5986 u94 94),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3253 127),(R Z6753 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z470,(R Z4406 u112 112),(R Z7441 u94 94),Z470⟩,⟨Z1398,Z5147,Z1398,Z1398⟩,⟨(R u49 Z2596 49),(R (R Z6148 u74 74) u105 105),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,(R Z6886 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z728 15),Z4648,(R (R Z7667 u40 40) u105 105),(R u15 Z728 15)⟩,⟨(R Z1628 u24 24),(R Z5540 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2800,(R Z6405 u94 94),Z2800,Z2800⟩,⟨Z3651,(R Z7002 u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3950 u107 107),Z7173,(R u65 Z115 65)⟩,⟨(R Z1044 u22 22),(R Z4872 u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1993,(R (R Z5803 u107 107) u112 112),Z1993,Z1993⟩,⟨(R Z3096 u44 44),(R (R Z6631 u40 40) u105 105),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),Z4140,(R Z7321 u94 94),(R u15 Z308 15)⟩,⟨Z1290,(R Z5024 u76 76),Z1290,Z1290⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6025 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z6780,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4466,Z7486,(R u15 Z531 15)⟩,⟨(R u20 Z1414 20),(R Z5189 u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2652,(R Z6196 u98 98),Z2652,Z2652⟩,⟨Z3515,(R Z6910 u40 40),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4716 u112 112) u124 124),(R (R (R Z7696 u94 94) u98 98) u122 122),(R u79 Z750 79)⟩,⟨(R Z1735 u36 36),Z5589,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u127 Z2847 127),Z6464,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3719,(R (R Z7042 u74 74) u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4020,Z7215,(R Z163 u36 36)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z4906 u76 76),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2060,(R (R Z5859 u107 107) u112 112),Z2060,Z2060⟩,⟨(R u127 Z3164 127),Z6702,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z353,Z4185,(R (R Z7352 u94 94) u122 122),Z353⟩,⟨Z1306,(R (R Z5054 u76 76) u124 124),Z1306,Z1306⟩,⟨(R u113 Z2525 113),Z6070,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R Z6817 u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z621 15),Z4510,(R Z7589 u98 98),(R u15 Z621 15)⟩,⟨Z1492,(R Z5460 u112 112),Z1492,Z1492⟩,⟨(R u49 Z2719 49),Z6243,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3561,Z6943,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z786 79),(R Z4746 u76 76),(R (R Z7731 u94 94) u122 122),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5655,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u88 Z2895 88),(R (R Z6505 u40 40) u94 94),(R u88 Z2895 88),(R u88 Z2895 88)⟩,⟨Z3765,(R (R Z7072 u74 74) u98 98),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R (R Z7081 u74 74) u122 122),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4753,(R (R Z7741 u40 40) u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5674 u107 107),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u88 Z2904 88),(R Z6522 u94 94),(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨(R u1 Z195 1),Z4037,(R Z7226 u122 122),(R u1 Z195 1)⟩,⟨(R Z1150 u24 24),(R (R Z4917 u76 76) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u100 Z2069 100),(R Z5865 u112 112),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3182,(R Z6710 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4320,(R (R Z7361 u98 98) u122 122),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5100 u124 124),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u113 Z2530 113),Z6092,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,Z6827,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z633 15),Z4520,(R (R Z7596 u98 98) u122 122),(R u15 Z633 15)⟩,⟨(R Z1497 u94 94),Z5478,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2738 113),(R Z6252 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3579,(R Z6964 u40 40),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R (R (R Z7118 u74 74) u94 94) u98 98),(R u65 Z29 65)⟩,⟨Z934,(R Z4811 u124 124),(R Z7800 u40 40),Z934⟩,⟨Z1911,Z5717,Z1911,Z1911⟩,⟨Z2978,(R (R Z6544 u40 40) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z244,(R Z4074 u76 76),(R (R Z7247 u94 94) u122 122),Z244⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4970 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2295,(R Z5958 u74 74),Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R Z6731 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4362 u124 124),(R Z7422 u122 122),(R u1 Z414 1)⟩,⟨Z1381,Z5129,Z1381,Z1381⟩,⟨(R u49 Z2547 49),(R (R Z6126 u74 74) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R (R Z6863 u40 40) u105 105),Z3418,Z3418⟩⟩,⟨⟨Z683,(R Z4600 u107 107),(R (R Z7642 u94 94) u122 122),Z683⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5520,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2778 u22 22),(R Z6310 u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3620,(R (R Z6985 u40 40) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R Z7149 u74 74),(R u65 Z64 65)⟩,⟨(R u20 Z980 20),Z4846,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1954,Z5744,Z1954,Z1954⟩,⟨(R u127 Z3062 127),(R Z6580 u105 105),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4110 u76 76),Z7290,(R u86 Z281 86)⟩,⟨Z1265,(R Z5001 u76 76),Z1265,Z1265⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z5992 u98 98),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u127 Z3258 127),Z6761,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4418,(R Z7450 u98 98),(R Z482 u42 42)⟩,⟨(R u20 Z1403 20),Z5164,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2621 113),(R (R Z6168 u74 74) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,(R Z6893 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4688 u107 107) u124 124),(R Z7676 u105 105),(R u15 Z735 15)⟩,⟨(R u88 Z1650 88),Z5558,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2815 63),Z6416,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3672,(R (R Z7016 u40 40) u105 105),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,Z7180,(R u65 Z127 65)⟩,⟨(R u86 Z1057 86),(R (R Z4890 u107 107) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2007,(R Z5813 u112 112),Z2007,Z2007⟩,⟨(R u63 Z3128 63),(R Z6648 u40 40),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4154,(R Z7332 u94 94),(R u15 Z318 15)⟩,⟨Z1295,(R (R Z5030 u76 76) u107 107),Z1295,Z1295⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6032 u74 74),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3292 127),(R Z6786 u40 40),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z568,Z4480,Z7576,Z568⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5420,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u20 Z2665 20),(R Z6208 u40 40),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3525,Z6920,Z3525,Z3525⟩⟩,⟨⟨Z758,Z4726,(R (R Z7704 u94 94) u122 122),Z758⟩,⟨Z1785,Z5605,Z1785,Z1785⟩,⟨Z2859,Z6482,Z2859,Z2859⟩,⟨Z3737,(R (R Z7047 u74 74) u105 105),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R (R Z7100 u40 40) u74 74),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4759,(R (R (R Z7748 u40 40) u98 98) u105 105),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1874,Z5679,Z1874,Z1874⟩,⟨(R u49 Z2920 49),(R Z6527 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4042 u124 124),Z7230,(R u1 Z206 1)⟩,⟨Z1155,(R Z4952 u76 76),Z1155,Z1155⟩,⟨Z2096,(R Z5872 u124 124),Z2096,Z2096⟩,⟨Z3195,Z6714,Z3195,Z3195⟩⟩,⟨⟨Z380,Z4328,(R (R Z7377 u40 40) u105 105),Z380⟩,⟨Z1341,Z5106,Z1341,Z1341⟩,⟨(R u113 Z2534 113),(R Z6099 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R (R Z6833 u94 94) u105 105),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z647 79),(R Z4532 u107 107),(R Z7616 u40 40),(R u79 Z647 79)⟩,⟨Z1504,(R (R Z5495 u107 107) u112 112),Z1504,Z1504⟩,⟨(R u113 Z2745 113),Z6264,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,(R Z6970 u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3862,(R (R Z7125 u74 74) u94 94),Z35⟩,⟨Z961,Z4817,Z7815,Z961⟩,⟨Z1919,Z5722,Z1919,Z1919⟩,⟨(R Z2989 u42 42),(R Z6558 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z256,(R Z4079 u76 76),(R Z7254 u98 98),Z256⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4980 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2316 u46 46),Z5964,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3245 63),(R (R Z6738 u74 74) u98 98),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4368,(R Z7427 u40 40),(R u1 Z426 1)⟩,⟨Z1390,Z5137,Z1390,Z1390⟩,⟨(R u49 Z2551 49),(R (R Z6131 u74 74) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3436,(R Z6872 u105 105),Z3436,Z3436⟩⟩,⟨⟨(R Z694 u46 46),(R Z4608 u112 112),(R Z7649 u98 98),(R Z694 u46 46)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5529,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u86 Z2789 86),(R Z6328 u105 105),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3637,(R Z6992 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3894,(R (R Z7155 u40 40) u74 74),(R u1 Z89 1)⟩,⟨(R u20 Z990 20),Z4851,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u110 Z1965 110),(R (R Z5748 u112 112) u124 124),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3082,(R Z6599 u122 122),Z3082,Z3082⟩⟩,⟨⟨(R u86 Z290 86),(R Z4118 u76 76),(R Z7296 u94 94),(R u86 Z290 86)⟩,⟨Z1282,(R Z5007 u76 76),Z1282,Z1282⟩,⟨(R (R u110 Z2398 110) u112 112),(R Z6004 u40 40),(R (R u110 Z2398 110) u112 112),(R (R u110 Z2398 110) u112 112)⟩,⟨(R u127 Z3263 127),Z6767,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z512,Z4436,(R Z7461 u40 40),Z512⟩,⟨Z1407,(R (R Z5179 u107 107) u112 112),Z1407,Z1407⟩,⟨(R u113 Z2632 113),Z6176,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,(R (R Z6900 u74 74) u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z743 79),(R Z4704 u124 124),(R Z7687 u122 122),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5578,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2824 63),(R Z6446 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3686,(R (R Z7026 u105 105) u122 122),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,Z3994,(R Z7187 u122 122),Z141⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4895,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2024,(R (R Z5824 u107 107) u112 112),Z2024,Z2024⟩,⟨(R u63 Z3140 63),(R Z6662 u105 105),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4168 u107 107),Z7341,(R u79 Z335 79)⟩,⟨Z1299,(R (R Z5044 u76 76) u107 107),Z1299,Z1299⟩,⟨(R u49 Z2514 49),Z6042,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z6807 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z587 u44 44),Z4496,(R Z7580 u94 94),(R Z587 u44 44)⟩,⟨Z1455,Z5430,Z1455,Z1455⟩,⟨(R (R Z2695 u84 84) u124 124),Z6224,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3540,(R Z6925 u40 40),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z762 15),(R Z4736 u76 76),(R (R (R Z7712 u40 40) u94 94) u105 105),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),Z5622,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2881 u24 24),(R Z6492 u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3758,(R (R Z7057 u74 74) u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R (R Z7106 u74 74) u122 122),(R u65 Z21 65)⟩,⟨(R Z889 u22 22),Z4767,(R (R Z7756 u98 98) u105 105),(R Z889 u22 22)⟩,⟨Z1891,Z5699,Z1891,Z1891⟩,⟨(R u49 Z2930 49),(R (R Z6531 u94 94) u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4050 u76 76),(R Z7237 u122 122),(R u65 Z225 65)⟩,⟨(R u88 Z1161 88),(R (R Z4960 u76 76) u107 107),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2107 u42 42),Z5906,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3203 u46 46),Z6719,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u88 Z395 88),(R Z4348 u107 107),(R (R Z7387 u105 105) u122 122),(R u88 Z395 88)⟩,⟨Z1364,Z5114,Z1364,Z1364⟩,⟨(R u113 Z2538 113),(R Z6106 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3394,(R Z6840 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z658 79),(R Z4540 u112 112),(R (R Z7622 u105 105) u122 122),(R u79 Z658 79)⟩,⟨Z1512,(R (R Z5504 u112 112) u124 124),Z1512,Z1512⟩,⟨Z2761,Z6282,Z2761,Z2761⟩,⟨Z3604,Z6974,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R (R Z7129 u74 74) u98 98),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z4824 u124 124),(R (R Z7821 u40 40) u105 105),(R Z966 u84 84)⟩,⟨Z1924,Z5729,Z1924,Z1924⟩,⟨(R u63 Z3019 63),(R Z6563 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z265,(R Z4088 u76 76),(R Z7265 u40 40),Z265⟩,⟨Z1248,(R Z4988 u76 76),Z1248,Z1248⟩,⟨(R u110 Z2330 110),Z5978,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3250 127),Z6748,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z460,(R Z4400 u107 107),(R (R Z7434 u94 94) u98 98),Z460⟩,⟨Z1395,(R Z5144 u112 112),Z1395,Z1395⟩,⟨(R (R Z2593 u98 98) u122 122),(R Z6140 u74 74),(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,⟨Z3455,(R Z6883 u122 122),Z3455,Z3455⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4634 u112 112),(R Z7660 u40 40),(R (R Z718 u74 74) u94 94)⟩,⟨Z1606,Z5537,Z1606,Z1606⟩,⟨(R u86 Z2797 86),Z6344,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3644,(R Z6998 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3918,(R Z7170 u74 74),(R u1 Z101 1)⟩,⟨(R (R u20 Z996 20) u24 24),Z4856,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1977,(R Z5752 u124 124),Z1977,Z1977⟩,⟨Z3093,Z6620,Z3093,Z3093⟩⟩,⟨⟨Z300,Z4134,Z7304,Z300⟩,⟨Z1287,(R Z5011 u76 76),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6020,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),Z6776,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4454 u112 112),(R Z7471 u40 40),(R u15 Z519 15)⟩,⟨(R u20 Z1411 20),(R Z5185 u124 124),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2636 113),(R Z6192 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3510,(R Z6907 u98 98),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z747 79),(R Z4710 u112 112),(R (R (R Z7691 u94 94) u98 98) u105 105),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5584 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2837 127),(R Z6455 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3704,(R Z7037 u74 74),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4006,Z7194,(R u20 Z153 20)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4900 u112 112),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2029,(R (R Z5853 u107 107) u112 112),Z2029,Z2029⟩,⟨(R u127 Z3154 127),(R Z6668 u105 105),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4178,(R (R Z7346 u40 40) u94 94),(R u79 Z344 79)⟩,⟨Z1303,(R (R Z5051 u76 76) u112 112),Z1303,Z1303⟩,⟨(R u49 Z2518 49),(R Z6060 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3323,(R Z6812 u105 105),Z3323,Z3323⟩⟩,⟨⟨(R Z591 u44 44),Z4504,(R Z7586 u94 94),(R Z591 u44 44)⟩,⟨Z1471,Z5453,Z1471,Z1471⟩,⟨(R u49 Z2707 49),(R Z6232 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3557,(R Z6936 u98 98),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z766 15),(R Z4740 u76 76),(R (R Z7720 u94 94) u105 105),(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5650 u124 124),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6500 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3762,(R Z7069 u74 74),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R (R Z7111 u40 40) u74 74),(R u65 Z25 65)⟩,⟨Z917,(R Z4807 u107 107),(R (R Z7768 u98 98) u122 122),Z917⟩,⟨Z1899,(R Z5704 u112 112),Z1899,Z1899⟩,⟨(R (R Z2961 u105 105) u122 122),(R Z6537 u98 98),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4063 u76 76),(R (R Z7241 u40 40) u94 94),(R u65 Z233 65)⟩,⟨Z1174,(R (R Z4964 u76 76) u124 124),Z1174,Z1174⟩,⟨Z2205,Z5942,Z2205,Z2205⟩,⟨(R u63 Z3232 63),(R Z6724 u40 40),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z401,(R Z4356 u112 112),(R Z7413 u98 98),Z401⟩,⟨Z1371,Z5124,Z1371,Z1371⟩,⟨(R u49 Z2543 49),(R Z6118 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R Z6846 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z671,(R Z4548 u124 124),(R (R Z7633 u94 94) u98 98),Z671⟩,⟨(R Z1521 u22 22),Z5509,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2774,(R Z6292 u122 122),Z2774,Z2774⟩,⟨Z3616,Z6980,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R (R Z7135 u74 74) u98 98),(R u1 Z43 1)⟩,⟨(R u20 Z973 20),(R Z4836 u124 124),(R Z7840 u105 105),(R u20 Z973 20)⟩,⟨Z1943,(R (R Z5739 u107 107) u112 112),Z1943,Z1943⟩,⟨(R u63 Z3030 63),(R (R Z6568 u98 98) u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4104 u76 76),(R Z7275 u40 40),(R Z271 u22 22)⟩,⟨Z1259,(R Z4993 u76 76),Z1259,Z1259⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z5987 u94 94),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3254 127),(R Z6754 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z471,(R Z4408 u112 112),(R Z7442 u94 94),Z471⟩,⟨(R u20 Z1399 20),(R Z5159 u107 107),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2597 49),(R Z6160 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R Z6888 u74 74),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z730 15),(R Z4676 u107 107),(R Z7670 u40 40),(R u15 Z730 15)⟩,⟨Z1629,Z5541,Z1629,Z1629⟩,⟨Z2806,(R Z6406 u94 94),Z2806,Z2806⟩,⟨Z3661,(R Z7008 u122 122),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,Z7175,(R u65 Z116 65)⟩,⟨(R Z1046 u22 22),Z4873,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2001 u40 40),(R Z5804 u107 107),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3097 u44 44),(R (R Z6632 u40 40) u105 105),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4142,(R Z7322 u98 98),(R u15 Z309 15)⟩,⟨Z1291,(R (R Z5025 u76 76) u112 112),Z1291,Z1291⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6026 u122 122),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3271 63),Z6781,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4468,(R Z7487 u122 122),(R u79 Z550 79)⟩,⟨Z1421,(R Z5190 u124 124),Z1421,Z1421⟩,⟨(R u20 Z2654 20),Z6200,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3517,Z6914,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z751 79),(R Z4718 u112 112),(R Z7697 u94 94),(R u79 Z751 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5597,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2849 127),(R Z6466 u40 40),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3722,(R (R Z7043 u74 74) u98 98),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4028 u107 107),(R Z7216 u94 94),(R u100 Z174 100)⟩,⟨Z1129,(R Z4907 u76 76),Z1129,Z1129⟩,⟨(R u100 Z2062 100),(R (R Z5860 u107 107) u124 124),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3165 127),Z6704,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z354,Z4186,(R Z7354 u98 98),Z354⟩,⟨Z1307,(R Z5055 u76 76),Z1307,Z1307⟩,⟨(R u113 Z2526 113),(R Z6075 u40 40),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R Z6818 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z622 15),Z4512,(R (R Z7590 u40 40) u98 98),(R u15 Z622 15)⟩,⟨Z1493,Z5461,Z1493,Z1493⟩,⟨(R u113 Z2727 113),Z6244,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,(R Z6945 u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4747 u76 76) u112 112),(R (R Z7732 u94 94) u122 122),(R u79 Z787 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5659 u112 112),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u88 Z2898 88),(R (R Z6506 u40 40) u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3767,(R Z7074 u74 74),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R Z7095 u74 74),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4754,(R Z7745 u98 98),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 (R Z1867 u98 98) 100),(R Z5676 u112 112),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R u88 Z2905 88),(R Z6524 u94 94),(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨(R u1 Z199 1),Z4038,(R Z7227 u94 94),(R u1 Z199 1)⟩,⟨(R Z1151 u24 24),(R Z4918 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u100 Z2075 100),(R (R Z5869 u112 112) u124 124),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3186,(R Z6711 u122 122),Z3186,Z3186⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4322,(R Z7363 u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z5102,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2531 113),Z6094,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R Z6828 u122 122),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z634 15),Z4522,(R Z7599 u105 105),(R u15 Z634 15)⟩,⟨Z1499,(R Z5479 u124 124),Z1499,Z1499⟩,⟨(R u113 Z2739 113),(R Z6254 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,(R Z6965 u105 105),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R (R Z7119 u74 74) u94 94),(R u65 Z30 65)⟩,⟨Z935,Z4812,(R Z7801 u40 40),Z935⟩,⟨Z1912,(R Z5719 u107 107),Z1912,Z1912⟩,⟨(R Z2986 u42 42),(R (R Z6546 u98 98) u105 105),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z247,(R Z4076 u76 76),(R Z7249 u98 98),Z247⟩,⟨(R u88 Z1218 88),(R (R Z4975 u76 76) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2312,(R Z5959 u74 74),Z2312,Z2312⟩,⟨(R u63 Z3241 63),(R Z6735 u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4363 u124 124),(R Z7423 u94 94),(R u1 Z415 1)⟩,⟨Z1382,(R Z5134 u112 112),Z1382,Z1382⟩,⟨(R u49 Z2548 49),(R (R Z6127 u74 74) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R Z6866 u40 40),Z3420,Z3420⟩⟩,⟨⟨Z685,Z4604,(R Z7644 u98 98),Z685⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5521,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2779 u22 22),(R Z6311 u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3632,(R Z6989 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R Z7150 u74 74),(R u65 Z67 65)⟩,⟨(R u20 Z984 20),(R Z4847 u124 124),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u110 Z1958 110),(R Z5745 u124 124),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6590,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4111 u76 76),(R Z7291 u122 122),(R u86 Z283 86)⟩,⟨Z1267,(R Z5003 u76 76),Z1267,Z1267⟩,⟨(R u110 (R u106 Z2392 106) 110),Z5996,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u127 Z3259 127),Z6762,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4420,(R Z7451 u98 98),(R Z483 u42 42)⟩,⟨Z1404,(R Z5168 u112 112),Z1404,Z1404⟩,⟨(R u113 Z2622 113),Z6170,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,(R (R Z6894 u40 40) u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z736 15),(R Z4690 u107 107),(R (R Z7677 u105 105) u122 122),(R u15 Z736 15)⟩,⟨(R Z1655 u94 94),(R Z5562 u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2820 63),(R Z6426 u105 105),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3680,(R Z7019 u40 40),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,(R Z7181 u40 40),(R u65 Z128 65)⟩,⟨(R u86 Z1058 86),(R Z4891 u107 107),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2015,(R Z5814 u124 124),Z2015,Z2015⟩,⟨(R u63 Z3136 63),(R (R Z6650 u40 40) u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4158,(R Z7333 u98 98),(R u15 Z320 15)⟩,⟨Z1296,(R (R Z5032 u76 76) u112 112),Z1296,Z1296⟩,⟨(R u49 Z2509 49),Z6034,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),Z6790,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z576,(R Z4490 u107 107),(R Z7577 u122 122),Z576⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5427 u112 112),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R Z2668 u36 36),(R Z6210 u105 105),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3536,(R Z6921 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z759 15),Z4728,(R Z7709 u94 94),(R u15 Z759 15)⟩,⟨(R Z1786 u36 36),(R Z5606 u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2860,Z6483,Z2860,Z2860⟩,⟨Z3739,(R Z7050 u74 74),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3820,(R (R Z7101 u74 74) u105 105),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4764 u112 112),(R (R Z7751 u40 40) u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1879,(R Z5683 u112 112),Z1879,Z1879⟩,⟨(R u49 Z2921 49),(R Z6528 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4044 u124 124),(R Z7231 u40 40),(R u1 Z207 1)⟩,⟨(R u88 Z1156 88),(R Z4955 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2102,(R Z5882 u74 74),Z2102,Z2102⟩,⟨(R Z3198 u46 46),Z6715,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u88 Z385 88),Z4334,(R Z7380 u40 40),(R u88 Z385 88)⟩,⟨Z1343,Z5110,Z1343,Z1343⟩,⟨(R u113 Z2535 113),(R Z6100 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,(R Z6836 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z648 79),Z4534,(R (R Z7617 u40 40) u122 122),(R u79 Z648 79)⟩,⟨Z1506,(R (R Z5497 u107 107) u124 124),Z1506,Z1506⟩,⟨Z2750,(R Z6268 u40 40),Z2750,Z2750⟩,⟨Z3598,(R Z6971 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R (R Z7126 u74 74) u94 94),(R u1 Z36 1)⟩,⟨Z963,(R Z4820 u107 107),(R Z7816 u122 122),Z963⟩,⟨Z1920,(R Z5723 u124 124),Z1920,Z1920⟩,⟨(R Z2990 u42 42),(R Z6559 u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z258,(R Z4080 u76 76),(R Z7255 u98 98),Z258⟩,⟨(R u88 Z1228 88),(R Z4982 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2318 u46 46),Z5968,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3247 63),(R (R Z6741 u40 40) u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4374,Z7431,(R u65 Z446 65)⟩,⟨Z1392,Z5139,Z1392,Z1392⟩,⟨(R u113 Z2568 113),(R (R Z6132 u74 74) u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3437,(R (R Z6873 u105 105) u122 122),Z3437,Z3437⟩⟩,⟨⟨(R Z695 u46 46),(R Z4616 u124 124),(R Z7650 u98 98),(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5531,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u86 Z2792 86),Z6338,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3639,(R Z6993 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3898 u76 76),(R (R Z7156 u40 40) u74 74),(R u1 Z90 1)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z4853 u107 107),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1966,(R Z5749 u112 112),Z1966,Z1966⟩,⟨Z3084,(R Z6600 u122 122),Z3084,Z3084⟩⟩,⟨⟨(R u86 Z292 86),(R Z4120 u76 76),(R Z7297 u98 98),(R u86 Z292 86)⟩,⟨Z1283,(R (R Z5008 u76 76) u112 112),Z1283,Z1283⟩,⟨Z2401,(R Z6007 u105 105),Z2401,Z2401⟩,⟨Z3264,(R Z6768 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z513 15),(R Z4448 u107 107),Z7465,(R u15 Z513 15)⟩,⟨(R u20 Z1408 20),(R Z5180 u107 107),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2633 113),Z6182,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,Z6901,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z744 79),Z4706,(R (R Z7688 u94 94) u98 98),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5581 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),(R Z6448 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3688,Z7034,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z146,Z3996,Z7190,Z146⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4896 u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2025,(R Z5832 u112 112),Z2025,Z2025⟩,⟨(R u127 Z3151 127),(R Z6663 u105 105),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4172,(R (R Z7343 u94 94) u98 98),(R u79 Z340 79)⟩,⟨Z1300,(R (R (R Z5045 u76 76) u107 107) u124 124),Z1300,Z1300⟩,⟨(R u49 Z2515 49),Z6050,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z6808 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R Z588 u44 44),(R Z4498 u112 112),(R (R Z7581 u40 40) u94 94),(R Z588 u44 44)⟩,⟨Z1464,(R Z5441 u124 124),Z1464,Z1464⟩,⟨Z2700,Z6226,Z2700,Z2700⟩,⟨Z3542,Z6929,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z763 15),(R Z4737 u76 76),(R (R Z7715 u40 40) u94 94),(R u15 Z763 15)⟩,⟨(R u100 Z1797 100),(R Z5623 u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6494 u94 94) u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3759,(R (R Z7058 u74 74) u98 98),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R (R Z7107 u74 74) u94 94),(R u65 Z22 65)⟩,⟨(R u86 Z907 86),Z4799,(R (R Z7757 u98 98) u105 105),(R u86 Z907 86)⟩,⟨Z1892,(R Z5700 u124 124),Z1892,Z1892⟩,⟨(R u49 Z2932 49),(R (R Z6532 u94 94) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4052 u76 76),(R (R Z7238 u94 94) u98 98),(R u65 Z226 65)⟩,⟨(R u88 Z1162 88),(R Z4961 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2108 u42 42),(R Z5910 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u110 Z3211 110),(R Z6720 u94 94),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u88 Z396 88),Z4350,Z7395,(R u88 Z396 88)⟩,⟨Z1366,Z5115,Z1366,Z1366⟩,⟨(R u113 Z2540 113),(R Z6108 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,(R (R Z6841 u40 40) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z659 79),Z4542,Z7630,(R u79 Z659 79)⟩,⟨Z1513,(R Z5505 u112 112),Z1513,Z1513⟩,⟨Z2764,Z6286,Z2764,Z2764⟩,⟨Z3613,(R Z6975 u40 40),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R (R (R Z7130 u40 40) u74 74) u98 98),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),Z4825,(R Z7830 u40 40),(R Z967 u84 84)⟩,⟨Z1930,(R Z5730 u124 124),Z1930,Z1930⟩,⟨(R u63 Z3023 63),(R Z6564 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4092 u76 76),Z7269,(R Z268 u22 22)⟩,⟨Z1254,(R (R Z4989 u76 76) u124 124),Z1254,Z1254⟩,⟨(R u110 Z2331 110),Z5982,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3251 127),Z6749,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z462,Z4404,(R Z7436 u94 94),Z462⟩,⟨(R u20 Z1396 20),Z5145,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2594,(R (R Z6144 u40 40) u74 74),Z2594,Z2594⟩,⟨Z3456,(R Z6884 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z726 15),(R Z4636 u112 112),Z7664,(R u15 Z726 15)⟩,⟨Z1619,(R Z5538 u112 112),Z1619,Z1619⟩,⟨(R u86 Z2798 86),(R Z6346 u122 122),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3647,(R Z6999 u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3922,(R (R Z7171 u74 74) u122 122),(R u1 Z103 1)⟩,⟨Z1023,(R Z4857 u124 124),Z1023,Z1023⟩,⟨Z1989,(R Z5792 u112 112),Z1989,Z1989⟩,⟨(R Z3094 u44 44),Z6622,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z302 15),Z4136,Z7305,(R u15 Z302 15)⟩,⟨Z1288,(R Z5021 u76 76),Z1288,Z1288⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6022,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),Z6777,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4458,(R Z7472 u40 40),(R u15 Z525 15)⟩,⟨(R u20 Z1412 20),(R Z5187 u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2645,(R Z6194 u98 98),Z2645,Z2645⟩,⟨Z3512,Z6908,Z3512,Z3512⟩⟩,⟨⟨(R u79 Z748 79),(R Z4712 u112 112),(R (R Z7694 u94 94) u98 98),(R u79 Z748 79)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5585,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u127 Z2840 127),(R Z6456 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3706,(R Z7040 u74 74),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4008,(R Z7195 u40 40),(R u20 Z155 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4901 u124 124),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u100 Z2057 100),(R (R Z5857 u107 107) u112 112),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u127 Z3162 127),(R (R Z6671 u105 105) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4182 u124 124),(R Z7350 u94 94),(R u79 Z346 79)⟩,⟨Z1304,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1304,Z1304⟩,⟨(R u49 Z2520 49),(R Z6062 u98 98),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3324,Z6815,Z3324,Z3324⟩⟩,⟨⟨Z618,(R Z4506 u124 124),(R (R Z7587 u94 94) u122 122),Z618⟩,⟨Z1490,Z5455,Z1490,Z1490⟩,⟨(R u49 Z2712 49),Z6234,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3559,Z6938,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z767 15),(R Z4742 u76 76),(R (R Z7721 u94 94) u105 105),(R u15 Z767 15)⟩,⟨(R u100 Z1850 100),(R Z5652 u124 124),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u88 Z2889 88),(R Z6503 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3763,(R Z7070 u74 74),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R Z7115 u74 74),(R u65 Z26 65)⟩,⟨(R u20 Z922 20),Z4808,(R Z7769 u40 40),(R u20 Z922 20)⟩,⟨Z1900,(R Z5705 u124 124),Z1900,Z1900⟩,⟨Z2966,(R Z6538 u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z237 65),(R Z4064 u76 76),(R (R Z7242 u94 94) u105 105),(R u65 Z237 65)⟩,⟨Z1181,(R Z4965 u76 76),Z1181,Z1181⟩,⟨(R Z2210 u44 44),Z5943,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3233 63),Z6728,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z406,Z4358,Z7415,Z406⟩,⟨Z1375,(R Z5125 u124 124),Z1375,Z1375⟩,⟨(R u49 Z2544 49),(R Z6122 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3413,(R (R Z6847 u98 98) u122 122),Z3413,Z3413⟩⟩,⟨⟨Z676,Z4550,(R (R Z7636 u40 40) u94 94),Z676⟩,⟨(R Z1522 u22 22),Z5510,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2775 u22 22),Z6302,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3617,(R Z6981 u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R (R (R Z7136 u74 74) u98 98) u122 122),(R u1 Z44 1)⟩,⟨(R u20 Z974 20),Z4838,(R (R Z7841 u105 105) u122 122),(R u20 Z974 20)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5741 u107 107) u124 124),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u63 Z3036 63),Z6572,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4106 u76 76) u112 112),(R Z7276 u40 40),(R Z272 u22 22)⟩,⟨Z1260,(R (R Z4998 u76 76) u112 112),Z1260,Z1260⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z5988 u94 94),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3255 127),Z6756,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z473,Z4409,(R (R Z7443 u94 94) u122 122),Z473⟩,⟨Z1400,(R Z5161 u112 112),Z1400,Z1400⟩,⟨(R u49 Z2598 49),(R Z6162 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R Z6889 u74 74),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4678 u107 107) u112 112),(R Z7671 u40 40),(R u15 Z731 15)⟩,⟨(R Z1630 u24 24),(R Z5553 u107 107),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2808 63),(R Z6407 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3663,(R Z7009 u40 40),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3958 u112 112),Z7176,(R u65 Z117 65)⟩,⟨(R Z1048 u22 22),(R Z4874 u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2002 u40 40),(R Z5807 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3124,(R Z6644 u40 40),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z314 15),Z4144,(R Z7325 u40 40),(R u15 Z314 15)⟩,⟨Z1292,(R Z5026 u76 76),Z1292,Z1292⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z6027 u122 122),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3272 63),(R Z6782 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4470,(R Z7488 u122 122),(R u79 Z555 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5191,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u20 Z2656 20),Z6202,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3521,Z6915,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z753 79),(R Z4720 u112 112),(R (R Z7698 u40 40) u94 94),(R u79 Z753 79)⟩,⟨(R Z1737 u42 42),Z5599,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 Z2850 127),(R Z6467 u40 40),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3724,(R Z7044 u74 74),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4032,(R Z7217 u98 98),(R u100 Z180 100)⟩,⟨Z1141,(R Z4909 u76 76),Z1141,Z1141⟩,⟨(R u100 Z2063 100),(R Z5861 u107 107),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3166 127),(R Z6706 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z364,Z4188,(R (R Z7355 u40 40) u98 98),Z364⟩,⟨Z1308,(R (R Z5056 u76 76) u124 124),Z1308,Z1308⟩,⟨(R u113 Z2527 113),(R Z6078 u105 105),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3335,(R Z6819 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z630 15),Z4517,(R (R Z7591 u98 98) u105 105),(R u15 Z630 15)⟩,⟨(R Z1494 u94 94),(R Z5462 u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2731 113),Z6246,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,Z6959,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z792 79),(R Z4748 u76 76),(R Z7733 u98 98),(R u79 Z792 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5660,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u88 Z2900 88),(R (R Z6507 u40 40) u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3771,(R (R Z7075 u40 40) u74 74),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R (R Z7096 u74 74) u94 94),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4756,(R Z7746 u98 98),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,Z5677,Z1871,Z1871⟩,⟨Z2906,(R Z6525 u94 94),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z200 1),Z4039,(R Z7228 u98 98),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R (R Z4919 u76 76) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2080 u112 112),(R Z5870 u112 112),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3188,(R Z6712 u122 122),Z3188,Z3188⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4324,Z7368,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z5103,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2532 113),Z6096,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R (R Z6829 u94 94) u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z645 79),Z4524,(R (R Z7612 u40 40) u105 105),(R u79 Z645 79)⟩,⟨Z1501,(R Z5484 u112 112),Z1501,Z1501⟩,⟨(R u113 Z2743 113),(R Z6256 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,Z6968,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R (R Z7120 u74 74) u94 94),(R u65 Z32 65)⟩,⟨Z943,Z4814,(R (R Z7802 u40 40) u122 122),Z943⟩,⟨Z1913,Z5720,Z1913,Z1913⟩,⟨Z2987,(R (R Z6547 u98 98) u105 105),Z2987,Z2987⟩⟩,⟨⟨Z249,(R Z4077 u76 76),(R (R Z7250 u40 40) u98 98),Z249⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4976 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2313,(R Z5960 u74 74),Z2313,Z2313⟩,⟨(R u63 Z3243 63),(R Z6736 u74 74),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4364 u124 124),(R Z7424 u98 98),(R u1 Z420 1)⟩,⟨Z1388,Z5135,Z1388,Z1388⟩,⟨(R u49 Z2549 49),(R (R Z6128 u74 74) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R Z6867 u40 40),Z3432,Z3432⟩⟩,⟨⟨Z688,(R Z4605 u112 112),(R (R Z7645 u40 40) u98 98),Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5523,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u86 Z2783 86),Z6317,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3633,(R Z6990 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3885,(R (R Z7151 u74 74) u122 122),(R (R Z87 u74 74) u98 98)⟩,⟨(R u20 Z985 20),Z4848,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u110 Z1959 110),Z5746,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3073,Z6592,Z3073,Z3073⟩⟩,⟨⟨(R u86 Z287 86),(R Z4112 u76 76),(R Z7292 u122 122),(R u86 Z287 86)⟩,⟨Z1268,(R Z5004 u76 76),Z1268,Z1268⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6000,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3260 127),(R Z6763 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4426,(R (R Z7452 u98 98) u122 122),(R Z484 u42 42)⟩,⟨(R u20 Z1405 20),(R Z5170 u124 124),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2623 113),Z6172,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z6898 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z741 15),(R Z4692 u107 107),Z7685,(R u15 Z741 15)⟩,⟨Z1659,(R (R Z5573 u107 107) u112 112),Z1659,Z1659⟩,⟨(R u63 Z2821 63),(R Z6428 u105 105),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3682,(R Z7020 u40 40),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3990,Z7185,(R u65 Z130 65)⟩,⟨Z1075,(R (R Z4892 u107 107) u124 124),Z1075,Z1075⟩,⟨Z2016,Z5815,Z2016,Z2016⟩,⟨(R u63 Z3137 63),(R (R Z6651 u40 40) u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4160,(R Z7336 u40 40),(R u79 Z328 79)⟩,⟨Z1297,(R (R Z5034 u76 76) u124 124),Z1297,Z1297⟩,⟨(R u49 Z2510 49),Z6036,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3299 127),Z6791,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z579,(R Z4492 u107 107),(R (R Z7578 u94 94) u98 98),Z579⟩,⟨Z1447,Z5428,Z1447,Z1447⟩,⟨(R u100 Z2679 100),(R Z6212 u105 105),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3538,(R Z6922 u98 98),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z760 15),(R Z4732 u124 124),(R Z7710 u94 94),(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),Z5607,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2870,Z6484,Z2870,Z2870⟩,⟨Z3741,(R (R Z7052 u74 74) u122 122),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R Z7104 u74 74),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4765,(R (R Z7752 u40 40) u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,(R (R Z5694 u107 107) u112 112),Z1886,Z1886⟩,⟨(R u49 Z2926 49),(R (R Z6529 u94 94) u122 122),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4046,Z7235,(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),(R Z4957 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2104 u42 42),Z5886,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3200 u46 46),Z6716,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u88 Z389 88),Z4336,(R Z7381 u40 40),(R u88 Z389 88)⟩,⟨Z1362,(R Z5111 u112 112),Z1362,Z1362⟩,⟨(R u113 Z2536 113),(R Z6102 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,(R Z6837 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z656 79),Z4536,(R Z7620 u105 105),(R u79 Z656 79)⟩,⟨Z1507,(R Z5501 u124 124),Z1507,Z1507⟩,⟨Z2753,(R Z6270 u105 105),Z2753,Z2753⟩,⟨Z3602,(R Z6972 u98 98),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R (R (R Z7127 u74 74) u94 94) u122 122),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z4822 u112 112),(R Z7817 u122 122),(R Z964 u84 84)⟩,⟨Z1922,Z5724,Z1922,Z1922⟩,⟨(R Z2991 u42 42),(R Z6560 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z260,(R Z4085 u76 76),(R (R Z7256 u98 98) u122 122),Z260⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4985 u76 76) u107 107),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2319 u46 46),Z5970,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3248 127),(R Z6746 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4376,Z7432,(R u65 Z449 65)⟩,⟨Z1393,Z5140,Z1393,Z1393⟩,⟨(R u113 Z2571 113),(R Z6136 u74 74),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3451,Z6881,Z3451,Z3451⟩⟩,⟨⟨(R u110 Z706 110),Z4618,(R (R Z7651 u98 98) u122 122),(R u110 Z706 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5533,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2794 86),Z6340,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3641,(R (R Z6994 u40 40) u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3902,(R (R (R Z7157 u40 40) u74 74) u122 122),(R u1 Z91 1)⟩,⟨(R (R u20 Z992 20) u24 24),Z4854,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R u110 Z1970 110),(R Z5750 u124 124),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z3086,(R Z6604 u40 40),Z3086,Z3086⟩⟩,⟨⟨(R u86 Z293 86),Z4130,Z7299,(R u86 Z293 86)⟩,⟨Z1285,(R Z5009 u76 76),Z1285,Z1285⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6008 u105 105),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6769 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4450,Z7466,(R u15 Z517 15)⟩,⟨(R u20 Z1409 20),(R (R Z5181 u107 107) u124 124),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2634 113),Z6186,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z6905,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z745 79),Z4708,(R (R Z7689 u94 94) u98 98),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5582 u112 112) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2829,(R Z6450 u94 94),Z2829,Z2829⟩,⟨Z3697,(R Z7035 u122 122),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3998,(R Z7191 u94 94),(R u20 Z147 20)⟩,⟨(R u86 Z1108 86),(R Z4898 u112 112),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2027,(R (R Z5833 u112 112) u124 124),Z2027,Z2027⟩,⟨(R u127 Z3152 127),(R Z6664 u105 105),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4174 u112 112),(R Z7344 u94 94),(R u79 Z341 79)⟩,⟨Z1301,(R (R Z5047 u76 76) u112 112),Z1301,Z1301⟩,⟨(R u49 Z2516 49),Z6054,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3319,Z6810,Z3319,Z3319⟩⟩,⟨⟨(R Z589 u44 44),(R Z4500 u112 112),(R (R Z7582 u94 94) u105 105),(R Z589 u44 44)⟩,⟨Z1469,Z5445,Z1469,Z1469⟩,⟨(R u49 Z2701 49),(R Z6230 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3543,Z6930,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z764 15),(R Z4738 u76 76),(R (R Z7716 u40 40) u94 94),(R u15 Z764 15)⟩,⟨(R u100 Z1798 100),Z5624,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6495 u94 94) u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3760,(R (R Z7061 u40 40) u74 74),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R (R Z7108 u74 74) u98 98),(R u65 Z23 65)⟩,⟨(R u86 Z908 86),Z4804,(R Z7766 u98 98),(R u86 Z908 86)⟩,⟨Z1894,(R Z5702 u112 112),Z1894,Z1894⟩,⟨(R u113 Z2953 113),(R Z6535 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4061 u76 76),(R Z7239 u94 94),(R u65 Z227 65)⟩,⟨Z1167,(R (R Z4962 u76 76) u112 112),Z1167,Z1167⟩,⟨Z2203,Z5918,Z2203,Z2203⟩,⟨(R u110 Z3217 110),(R Z6721 u98 98),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u88 Z398 88),Z4352,(R Z7396 u122 122),(R u88 Z398 88)⟩,⟨Z1369,Z5118,Z1369,Z1369⟩,⟨Z2541,(R Z6110 u74 74),Z2541,Z2541⟩,⟨Z3397,(R (R Z6842 u98 98) u105 105),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z660 79),Z4544,(R Z7631 u122 122),(R u79 Z660 79)⟩,⟨Z1516,(R Z5506 u124 124),Z1516,Z1516⟩,⟨Z2765,Z6288,Z2765,Z2765⟩,⟨Z3614,(R Z6976 u105 105),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R (R (R Z7131 u74 74) u98 98) u105 105),(R u1 Z41 1)⟩,⟨Z969,Z4829,(R (R Z7831 u40 40) u122 122),Z969⟩,⟨Z1931,Z5731,Z1931,Z1931⟩,⟨(R u63 Z3024 63),(R (R Z6566 u98 98) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z269,(R (R Z4098 u76 76) u107 107),Z7270,Z269⟩,⟨Z1256,(R Z4990 u76 76),Z1256,Z1256⟩,⟨(R Z2347 u105 105),Z5984,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u127 Z3252 127),Z6752,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z465,(R Z4405 u112 112),(R (R Z7437 u40 40) u94 94),Z465⟩,⟨Z1397,(R Z5146 u124 124),Z1397,Z1397⟩,⟨(R u49 Z2595 49),(R (R Z6147 u74 74) u105 105),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,(R Z6885 u74 74),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z727 15),(R Z4644 u124 124),Z7665,(R u15 Z727 15)⟩,⟨(R Z1627 u24 24),Z5539,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u86 Z2799 86),(R Z6348 u122 122),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3649,(R (R Z7000 u98 98) u122 122),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3938,(R (R Z7172 u74 74) u122 122),(R u1 Z104 1)⟩,⟨Z1037,Z4858,Z1037,Z1037⟩,⟨Z1990,Z5793,Z1990,Z1990⟩,⟨(R Z3095 u44 44),(R Z6628 u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z305 15),Z4138,(R Z7306 u122 122),(R u15 Z305 15)⟩,⟨Z1289,(R (R Z5023 u76 76) u107 107),Z1289,Z1289⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6024,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6778 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4464 u124 124),(R (R Z7473 u40 40) u122 122),(R u15 Z530 15)⟩,⟨Z1413,(R (R Z5188 u112 112) u124 124),Z1413,Z1413⟩,⟨Z2647,(R Z6195 u98 98),Z2647,Z2647⟩,⟨Z3514,Z6909,Z3514,Z3514⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4714 u112 112) u124 124),(R (R Z7695 u94 94) u98 98),(R u79 Z749 79)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5587,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u127 Z2846 127),Z6460,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3716,(R Z7041 u74 74),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4016,Z7199,(R u20 Z158 20)⟩,⟨(R u86 Z1121 86),(R Z4903 u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2059,(R (R (R Z5858 u107 107) u112 112) u124 124),Z2059,Z2059⟩,⟨(R u127 Z3163 127),(R (R Z6672 u105 105) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z349,(R Z4184 u124 124),(R Z7351 u94 94),Z349⟩,⟨Z1305,(R (R Z5053 u76 76) u112 112),Z1305,Z1305⟩,⟨(R u49 Z2524 49),(R Z6064 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,Z6816,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z619 15),(R Z4508 u124 124),(R Z7588 u98 98),(R u15 Z619 15)⟩,⟨Z1491,Z5456,Z1491,Z1491⟩,⟨(R u49 Z2713 49),Z6242,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3560,(R Z6939 u40 40),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4745 u76 76) u107 107),(R Z7730 u94 94),(R u15 Z768 15)⟩,⟨(R u100 Z1851 100),Z5654,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u88 Z2892 88),(R Z6504 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3764,(R (R Z7071 u74 74) u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R Z7116 u74 74),(R u65 Z27 65)⟩,⟨(R u20 Z923 20),(R Z4809 u112 112),Z7794,(R u20 Z923 20)⟩,⟨Z1901,Z5706,Z1901,Z1901⟩,⟨Z2972,(R Z6540 u98 98),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z238 65),(R Z4068 u76 76),(R Z7245 u94 94),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4966 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2212 u44 44),Z5954,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3234 63),Z6729,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4360,(R Z7416 u40 40),(R u1 Z408 1)⟩,⟨Z1376,Z5126,Z1376,Z1376⟩,⟨(R u49 Z2545 49),(R Z6124 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3415,Z6860,Z3415,Z3415⟩⟩,⟨⟨Z677,Z4552,(R Z7640 u94 94),Z677⟩,⟨(R Z1526 u22 22),(R Z5517 u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2776 u22 22),(R Z6306 u94 94),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3618,(R (R Z6982 u94 94) u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R (R Z7144 u74 74) u122 122),(R u1 Z45 1)⟩,⟨(R u20 Z978 20),Z4840,(R (R Z7842 u105 105) u122 122),(R u20 Z978 20)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5742 u107 107),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u63 Z3037 63),(R Z6576 u40 40),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4108 u76 76) u112 112),(R (R Z7277 u40 40) u122 122),(R Z273 u22 22)⟩,⟨Z1262,(R Z4999 u76 76),Z1262,Z1262⟩,⟨(R u110 Z2382 110),(R Z5990 u98 98),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3256 127),(R Z6757 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z480,Z4410,(R Z7445 u98 98),Z480⟩,⟨Z1401,Z5162,Z1401,Z1401⟩,⟨(R u49 Z2608 49),(R Z6164 u74 74),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3464,(R (R Z6890 u74 74) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4680 u107 107) u112 112),(R (R Z7672 u40 40) u122 122),(R u15 Z732 15)⟩,⟨(R Z1631 u24 24),(R Z5555 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2811 63),(R Z6410 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3668,Z7013,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3974 u76 76),(R Z7177 u94 94),(R u65 Z118 65)⟩,⟨(R u86 Z1051 86),Z4875,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2004,(R Z5811 u112 112),Z2004,Z2004⟩,⟨(R u63 Z3125 63),(R Z6645 u40 40),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4146,Z7330,(R u15 Z315 15)⟩,⟨Z1293,(R (R Z5027 u76 76) u124 124),Z1293,Z1293⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6028 u122 122),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3273 63),(R Z6783 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4472,(R Z7567 u94 94),(R (R Z562 u76 76) u107 107)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5192 u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u20 Z2660 20),Z6204,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3522,Z6917,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z754 79),(R Z4722 u124 124),(R Z7702 u94 94),(R u79 Z754 79)⟩,⟨Z1765,(R Z5602 u107 107),Z1765,Z1765⟩,⟨(R u127 Z2852 127),(R Z6468 u40 40),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,(R Z7045 u74 74),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4034 u112 112),(R Z7220 u40 40),(R (R Z188 u76 76) u84 84)⟩,⟨Z1142,(R Z4910 u76 76),Z1142,Z1142⟩,⟨Z2066,(R Z5863 u112 112),Z2066,Z2066⟩,⟨Z3175,(R Z6707 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R Z374 u24 24),Z4314,(R Z7359 u98 98),(R Z374 u24 24)⟩,⟨Z1316,Z5088,Z1316,Z1316⟩,⟨(R u113 Z2528 113),(R Z6080 u105 105),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3341,(R Z6822 u40 40),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z631 15),Z4518,(R Z7594 u98 98),(R u15 Z631 15)⟩,⟨(R Z1495 u94 94),Z5463,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2732 113),Z6248,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3577,(R Z6960 u94 94),Z3577,Z3577⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4749 u76 76) u124 124),(R Z7739 u98 98),(R (R Z810 u76 76) u112 112)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5661 u124 124),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u88 Z2901 88),(R (R Z6511 u94 94) u105 105),(R u88 Z2901 88),(R u88 Z2901 88)⟩,⟨Z3773,(R Z7079 u74 74),Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31661 ok31661)
